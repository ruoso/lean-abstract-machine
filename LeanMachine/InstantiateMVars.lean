import Lean

/-!
# Instantiating metavariables

A Lean version of `library/instantiate_mvars.cpp`, with the same two passes. The first
replaces assigned metavariables and stores the results back in the assignment. The second
resolves metavariables whose assignment was delayed until their local variables are known.

C++ recognizes shared terms by their reference count. Here terms are remembered by
address if they are more than a few levels deep.
-/

namespace LeanMachine.InstantiateMVars

open Lean

/-- Below this depth a term is small enough to visit again instead of remembering. -/
def shallow : UInt32 := 6

/-! ## Universe levels -/

def isExplicit : Level → Bool
  | .zero => true
  | .succ u => isExplicit u
  | _ => false

def toOffset : Level → Nat → Level × Nat
  | .succ u, k => toOffset u (k + 1)
  | u, k => (u, k)

/-- `kernel/level.cpp`'s `mk_max`, which simplifies a little. -/
def mkMax (a b : Level) : Level :=
  let within (x m : Level) : Bool := match m with
    | .max c d => c == x || d == x
    | _ => false
  if isExplicit a && isExplicit b then if a.depth ≥ b.depth then a else b
  else if a == b then a
  else if a.isZero then b
  else if b.isZero then a
  else if within a b then b
  else if within b a then a
  else
    let (a', i) := toOffset a 0
    let (b', j) := toOffset b 0
    if a' == b' then if i > j then a else b else .max a b

def mkIMax (a b : Level) : Level :=
  if b.isNeverZero then mkMax a b
  else if b.isZero then b
  else if a.isZero || a == .succ .zero then b
  else if a == b then a
  else .imax a b

/-- What both passes change: the assignment. `saved` keeps every term whose address
might have been used as a key. -/
structure Shared where
  mctx : MetavarContext
  saved : Array Expr := #[]
  savedLevels : Array Level := #[]

unsafe def visitLevel (l : Level) : StateM Shared Level := do
  if !l.hasMVar then return l
  match l with
  | .succ a =>
    let a' ← visitLevel a
    return if ptrEq a a' then l else .succ a'
  | .max a b =>
    let a' ← visitLevel a
    let b' ← visitLevel b
    return if ptrEq a a' && ptrEq b b' then l else mkMax a' b'
  | .imax a b =>
    let a' ← visitLevel a
    let b' ← visitLevel b
    return if ptrEq a a' && ptrEq b b' then l else mkIMax a' b'
  | .mvar m =>
    let some a := getLevelMVarAssignmentExp (← get).mctx m | return l
    if !a.hasMVar then return a
    let a' ← visitLevel a
    if !ptrEq a a' then
      modify fun s => { s with
        savedLevels := s.savedLevels.push a, mctx := assignLevelMVarExp s.mctx m a' }
    return a'
  | _ => return l

/-! ## First pass -/

structure Direct extends Shared where
  cache : Std.HashMap USize Expr := {}
  normalized : Std.HashSet MVarId := {}
  /-- Whether the second pass has anything to do. -/
  delayed : Bool := false

@[inline] def Direct.level (f : StateM Shared α) : StateM Direct α := fun s =>
  let { toShared, cache, normalized, delayed } := s
  let (a, toShared) := f toShared
  (a, { toShared, cache, normalized, delayed })

mutual

unsafe def direct (e : Expr) : StateM Direct Expr := do
  if !e.hasMVar then return e
  let deep := e.approxDepth ≥ shallow
  if deep then
    if let some r := (← get).cache[ptrAddrUnsafe e]? then return r
  let r ← match e with
    | .sort u => pure <| e.updateSort! (← Direct.level (visitLevel u))
    | .const _ us => pure <| e.updateConst! (← Direct.level (us.mapM visitLevel))
    | .mvar m => directMVar e m
    | .mdata _ b => pure <| e.updateMData! (← direct b)
    | .proj _ _ b => pure <| e.updateProj! (← direct b)
    | .app .. => directApp e
    | .lam _ d b _ => pure <| e.updateLambdaE! (← direct d) (← direct b)
    | .forallE _ d b _ => pure <| e.updateForallE! (← direct d) (← direct b)
    | .letE _ t v b _ => pure <| e.updateLetE! (← direct t) (← direct v) (← direct b)
    | _ => pure e
  if deep then modify fun s => { s with cache := s.cache.insert (ptrAddrUnsafe e) r }
  return r

/-- The value of a metavariable, with its own metavariables replaced. -/
unsafe def directAssignment (m : MVarId) : StateM Direct (Option Expr) := do
  let some a := (← get).mctx.getExprAssignmentExp m | return none
  if !a.hasMVar || (← get).normalized.contains m then return some a
  modify fun s => { s with normalized := s.normalized.insert m, saved := s.saved.push a }
  let a' ← direct a
  if !ptrEq a a' then modify fun s => { s with mctx := assignExp s.mctx m a' }
  return some a'

unsafe def noteDelayed (m : MVarId) : StateM Direct Unit := do
  if let some d := (← get).mctx.getDelayedMVarAssignmentExp m then
    if (← directAssignment d.mvarIdPending).isSome then
      modify fun s => { s with delayed := true }

unsafe def directMVar (e : Expr) (m : MVarId) : StateM Direct Expr := do
  if let some r ← directAssignment m then return r
  noteDelayed m
  return e

unsafe def directArgs (e : Expr) (acc : Array Expr) : StateM Direct (Array Expr) := do
  match e with
  | .app f a =>
    let a ← direct a
    directArgs f (acc.push a)
  | _ => return acc

/-- Rebuild an application, keeping the part that does not change. -/
unsafe def directSpine (e : Expr) : StateM Direct Expr := do
  match e with
  | .app f a =>
    let a ← direct a
    let f ← if f.isApp then directSpine f else direct f
    return e.updateApp! f a
  | _ => direct e

unsafe def directApp (e : Expr) : StateM Direct Expr := do
  let .mvar m := e.getAppFn | directSpine e
  if let some f ← directAssignment m then
    return f.betaRev (← directArgs e #[]) (useZeta := true)
  noteDelayed m
  directSpine e

end

/-! ## Second pass

Local variables of a delayed assignment are replaced by the arguments it is applied to.
The current replacement is a stack of scopes, one per delayed assignment being resolved.
A result is valid in every scope from the innermost one it depends on. -/

/-- A remembered result. `gens` identifies the scopes, innermost first, it was stored in. -/
structure Entry where
  result : Expr
  level : Nat
  gens : List Nat
  needs : Nat

structure Subst where
  depth : Nat
  scope : Nat
  value : Expr

structure Delayed extends Shared where
  subst : Std.HashMap Name Subst := {}
  /-- The number of binders around the current term. -/
  depth : Nat := 0
  cache : Std.HashMap (USize × Nat) (List Entry) := {}
  scope : Nat := 0
  gens : List Nat := [0]
  nextGen : Nat := 1
  /-- The innermost scope that the current result depends on. -/
  needs : Nat := 0
  normalized : Std.HashSet MVarId := {}
  resolvable : Std.HashMap USize Bool := {}
  resolvablePending : Std.HashMap MVarId Bool := {}
  lifts : Std.HashMap (USize × Nat × Nat) Expr := {}
  /-- For a term made by lifting: what was lifted, and how far. -/
  origin : Std.HashMap USize (Expr × Nat) := {}

/-- Bring the entries for one key up to date with the scopes that were left since. -/
partial def rewind (scope : Nat) (gens : List Nat) : List Entry → List Entry
  | [] => []
  | e :: rest =>
    if e.needs > scope then rewind scope gens rest
    else
      let level := min e.level scope
      let mine := e.gens.drop (e.level - level)
      let now := gens.drop (scope - level)
      let rec go (level : Nat) (mine now : List Nat) : Option Entry :=
        if mine.head? == now.head? then some { e with level, gens := mine }
        else if level ≤ e.needs then none
        else go (level - 1) mine.tail now.tail
      match go level mine now with
      | some e => e :: rest
      | none => rewind scope gens rest

def lookup (k : USize × Nat) : StateM Delayed (Option Expr) := do
  let s ← get
  let some es := s.cache[k]? | return none
  let es := rewind s.scope s.gens es
  let found := es.head?.filter (·.level == s.scope)
  modify fun s => { s with
    cache := s.cache.insert k es
    needs := match found with | some e => max s.needs e.needs | none => s.needs }
  return found.map (·.result)

def insert (k : USize × Nat) (r : Expr) : StateM Delayed Expr := do
  let s ← get
  let es := rewind s.scope s.gens (s.cache.getD k [])
  let r := match es with
    | e :: _ => if e.needs == s.needs then e.result else r
    | [] => r
  let es := es.dropWhile (·.level ≥ s.needs)
  modify fun s => { s with
    cache := s.cache.insert k (⟨r, s.scope, s.gens, s.needs⟩ :: es) }
  return r

/-- Add `n` to the loose variables from `cutoff` on. Lifting a lifted term starts from
the original, so that copies are shared. -/
unsafe def lift (e : Expr) (cutoff n : Nat) : StateM Delayed Expr := do
  if cutoff ≥ e.looseBVarRange then return e
  if let .bvar i := e then return .bvar (i + n)
  let a := ptrAddrUnsafe e
  if let some (o, m) := (← get).origin[a]? then
    if cutoff ≤ m then return ← lift o 0 (m + n)
  if let some r := (← get).lifts[(a, cutoff, n)]? then return r
  let r ← match e with
    | .mdata _ b => pure <| e.updateMData! (← lift b cutoff n)
    | .proj _ _ b => pure <| e.updateProj! (← lift b cutoff n)
    | .app f a => pure <| e.updateApp! (← lift f cutoff n) (← lift a cutoff n)
    | .lam _ d b _ => pure <| e.updateLambdaE! (← lift d cutoff n) (← lift b (cutoff + 1) n)
    | .forallE _ d b _ => pure <| e.updateForallE! (← lift d cutoff n) (← lift b (cutoff + 1) n)
    | .letE _ t v b _ =>
      pure <| e.updateLetE! (← lift t cutoff n) (← lift v cutoff n) (← lift b (cutoff + 1) n)
    | _ => pure e
  modify fun s => { s with saved := s.saved.push e, lifts := s.lifts.insert (a, cutoff, n) r }
  if cutoff == 0 then
    modify fun s => { s with origin := s.origin.insertIfNew (ptrAddrUnsafe r) (e, n) }
  return r

mutual

/-- Whether no metavariables would be left after resolving this delayed assignment. -/
unsafe def isResolvablePending (m : MVarId) : StateM Delayed Bool := do
  if let some r := (← get).resolvablePending[m]? then return r
  modify fun s => { s with resolvablePending := s.resolvablePending.insert m false }
  let some a := (← get).mctx.getExprAssignmentExp m | return false
  let r ← isResolvable a
  modify fun s => { s with resolvablePending := s.resolvablePending.insert m r }
  return r

unsafe def isResolvable (e : Expr) : StateM Delayed Bool := do
  if !e.hasExprMVar then return true
  if let some r := (← get).resolvable[ptrAddrUnsafe e]? then return r
  let r ← match e with
    | .mvar _ => pure false
    | .app f a =>
      if let .mvar m := e.getAppFn then
        match (← get).mctx.getDelayedMVarAssignmentExp m with
        | none => pure false
        | some d =>
          if d.fvars.size > e.getAppNumArgs then pure false
          else if !(← isResolvablePending d.mvarIdPending) then pure false
          else areResolvable e
      else if ← isResolvable f then isResolvable a else pure false
    | .lam _ d b _ | .forallE _ d b _ => if ← isResolvable d then isResolvable b else pure false
    | .letE _ t v b _ =>
      if !(← isResolvable t) then pure false
      else if !(← isResolvable v) then pure false
      else isResolvable b
    | .mdata _ b | .proj _ _ b => isResolvable b
    | _ => pure true
  modify fun s => { s with resolvable := s.resolvable.insert (ptrAddrUnsafe e) r }
  return r

unsafe def areResolvable (e : Expr) : StateM Delayed Bool := do
  match e with
  | .app f a => if ← isResolvable a then areResolvable f else return false
  | _ => return true

end

mutual

unsafe def delayed (e : Expr) : StateM Delayed Expr := do
  if !e.hasExprMVar then
    if !e.hasFVar then return e
    if (← get).subst.isEmpty then return e
  match e with
  | .fvar x =>
    let s ← get
    let some v := s.subst[x.name]? | return e
    modify fun s => { s with needs := max s.needs v.scope }
    if s.depth == v.depth then return v.value else lift v.value 0 (s.depth - v.depth)
  | .mvar _ => return e
  | _ =>
    let key := (ptrAddrUnsafe e, (← get).depth)
    let deep := e.approxDepth ≥ shallow
    if deep then
      if let some r ← lookup key then return r
    let outer := (← get).needs
    modify fun s => { s with needs := 0 }
    let mut r ← match e with
      | .mdata _ b => pure <| e.updateMData! (← delayed b)
      | .proj _ _ b => pure <| e.updateProj! (← delayed b)
      | .app .. => delayedApp e
      | .lam _ d b _ => pure <| e.updateLambdaE! (← delayed d) (← under b)
      | .forallE _ d b _ => pure <| e.updateForallE! (← delayed d) (← under b)
      | .letE _ t v b _ => pure <| e.updateLetE! (← delayed t) (← delayed v) (← under b)
      | _ => pure e
    if deep then r ← insert key r
    modify fun s => { s with needs := max s.needs outer }
    return r

/-- Visit a term below one more binder. -/
unsafe def under (b : Expr) : StateM Delayed Expr := do
  modify fun s => { s with depth := s.depth + 1 }
  let r ← delayed b
  modify fun s => { s with depth := s.depth - 1 }
  return r

unsafe def delayedArgs (e : Expr) (acc : Array Expr) : StateM Delayed (Array Expr) := do
  match e with
  | .app f a =>
    let a ← delayed a
    delayedArgs f (acc.push a)
  | _ => return acc

unsafe def delayedSpine (e : Expr) : StateM Delayed Expr := do
  match e with
  | .app f a =>
    let a ← delayed a
    let f ← if f.isApp then delayedSpine f else delayed f
    return e.updateApp! f a
  | _ => delayed e

unsafe def delayedApp (e : Expr) : StateM Delayed Expr := do
  let .mvar m := e.getAppFn | delayedSpine e
  let some d := (← get).mctx.getDelayedMVarAssignmentExp m | delayedSpine e
  if d.fvars.size > e.getAppNumArgs then return ← delayedSpine e
  if ← isResolvablePending d.mvarIdPending then resolve d e
  else
    normalize d.mvarIdPending
    delayedSpine e

/-- Store the value of a metavariable with its delayed assignments resolved. -/
unsafe def normalize (m : MVarId) : StateM Delayed Unit := do
  let some a := (← get).mctx.getExprAssignmentExp m | return
  if (← get).normalized.contains m then return
  modify fun s => { s with normalized := s.normalized.insert m, saved := s.saved.push a }
  let a' ← delayed a
  if !ptrEq a a' then modify fun s => { s with mctx := assignExp s.mctx m a' }

/-- The value of a delayed assignment, with its variables replaced by the arguments of `e`. -/
unsafe def resolve (d : DelayedMetavarAssignment) (e : Expr) : StateM Delayed Expr := do
  let args ← delayedArgs e #[]
  let some value := (← get).mctx.getExprAssignmentExp d.mvarIdPending | return e
  let old := (← get).subst
  modify fun s =>
    let subst := Id.run do
      let mut subst := s.subst
      for x in d.fvars, i in [0:d.fvars.size] do
        subst := subst.insert x.fvarId!.name ⟨s.depth, s.scope + 1, args[args.size - 1 - i]!⟩
      return subst
    { s with
      subst, scope := s.scope + 1, gens := s.nextGen :: s.gens, nextGen := s.nextGen + 1 }
  let r ← delayed value
  modify fun s => { s with
    subst := old, scope := s.scope - 1, gens := s.gens.tail, needs := min s.needs (s.scope - 1) }
  return r.betaRev (args.extract 0 (args.size - d.fvars.size)) (useZeta := true)

end

unsafe def instantiateLevel (mctx : MetavarContext) (l : Level) : MetavarContext × Level :=
  let (l, s) := (visitLevel l).run { mctx }
  (s.mctx, l)

unsafe def instantiateExpr (mctx : MetavarContext) (e : Expr) : MetavarContext × Expr :=
  let (e, s) := (direct e).run { mctx }
  if s.delayed then
    let (e, s) := (delayed e).run { mctx := s.mctx }
    (s.mctx, e)
  else (s.mctx, e)

end LeanMachine.InstantiateMVars
