import LeanMachine.Kernel
import LeanMachine.InstantiateMVars

/-!
# Lean replacements for C functions

Lean implements these in C++. Here they are ordinary Lean code, which the machine
runs like any other, so they need not be trusted. `Links.lean` says which C function
each one replaces. Their parameters match, apart from types and proofs.
-/

namespace LeanMachine.Support

open Lean

/-! ## The machine's answers about its surroundings

These are fixed, so that a run cannot depend on where it happens. -/

def yes (_ : Unit) : Bool := true
def no (_ : Unit) : Bool := false
def zero (_ : Unit) : Nat := 0
def emptyString (_ : Unit) : String := ""
def numBits (_ : Unit) : { n : Nat // n = 32 ∨ n = 64 } := ⟨64, .inr rfl⟩
def target (_ : Unit) : String := "lean-abstract-machine"
def versionMajor (_ : Unit) : Nat := 4
def versionMinor (_ : Unit) : Nat := 37
def versionPatch (_ : Unit) : Nat := 0
def versionDesc (_ : Unit) : String := "rc1"
def closureMaxArgs (_ : Unit) : Nat := 16
def maxCtorFields (_ : Unit) : Nat := 256
def maxCtorScalars (_ : Unit) : Nat := 1024
def usizeSize (_ : Unit) : Nat := 8
def maxCtorTag (_ : Unit) : Nat := 244
def concurrency (_ : Unit) : UInt32 := 1

def ioZero : BaseIO Nat := return 0
def ignoreNat (_ : Nat) : BaseIO Unit := return
def noEnv (_ : @& String) : BaseIO (Option String) := return none
def samePath (p : String) : IO String := return p
def randomBytes (n : USize) : IO ByteArray := return ⟨.replicate n.toNat 0⟩
def appPath : IO String := return "lean"
def now : IO (Int × Int) := return (0, 0)

def notAvailable : IO α := throw (.userError "not available in the abstract machine")
def noFile (p : @& String) : IO Unit := throw (.noFileOrDirectory p 2 "no files in the abstract machine")
def noOpen (p : @& String) (_ : UInt8) : IO Unit := noFile p
def noRemove (p : @& String) : IO Unit := noFile p
def noTemp : IO Unit := notAvailable

/-! ## Streams -/

@[extern "lean_machine_output"]
opaque output (s : @& String) : BaseIO Unit

def machineStream : IO.FS.Stream where
  flush := return
  read _ := return .empty
  write b := output (String.fromUTF8! b)
  getLine := return ""
  putStr s := output s
  isTty := return false

/-- As in Lean, each thread has its own streams. The maps only have the threads that
changed theirs. -/
abbrev Streams := Std.HashMap UInt64 IO.FS.Stream

initialize stdinRef : IO.Ref Streams ← IO.mkRef {}
initialize stdoutRef : IO.Ref Streams ← IO.mkRef {}
initialize stderrRef : IO.Ref Streams ← IO.mkRef {}

def getStream (r : IO.Ref Streams) : BaseIO IO.FS.Stream := do
  return (← r.get).getD (← IO.getTID) machineStream

unsafe def setStream (r : IO.Ref Streams) (s : IO.FS.Stream) : BaseIO IO.FS.Stream := do
  let old ← getStream r
  let id ← IO.getTID
  r.modify fun m => if ptrEq s machineStream then m.erase id else m.insert id s
  return old

def getStdin : BaseIO IO.FS.Stream := getStream stdinRef
def getStdout : BaseIO IO.FS.Stream := getStream stdoutRef
def getStderr : BaseIO IO.FS.Stream := getStream stderrRef
unsafe def setStdin (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stdinRef s
unsafe def setStdout (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stdoutRef s
unsafe def setStderr (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stderrRef s

/-! ## Tasks -/

/-- The first task in the list that has finished, or failing that the first task. -/
def waitAny {α : Type} (tasks : @& List (Task α)) (_h : tasks.length > 0) : BaseIO α :=
  go tasks
where
  go : List (Task α) → BaseIO α
    | [] => match tasks, _h with | t :: _, _ => IO.wait t
    | t :: ts => do if (← IO.getTaskState t) matches .finished then IO.wait t else go ts

/-- A lock is a reference whose value the holder has taken, so others wait for it. If only one
thread runs at a time, its holder waits for something else, and taking it again traps. -/
def mutexNew : BaseIO (IO.Ref Bool) := IO.mkRef false
unsafe def mutexLock (m : @& IO.Ref Bool) : BaseIO Unit := do
  if ← m.take then panic! "not a lock"
def mutexUnlock (m : @& IO.Ref Bool) : BaseIO Unit := m.set false

unsafe def getOrBlock {α : Type} [Nonempty α] (o : Option α) : α :=
  match o with
  | some a => a
  | none => have : Inhabited α := ⟨unsafeCast ()⟩; panic! "promise dropped"

/-! ## Debugging and the runtime -/

def trace {α : Type} (_ : String) (f : Unit → α) : α := f ()
def sleep {α : Type} (_ : UInt32) (f : Unit → α) : α := f ()
def profile {α : Type} (_ : @& String) (_ : @& Options) (f : Unit → α) (_ : Name) : α := f ()
def forget {α : Type} (_ : α) : BaseIO Unit := return
def deepCopy {α : Type} (a : @& α) : IO α := return a
def noModule (_ : @& Name) : BaseIO Unit := return

unsafe def shareCommon {σ : Type} {α : Type} (_ : @& Unit) (s : σ) (a : α) : α × σ := (a, s)
def shareEq (_ _ : @& Unit) : Bool := false
def shareHash (_ : @& Unit) : UInt64 := 0

/-! ## Constants of imported modules

Lean caches these lookups; here they are computed each time. -/

def cacheNew : BaseIO Unit := return

@[extern "lean_imported_consts_find_entry_core"]
opaque findEntryCore (t : Unit) (n : Name) : Option (Unit × Nat)
@[extern "lean_imported_extra_consts_find_entry_core"]
opaque findExtraEntryCore (t : Unit) (n : Name) : Option (Unit × Nat)

def findEntry (_ : @& Unit) (t : @& Unit) (n : @& Name) : Option (Unit × Nat) := findEntryCore t n
def findModIdx (_ : @& Unit) (t : @& Unit) (n : @& Name) : Nat :=
  match findEntryCore t n with | some (_, i) => i + 1 | none => 0
def findExtraModIdx (_ : @& Unit) (t : @& Unit) (n : @& Name) : Nat :=
  match findExtraEntryCore t n with | some (_, i) => i + 1 | none => 0

/-! ## Data stored in expressions and levels -/

/-- As Lean's runtime does it: the number if it fits in 64 bits, else its 64-bit digits mixed in order,
from the lowest. -/
def natHash (n : @& Nat) : UInt64 := Id.run do
  let mut h : UInt64 := (n % 2 ^ 64).toUInt64
  let mut m := n >>> 64
  while m > 0 do
    h := mixHash h (m % 2 ^ 64).toUInt64
    m := m >>> 64
  return h

def levelMkData (h : UInt64) (depth : Nat) (hasMVar hasParam : Bool) : UInt64 :=
  if depth > 16777215 then panic! "universe level depth is too big"
  else (h &&& (0xffffffff : UInt64)) ||| (hasMVar.toUInt64 <<< 32) ||| (hasParam.toUInt64 <<< 33) |||
    (depth.toUInt64 <<< 40)

def exprMkData (h : UInt32) (range : Nat) (depth : UInt32)
    (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : UInt64 :=
  if range > 1048575 then panic! "too many bound variables"
  else
    let depth := if depth > 255 then 255 else depth
    h.toUInt64 ||| (depth.toUInt64 <<< 32) ||| (hasFVar.toUInt64 <<< 40) |||
      (hasExprMVar.toUInt64 <<< 41) ||| (hasLevelMVar.toUInt64 <<< 42) |||
      (hasLevelParam.toUInt64 <<< 43) ||| (range.toUInt64 <<< 44)

def exprMkAppData (f a : UInt64) : UInt64 :=
  let df := (f >>> 32) &&& 255
  let da := (a >>> 32) &&& 255
  let d := (if df < da then da else df) + 1
  let d := if d > 255 then 255 else d
  let rf := f >>> 44
  let ra := a >>> 44
  let r := if rf < ra then ra else rf
  ((f ||| a) &&& ((15 : UInt64) <<< 40)) ||| (mixHash32 f.toUInt32 a.toUInt32).toUInt64 ||| (d <<< 32) |||
    (r <<< 44)

/-! ## Comparing levels and expressions -/

unsafe def levelEq (a b : @& Level) : Bool :=
  if ptrEq a b then true
  else if a.data != b.data then false
  else match a, b with
    | .zero, .zero => true
    | .succ a, .succ b => levelEq a b
    | .max a b, .max c d | .imax a b, .imax c d => levelEq a c && levelEq b d
    | .param a, .param b => a == b
    | .mvar a, .mvar b => a.name == b.name
    | _, _ => false

unsafe def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Below this depth a term is small enough to visit again instead of remembering. -/
def shallow : UInt32 := 6

abbrev PairSet := Std.HashSet (USize × USize)

unsafe def exprEqAux (binders : Bool) (a b : Expr) : StateM PairSet Bool := do
  if ptrEq a b then return true
  if a.data != b.data then return false
  if a.approxDepth ≥ shallow then
    let k := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if (← get).contains k then return true
    modify (·.insert k)
  match a, b with
  | .bvar i, .bvar j => return i == j
  | .fvar i, .fvar j => return i.name == j.name
  | .mvar i, .mvar j => return i.name == j.name
  | .sort u, .sort v => return levelEq u v
  | .lit l, .lit m => return l == m
  | .const n us, .const m vs => return n == m && levelsEq us vs
  | .app f x, .app g y => exprEqAux binders x y <&&> exprEqAux binders f g
  | .lam n d b i, .lam n' d' b' i' | .forallE n d b i, .forallE n' d' b' i' =>
    if binders && (n != n' || i != i') then return false
    exprEqAux binders d d' <&&> exprEqAux binders b b'
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
    if nd != nd' || binders && n != n' then return false
    exprEqAux binders t t' <&&> exprEqAux binders v v' <&&> exprEqAux binders b b'
  | .mdata m e, .mdata m' e' => exprEqAux binders e e' <&&> return m == m'
  | .proj s i e, .proj s' i' e' =>
    if i != i' || s != s' then return false
    exprEqAux binders e e'
  | _, _ => return false

unsafe def exprEqv (a b : @& Expr) : Bool := (exprEqAux false a b).run' {}
unsafe def exprEqual (a b : @& Expr) : Bool := (exprEqAux true a b).run' {}
/-- Never runs out, so the budget is ignored. The answers are 0 for no and 1 for yes. -/
unsafe def exprEqualBudgeted (a b : @& Expr) (_ : USize) : BaseIO Bool := return exprEqual a b
unsafe def exprEqvBudgeted (a b : @& Expr) (_ : USize) : BaseIO Bool := return exprEqv a b

def levelKind : Level → Nat
  | .zero => 0 | .succ _ => 1 | .max .. => 2 | .imax .. => 3 | .param _ => 4 | .mvar _ => 5

def nameLt (a b : Name) : Bool := (Name.cmp a b) == .lt

unsafe def levelLt (useHash : Bool) (a b : Level) : Bool :=
  if ptrEq a b then false
  else if a.depth != b.depth then a.depth < b.depth
  else if levelKind a != levelKind b then levelKind a < levelKind b
  else if useHash && a.hash != b.hash then a.hash < b.hash
  else if levelEq a b then false
  else match a, b with
    | .param a, .param b => nameLt a b
    | .mvar a, .mvar b => nameLt a.name b.name
    | .succ a, .succ b => levelLt useHash a b
    | .max a b, .max c d | .imax a b, .imax c d =>
      if levelEq a c then levelLt useHash b d else levelLt useHash a c
    | _, _ => false

unsafe def levelsLt (useHash : Bool) : List Level → List Level → Bool
  | [], bs => !bs.isEmpty
  | _, [] => false
  | a :: as, b :: bs => if levelEq a b then levelsLt useHash as bs else levelLt useHash a b

def exprKind : Expr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5
  | .lam .. => 6 | .forallE .. => 7 | .letE .. => 8 | .lit _ => 9 | .mdata .. => 10 | .proj .. => 11

unsafe def exprLtAux (h : Bool) (a b : Expr) : Bool :=
  if ptrEq a b then false
  else if exprKind a != exprKind b then exprKind a < exprKind b
  else if h && a.hash != b.hash then a.hash < b.hash
  else if exprEqv a b then false
  else match a, b with
    | .lit a, .lit b => Literal.lt a b
    | .bvar a, .bvar b => a < b
    | .mdata _ a, .mdata _ b => exprLtAux h a b
    | .proj s i a, .proj t j b =>
      if !exprEqv a b then exprLtAux h a b
      else if s != t then nameLt s t else i < j
    | .const n us, .const m vs => if n != m then nameLt n m else levelsLt h us vs
    | .app f a, .app g b => if exprEqv f g then exprLtAux h a b else exprLtAux h f g
    | .lam _ d b _, .lam _ d' b' _ | .forallE _ d b _, .forallE _ d' b' _ =>
      if exprEqv d d' then exprLtAux h b b' else exprLtAux h d d'
    | .letE _ t v b n, .letE _ t' v' b' n' =>
      if n != n' then !n
      else if !exprEqv t t' then exprLtAux h t t'
      else if !exprEqv v v' then exprLtAux h v v'
      else exprLtAux h b b'
    | .sort u, .sort v => levelLt h u v
    | .fvar a, .fvar b => nameLt a.name b.name
    | .mvar a, .mvar b => nameLt a.name b.name
    | _, _ => false

unsafe def exprLt (a b : @& Expr) : Bool := exprLtAux false a b
unsafe def exprQuickLt (a b : @& Expr) : Bool := exprLtAux true a b

/-! ## Replacing inside expressions -/

abbrev Cache := Std.HashMap (USize × Nat) Expr

/-- Replace subterms. `skip` says that nothing in a term changes; `leaf` gives a
replacement. Both are given the number of binders crossed. -/
@[specialize] unsafe def replaceAux (skip : Expr → Nat → Bool) (leaf : Expr → Nat → Option Expr)
    (e : @& Expr) (o : Nat) : StateM Cache Expr := do
  if skip e o then return e
  if let some r := leaf e o then return r
  let deep := e.approxDepth ≥ shallow
  if deep then
    if let some r := (← get)[(ptrAddrUnsafe e, o)]? then return r
  let r ← match e with
    | .app f a => pure <| e.updateApp! (← replaceAux skip leaf f o) (← replaceAux skip leaf a o)
    | .lam _ d b _ =>
      pure <| e.updateLambdaE! (← replaceAux skip leaf d o) (← replaceAux skip leaf b (o + 1))
    | .forallE _ d b _ =>
      pure <| e.updateForallE! (← replaceAux skip leaf d o) (← replaceAux skip leaf b (o + 1))
    | .letE _ t v b _ =>
      pure <| e.updateLetE! (← replaceAux skip leaf t o) (← replaceAux skip leaf v o)
        (← replaceAux skip leaf b (o + 1))
    | .mdata _ b => pure <| e.updateMData! (← replaceAux skip leaf b o)
    | .proj _ _ b => pure <| e.updateProj! (← replaceAux skip leaf b o)
    | _ => pure e
  if deep then modify (·.insert (ptrAddrUnsafe e, o) r)
  return r

unsafe def liftBVars (e : @& Expr) (s d : @& Nat) : Expr :=
  if d = 0 || s ≥ e.looseBVarRange then e
  else (replaceAux (fun e o => s + o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i => if i ≥ s + o then some (.bvar (i + d)) else none
      | _ => none) e 0).run' {}

unsafe def lowerBVars (e : @& Expr) (s d : @& Nat) : Expr :=
  if d = 0 || s < d || s ≥ e.looseBVarRange then e
  else (replaceAux (fun e o => s + o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i => if i ≥ s + o then some (.bvar (i - d)) else none
      | _ => none) e 0).run' {}

unsafe def hasLooseBVar (e : @& Expr) (i : @& Nat) : Bool :=
  if i ≥ e.looseBVarRange then false
  else match e with
    | .bvar j => i == j
    | .app f a => hasLooseBVar a i || hasLooseBVar f i
    | .lam _ d b _ | .forallE _ d b _ => hasLooseBVar d i || hasLooseBVar b (i + 1)
    | .letE _ t v b _ => hasLooseBVar t i || hasLooseBVar v i || hasLooseBVar b (i + 1)
    | .mdata _ b | .proj _ _ b => hasLooseBVar b i
    | _ => false

/-- Replace loose variable `i` by `subst i` for `i < n`, and lower the others by `n`. -/
@[specialize] unsafe def instantiateCore (e : @& Expr) (n : Nat) (subst : Nat → Expr) : Expr :=
  if n = 0 || e.looseBVarRange = 0 then e
  else (replaceAux (fun e o => o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i =>
        if i < o then none
        else if i < o + n then some (liftBVars (subst (i - o)) 0 o)
        else some (.bvar (i - n))
      | _ => none) e 0).run' {}

unsafe def instantiate1 (e v : @& Expr) : Expr := instantiateCore e 1 fun _ => v
unsafe def instantiate (e : @& Expr) (vs : @& Array Expr) : Expr :=
  instantiateCore e vs.size fun i => vs[i]!
unsafe def instantiateRev (e : @& Expr) (vs : @& Array Expr) : Expr :=
  instantiateCore e vs.size fun i => vs[vs.size - 1 - i]!
unsafe def instantiateRange (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRange"
  else instantiateCore e (n - b) fun i => vs[b + i]!
unsafe def instantiateRevRange (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRevRange"
  else instantiateCore e (n - b) fun i => vs[n - 1 - i]!

unsafe def abstractRange (e : @& Expr) (n : @& Nat) (xs : @& Array Expr) : Expr :=
  if !e.hasFVar && !e.hasMVar then e
  else
    let n := min n xs.size
    let rec find (same : Expr → Bool) (o i : Nat) : Option Expr :=
      match i with
      | 0 => none
      | i + 1 => if same xs[i]! then some (.bvar (o + n - i - 1)) else find same o i
    (replaceAux (fun e _ => !e.hasFVar && !e.hasMVar)
      (fun e o => match e with
        | .fvar x => find (fun | .fvar y => x.name == y.name | _ => false) o n
        | .mvar x => find (fun | .mvar y => x.name == y.name | _ => false) o n
        | _ => none) e 0).run' {}

unsafe def abstract (e : @& Expr) (xs : @& Array Expr) : Expr := abstractRange e xs.size xs

@[specialize] unsafe def replaceCore (f : Expr → Option Expr) (e : @& Expr) :
    StateM (Std.HashMap USize Expr) Expr := do
  if let some r := (← get)[ptrAddrUnsafe e]? then return r
  let r ← match f e with
    | some r => pure r
    | none => match e with
      | .app g a => pure <| e.updateApp! (← replaceCore f g) (← replaceCore f a)
      | .lam _ d b _ => pure <| e.updateLambdaE! (← replaceCore f d) (← replaceCore f b)
      | .forallE _ d b _ => pure <| e.updateForallE! (← replaceCore f d) (← replaceCore f b)
      | .letE _ t v b _ =>
        pure <| e.updateLetE! (← replaceCore f t) (← replaceCore f v) (← replaceCore f b)
      | .mdata _ b => pure <| e.updateMData! (← replaceCore f b)
      | .proj _ _ b => pure <| e.updateProj! (← replaceCore f b)
      | _ => pure e
  modify (·.insert (ptrAddrUnsafe e) r)
  return r

unsafe def replaceExpr (f : @& (Expr → Option Expr)) (e : @& Expr) : Expr :=
  (replaceCore f e).run' {}

unsafe def instantiateLevelParams (e : @& Expr) (ps : @& List Name) (us : @& List Level) : Expr :=
  if !e.hasLevelParam then e
  else (replaceAux (fun e _ => !e.hasLevelParam)
    (fun e _ => match e with
      | .const _ vs => some (e.updateConst! (vs.map (·.instantiateParams ps us)))
      | .sort u => some (e.updateSort! (u.instantiateParams ps us))
      | _ => none) e 0).run' {}

/-- Search before subterms. `p` answers 0 for found, 1 to search the subterms, 2 to skip them. -/
@[specialize] unsafe def findCore (partialApps : Bool) (p : Expr → UInt8) (e : @& Expr) (skipTest : Bool) :
    StateM (Std.HashSet USize) (Option Expr) := do
  let deep := !skipTest && e.approxDepth ≥ shallow
  if deep then
    if (← get).contains (ptrAddrUnsafe e) then return none
    modify (·.insert (ptrAddrUnsafe e))
  let r := if skipTest then 1 else p e
  if r == 0 then return some e
  if r == 2 then return none
  match e with
  | .app f a =>
    if let some r ← findCore partialApps p f (!partialApps && f.isApp) then return some r
    findCore partialApps p a false
  | .lam _ d b _ | .forallE _ d b _ =>
    if let some r ← findCore partialApps p d false then return some r
    findCore partialApps p b false
  | .letE _ t v b _ =>
    if let some r ← findCore partialApps p t false then return some r
    if let some r ← findCore partialApps p v false then return some r
    findCore partialApps p b false
  | .mdata _ b | .proj _ _ b => findCore partialApps p b false
  | _ => return none

unsafe def findExpr (p : @& (Expr → Bool)) (e : @& Expr) : Option Expr :=
  (findCore true (fun e => if p e then 0 else 1) e false).run' {}
unsafe def findExtExpr (p : @& (Expr → Expr.FindStep)) (e : @& Expr) : Option Expr :=
  (findCore false (fun e => match p e with | .found => 0 | .visit => 1 | .done => 2) e false).run' {}

def exprToString (e : @& Expr) : String := toString (repr e)

def byteSliceBeq (a b : @& ByteSlice) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]? != b[i]? then return false
  return true

/-! ## The kernel

The environment gets what a declaration adds to it, but nobody checks the declaration. -/

@[extern "lean_environment_add"]
opaque envAdd (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment
@[extern "lean_environment_mark_quot_init"]
opaque markQuotInit (env : Kernel.Environment) : Kernel.Environment
@[extern "lean_environment_quot_init"]
opaque isQuotInit (env : Kernel.Environment) : Bool
@[extern "lean_elab_environment_update_base_after_kernel_add"]
opaque updateBase (env : Environment) (kenv : Kernel.Environment) : Environment

def addDeclCore (env : Kernel.Environment) (d : Declaration) :
    Except Kernel.Exception Kernel.Environment := do
  if d matches .quotDecl && isQuotInit env then return env
  let env := (← Kernel.declareIn env d).foldl envAdd env
  return if d matches .quotDecl then markQuotInit env else env

def kernelAddDecl (env : Kernel.Environment) (_ _ : USize) (d : @& Declaration)
    (_ : @& Option IO.CancelToken) : Except Kernel.Exception Kernel.Environment :=
  addDeclCore env d
def kernelAddUnchecked (env : Kernel.Environment) (d : @& Declaration) :
    Except Kernel.Exception Kernel.Environment :=
  addDeclCore env d
def elabAddDecl (env : Environment) (_ _ : USize) (d : @& Declaration)
    (_ : @& Option IO.CancelToken) : Except Kernel.Exception Environment :=
  updateBase env <$> addDeclCore env.toKernelEnv d
def elabAddUnchecked (env : Environment) (d : @& Declaration) : Except Kernel.Exception Environment :=
  updateBase env <$> addDeclCore env.toKernelEnv d

def casesOn (env : Kernel.Environment) (n : @& Name) : Except Kernel.Exception Declaration :=
  Kernel.mkCasesOn env.find? n

/-- The type that a term has if it has one. -/
def kernelCheck (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  Kernel.runIn env.toKernelEnv.find? lctx (Kernel.infer · ) e
def kernelWhnf (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  Kernel.runIn env.toKernelEnv.find? lctx (Kernel.whnf ·) e

end LeanMachine.Support
