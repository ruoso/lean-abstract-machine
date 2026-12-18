import Lean

/-!
# Adding declarations, without checking them

Lean's kernel does two jobs: it checks a declaration, and it works out what an
inductive type or `Quot` adds to the environment. This file only does the second, in
Lean, with the same results as the C++ code (`kernel/inductive.cpp`, `kernel/quot.cpp`,
`library/constructions/cases_on.cpp`).

Nothing here is trusted. A program on the machine can add a false theorem to its own
environment; the external checker, which sees the output, rejects it.
-/

namespace LeanMachine.Kernel

open Lean

abbrev Find := Name → Option ConstantInfo

structure Local where
  name : Name
  type : Expr
  info : BinderInfo

structure State where
  next : Nat := 0
  locals : Std.HashMap Name Local := {}
  added : Std.HashMap Name ConstantInfo := {}
  order : Array ConstantInfo := #[]

abbrev M := ReaderT Find <| StateT State <| Except Kernel.Exception

def fail (s : String) : M α := throw (.other s)

def find? (n : Name) : M (Option ConstantInfo) := do
  if let some c := (← get).added[n]? then return some c
  return (← read) n

def getConst (n : Name) : M ConstantInfo := do
  let some c ← find? n | fail s!"(kernel) unknown constant '{n}'"
  return c

def getInduct (n : Name) : M InductiveVal := do
  let .inductInfo v ← getConst n | fail s!"'{n}' is not an inductive type"
  return v

def add (c : ConstantInfo) : M Unit :=
  modify fun s => { s with added := s.added.insert c.name c, order := s.order.push c }

/-! ## Local variables -/

def mkLocal (name : Name) (type : Expr) (info : BinderInfo := .default) : M Expr := do
  let s ← get
  let id := .num `_machine s.next
  set { s with next := s.next + 1, locals := s.locals.insert id ⟨name, type, info⟩ }
  return .fvar ⟨id⟩

def getLocal (x : Expr) : M Local := do
  let some l := (← get).locals[x.fvarId!.name]? | fail "(kernel) unknown free variable"
  return l

def mkBinding (lam : Bool) (xs : Array Expr) (b : Expr) : M Expr := do
  let mut r := b.abstract xs
  for i in [0:xs.size] do
    let i := xs.size - 1 - i
    let l ← getLocal xs[i]!
    let t := l.type.abstractRange i xs
    r := if lam then .lam l.name t r l.info else .forallE l.name t r l.info
  return r

def mkPi (xs : Array Expr) (b : Expr) : M Expr := mkBinding false xs b
def mkLam (xs : Array Expr) (b : Expr) : M Expr := mkBinding true xs b

/-- A variable for the first binder of a function type, as `add_inductive_fn` makes them. -/
def localFor (n : Name) (d : Expr) (i : BinderInfo) : M Expr :=
  mkLocal n d.consumeTypeAnnotations i

/-! ## Reduction and types -/

def natOp? (n : Name) : Option (Nat → Nat → Expr) :=
  let num (f : Nat → Nat → Nat) : Option (Nat → Nat → Expr) := some fun a b => .lit (.natVal (f a b))
  let bool (f : Nat → Nat → Bool) : Option (Nat → Nat → Expr) :=
    some fun a b => .const (if f a b then ``true else ``false) []
  match n with
  | ``Nat.add => num (· + ·)
  | ``Nat.sub => num (· - ·)
  | ``Nat.mul => num (· * ·)
  | ``Nat.pow => num fun a b => if b ≤ 2 ^ 24 then a ^ b else 0
  | ``Nat.gcd => num Nat.gcd
  | ``Nat.mod => num (· % ·)
  | ``Nat.div => num (· / ·)
  | ``Nat.beq => bool (· == ·)
  | ``Nat.ble => bool fun a b => a ≤ b
  | ``Nat.land => num (· &&& ·)
  | ``Nat.lor => num (· ||| ·)
  | ``Nat.xor => num (· ^^^ ·)
  | ``Nat.shiftLeft => num fun a b => if b ≤ 2 ^ 24 then a <<< b else 0
  | ``Nat.shiftRight => num (· >>> ·)
  | _ => none

def natValue? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

def natToCtor : Nat → Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (.lit (.natVal n))

def stringToCtor (s : String) : Expr :=
  let char := .const ``Char []
  .app (.const ``String.ofList []) <| s.toList.foldr
    (fun c r => mkApp3 (.const ``List.cons [0]) char
      (.app (.const ``Char.ofNat []) (.lit (.natVal c.toNat))) r)
    (.app (.const ``List.nil [0]) char)

def isCtorApp (e : Expr) : M Bool := do
  let .const n _ := e.getAppFn | return false
  return (← find? n) matches some (.ctorInfo _)

def isZeroLevel : Level → Bool
  | .zero => true
  | .max a b => isZeroLevel a && isZeroLevel b
  | .imax _ b => isZeroLevel b
  | _ => false

mutual

partial def whnfCore (e : Expr) : M Expr := do
  match e with
  | .mdata _ b => whnfCore b
  | .letE _ _ v b _ => whnfCore (b.instantiate1 v)
  | .proj _ i s =>
    let mut c ← whnf s
    if let .lit (.strVal s) := c then c ← whnf (stringToCtor s)
    let .const n _ := c.getAppFn | return e
    let some (.ctorInfo v) ← find? n | return e
    let args := c.getAppArgs
    if h : v.numParams + i < args.size then whnfCore args[v.numParams + i] else return e
  | .app .. =>
    let f := e.getAppFn
    let f' ← whnfCore f
    if f'.isLambda then whnfCore (f'.betaRev e.getAppRevArgs)
    else if f' == f then
      match ← reduceRec e with
      | some r => whnfCore r
      | none => return e
    else whnfCore (mkAppN f' e.getAppArgs)
  | _ => return e

partial def reduceRec (e : Expr) : M (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let args := e.getAppArgs
  if n == ``Quot.lift || n == ``Quot.ind then
    let pos := if n == ``Quot.lift then 5 else 4
    if args.size ≤ pos then return none
    let mk ← whnf args[pos]!
    unless mk.getAppFn.isConstOf ``Quot.mk && mk.getAppNumArgs == 3 do return none
    return some (mkAppN (.app args[3]! mk.appArg!) (args.extract (pos + 1) args.size))
  let some (.recInfo v) ← find? n | return none
  let at_ := v.getMajorIdx
  if at_ ≥ args.size then return none
  let mut major := args[at_]!
  if v.k then major ← toCtorWhenK v major
  major ← whnf major
  match major with
  | .lit (.natVal n) => major := natToCtor n
  | .lit (.strVal s) => major ← whnf (stringToCtor s)
  | _ => major ← toCtorWhenStructure v major
  let .const c _ := major.getAppFn | return none
  let some rule := v.rules.find? (·.ctor == c) | return none
  let margs := major.getAppArgs
  if rule.nfields > margs.size || us.length != v.levelParams.length then return none
  let rhs := rule.rhs.instantiateLevelParams v.levelParams us
  let rhs := mkAppN rhs (args.extract 0 (v.numParams + v.numMotives + v.numMinors))
  let rhs := mkAppN rhs (margs.extract (margs.size - rule.nfields) margs.size)
  return some (mkAppN rhs (args.extract (at_ + 1) args.size))

partial def toCtorWhenK (v : RecursorVal) (e : Expr) : M Expr := do
  let t ← whnf (← infer e)
  let .const n us := t.getAppFn | return e
  if n != v.getMajorInduct then return e
  let some c := (← getInduct n).ctors.head? | return e
  let r := mkAppN (.const c us) (t.getAppArgs.extract 0 v.numParams)
  return if ← sameType t (← infer r) then r else e

partial def toCtorWhenStructure (v : RecursorVal) (e : Expr) : M Expr := do
  let some (.inductInfo i) ← find? v.getMajorInduct | return e
  let [c] := i.ctors | return e
  if i.numIndices != 0 || i.isRec then return e
  if ← isCtorApp e then return e
  let t ← whnf (← infer e)
  let .const n us := t.getAppFn | return e
  if n != i.name then return e
  let first ← getConst v.all.head!
  if v.levelParams.length == first.levelParams.length then return e
  let some (.ctorInfo cv) ← find? c | return e
  let r := mkAppN (.const c us) (t.getAppArgs.extract 0 cv.numParams)
  return (List.range cv.numFields).foldl (fun r j => .app r (.proj n j e)) r

/-- Weak head normal form, unfolding every definition. -/
partial def whnf (e : Expr) : M Expr := do
  match e with
  | .mdata _ b => whnf b
  | .bvar _ | .sort _ | .mvar _ | .forallE .. | .lit _ | .fvar _ | .lam .. => return e
  | _ =>
    let e ← whnfCore e
    if let some r ← reduceNat e then return r
    let .const n us := e.getAppFn | return e
    let some c ← find? n | return e
    if us.length != c.levelParams.length then return e
    let value ← match c with
      | .defnInfo v => pure v.value
      | .thmInfo v => pure v.value
      | _ => return e
    whnf ((value.instantiateLevelParams c.levelParams us).betaRev e.getAppRevArgs)

partial def reduceNat (e : Expr) : M (Option Expr) := do
  if e.hasFVar then return none
  match e with
  | .app (.const ``Nat.succ _) a =>
    return (natValue? (← whnf a)).map fun n => .lit (.natVal (n + 1))
  | .app (.app (.const f _) a) b =>
    let some op := natOp? f | return none
    let some a := natValue? (← whnf a) | return none
    let some b := natValue? (← whnf b) | return none
    return some (op a b)
  | _ => return none

/-- The type of a term that is assumed to have one. -/
partial def infer (e : Expr) : M Expr := do
  match e with
  | .fvar _ => return (← getLocal e).type
  | .sort u => return .sort (.succ u)
  | .const n us =>
    let c ← getConst n
    return c.type.instantiateLevelParams c.levelParams us
  | .lit l => return l.type
  | .mdata _ b => infer b
  | .app .. =>
    let args := e.getAppArgs
    let mut t ← infer e.getAppFn
    let mut j := 0
    for i in [0:args.size] do
      if let .forallE _ _ b _ := t then t := b
      else
        let .forallE _ _ b _ ← whnf (t.instantiateRevRange j i args)
          | fail "(kernel) function expected"
        t := b
        j := i
    return t.instantiateRevRange j args.size args
  | .lam n d b i =>
    let x ← mkLocal n d i
    mkPi #[x] (← infer (b.instantiate1 x))
  | .forallE n d b i =>
    let u ← sortOf d
    let x ← mkLocal n d i
    return .sort (mkLevelIMax' u (← sortOf (b.instantiate1 x)))
  | .letE _ _ v b _ => infer (b.instantiate1 v)
  | .proj _ i s =>
    let t ← whnf (← infer s)
    let .const n us := t.getAppFn | fail "(kernel) invalid projection"
    let some c := (← getInduct n).ctors.head? | fail "(kernel) invalid projection"
    let c ← getConst c
    let mut r := c.type.instantiateLevelParams c.levelParams us
    for a in t.getAppArgs do
      let .forallE _ _ b _ ← whnf r | fail "(kernel) invalid projection"
      r := b.instantiate1 a
    for j in [0:i] do
      let .forallE _ _ b _ ← whnf r | fail "(kernel) invalid projection"
      r := b.instantiate1 (.proj n j s)
    let .forallE _ d _ _ ← whnf r | fail "(kernel) invalid projection"
    return d
  | .bvar _ | .mvar _ => fail "(kernel) term with a loose variable"

/-- The universe level of a type. -/
partial def sortOf (t : Expr) : M Level := do
  let .sort u ← whnf (← infer t) | fail "(kernel) type expected"
  return u

/-- Compares types by reducing both. May say no to equal types. -/
partial def sameType (a b : Expr) : M Bool := do
  if a == b then return true
  match ← whnf a, ← whnf b with
  | .sort u, .sort v => return u.isEquiv v
  | .forallE _ d b _, .forallE n d' b' i | .lam _ d b _, .lam n d' b' i =>
    if !(← sameType d d') then return false
    let x ← mkLocal n d' i
    sameType (b.instantiate1 x) (b'.instantiate1 x)
  | a, b =>
    if a == b then return true
    let as := a.getAppArgs
    let bs := b.getAppArgs
    if as.size != bs.size || as.isEmpty || a.getAppFn != b.getAppFn then return false
    for x in as, y in bs do
      if !(← sameType x y) then return false
    return true

end

/-! ## Inductive types -/

def mentions (names : Array Name) (e : Expr) : Bool :=
  (e.find? fun | .const n _ => names.contains n | _ => false).isSome

/-- An inductive declaration without nested occurrences. -/
structure Decl where
  lparams : List Name
  nparams : Nat
  types : Array InductiveType
  isUnsafe : Bool

structure RecInfo where
  motive : Expr
  indices : Array Expr
  major : Expr
  deriving Inhabited

/-- What the functions below need to know about the declaration. -/
structure Ctx extends Decl where
  levels : List Level
  params : Array Expr
  /-- The number of indices of each type. -/
  nindices : Array Nat

def Ctx.names (c : Ctx) : Array Name := c.types.map (·.name)

/-- If `t` is one of the types being declared, applied to the parameters: which one. -/
def Ctx.indApp? (c : Ctx) (t : Expr) : Option Nat := do
  let .const n _ := t.getAppFn | none
  let i ← c.types.findIdx? (·.name == n)
  let args := t.getAppArgs
  guard (args.size == c.nparams + c.nindices[i]!)
  guard (args.extract 0 c.nparams == c.params)
  guard (!(args.extract c.nparams args.size).any (mentions c.names))
  return i

def Ctx.indApp (c : Ctx) (t : Expr) : M (Nat × Array Expr) := do
  let some i := c.indApp? t
    | fail "(kernel) invalid occurrence of an inductive type being declared"
  return (i, t.getAppArgs.extract c.nparams t.getAppNumArgs)

/-- Introduce variables for the arguments of a function type after the parameters,
reducing the type if asked to. -/
partial def Ctx.fields (c : Ctx) (reduce : Bool) (t : Expr) : M (Array Expr × Array Expr × Expr) := do
  let rec go (i : Nat) (t : Expr) (xs doms : Array Expr) := do
    let t ← if reduce then whnf t else pure t
    match t with
    | .forallE n d b bi =>
      if i < c.nparams then go (i + 1) (b.instantiate1 c.params[i]!) xs doms
      else
        let x ← localFor n d bi
        go (i + 1) (b.instantiate1 x) (xs.push x) (doms.push d)
    | t => return (xs, doms, t)
  go 0 t #[] #[]

/-- The arguments of a constructor argument's type, and what it returns. -/
partial def telescope (t : Expr) (xs : Array Expr := #[]) : M (Array Expr × Expr) := do
  match ← whnf t with
  | .forallE n d b i =>
    let x ← localFor n d i
    telescope (b.instantiate1 x) (xs.push x)
  | t => return (xs, t)

def Ctx.isRecursive (c : Ctx) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ d b _ => mentions c.names d || go b
    | _ => false
  c.types.any (·.ctors.any (go ·.type))

def Ctx.isReflexive (c : Ctx) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ d b _ => d.isForall && mentions c.names d || go b
    | _ => false
  c.types.any (·.ctors.any (go ·.type))

def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

def Ctx.elimOnlyProp (c : Ctx) (result : Level) : M Bool := do
  if result.isNeverZero then return false
  if c.types.size > 1 then return true
  match c.types[0]!.ctors with
  | [] => return false
  | [ctor] =>
    let (xs, _, t) ← c.fields false ctor.type
    let args := t.getAppArgs
    for x in xs do
      if !isZeroLevel (← sortOf (← getLocal x).type) && !args.contains x then return true
    return false
  | _ => return true

partial def freshLevel (used : List Name) (i : Nat := 0) : Name :=
  let n := if i = 0 then `u else (`u).appendIndexAfter i
  if used.contains n then freshLevel used (i + 1) else n

/-- The constructor's variables, those that are recursive arguments, and its result type. -/
def Ctx.ctorArgs (c : Ctx) (t : Expr) : M (Array Expr × Array Expr × Expr) := do
  let (xs, doms, t) ← c.fields false t
  let mut recs := #[]
  for x in xs, d in doms do
    if (c.indApp? (← telescope d).2).isSome then recs := recs.push x
  return (xs, recs, t)

/-- Everything an inductive declaration adds. Nothing about it is checked. -/
def addInductiveCore (d : Decl) (numNested : Nat) : M Unit := do
  let levels := d.lparams.map Level.param
  -- The types.
  let mut params := #[]
  let mut nindices := #[]
  let mut result := Level.zero
  for ty in d.types, k in [0:d.types.size] do
    let mut t ← whnf ty.type
    let mut i := 0
    repeat
      let .forallE n dom b bi := t | break
      if i < d.nparams then
        if k == 0 then params := params.push (← localFor n dom bi)
        t ← whnf (b.instantiate1 params[i]!)
      else t ← whnf (b.instantiate1 (← localFor n dom bi))
      i := i + 1
    if i < d.nparams then
      fail "(kernel) number of parameters mismatch in inductive datatype declaration"
    let .sort u := t | fail "(kernel) type expected"
    if k == 0 then result := u
    nindices := nindices.push (i - d.nparams)
  let c : Ctx := { d with levels, params, nindices }
  let all := c.names.toList
  let isRec := c.isRecursive
  let isReflexive := c.isReflexive
  for ty in d.types, i in [0:d.types.size] do
    add <| .inductInfo {
      name := ty.name, levelParams := d.lparams, type := ty.type, numParams := d.nparams
      numIndices := nindices[i]!, all, ctors := ty.ctors.map (·.name), numNested, isRec
      isUnsafe := d.isUnsafe, isReflexive }
  -- The constructors.
  for ty in d.types do
    for ctor in ty.ctors, cidx in [0:ty.ctors.length] do
      add <| .ctorInfo {
        name := ctor.name, levelParams := d.lparams, type := ctor.type, induct := ty.name, cidx
        numParams := d.nparams, numFields := arity ctor.type - d.nparams, isUnsafe := d.isUnsafe }
  -- The motives.
  let onlyProp ← c.elimOnlyProp result
  let u := freshLevel d.lparams
  let elim := if onlyProp then Level.zero else .param u
  let k := d.types.size == 1 && isZeroLevel result &&
    match d.types[0]!.ctors with
    | [ctor] => arity ctor.type == d.nparams
    | _ => false
  let mut infos : Array RecInfo := #[]
  for ty in d.types, i in [0:d.types.size] do
    let (indices, _, _) ← c.fields true ty.type
    let major ← mkLocal `t (mkAppN (mkAppN (.const ty.name levels) params) indices)
    let motiveName := if d.types.size > 1 then (`motive).appendIndexAfter (i + 1) else `motive
    let motive ← mkLocal motiveName (← mkPi (indices.push major) (.sort elim))
    infos := infos.push { motive, indices, major }
  -- The minor premises.
  let motives := infos.map (·.motive)
  let mut minors := #[]
  for ty in d.types do
    for ctor in ty.ctors do
      let (xs, recs, t) ← c.ctorArgs ctor.type
      let (i, indices) ← c.indApp t
      let target := .app (mkAppN motives[i]! indices)
        (mkAppN (mkAppN (.const ctor.name levels) params) xs)
      let mut hyps := #[]
      for r in recs do
        let l ← getLocal r
        let (ys, t) ← telescope l.type
        let (i, indices) ← c.indApp t
        let t ← mkPi ys (.app (mkAppN motives[i]! indices) (mkAppN r ys))
        hyps := hyps.push (← mkLocal (l.name.appendAfter "_ih") t)
      let name := ctor.name.replacePrefix ty.name .anonymous
      minors := minors.push (← mkLocal name (← mkPi (xs ++ hyps) target))
  -- The recursors.
  let recLevels := if onlyProp then levels else .param u :: levels
  let recParams := if onlyProp then d.lparams else u :: d.lparams
  let common := params ++ motives ++ minors
  let mut next := 0
  for ty in d.types, i in [0:d.types.size] do
    let info := infos[i]!
    let type ← mkPi (common ++ info.indices.push info.major)
      (.app (mkAppN info.motive info.indices) info.major)
    let mut rules := #[]
    for ctor in ty.ctors do
      let (xs, recs, _) ← c.ctorArgs ctor.type
      let mut vs := #[]
      for r in recs do
        let (ys, t) ← telescope (← getLocal r).type
        let (i, indices) ← c.indApp t
        let f := mkAppN (mkAppN (.const (mkRecName d.types[i]!.name) recLevels) common) indices
        vs := vs.push (← mkLam ys (.app f (mkAppN r ys)))
      let rhs ← mkLam (common ++ xs) (mkAppN (mkAppN minors[next]! xs) vs)
      rules := rules.push { ctor := ctor.name, nfields := xs.size, rhs }
      next := next + 1
    add <| .recInfo {
      name := mkRecName ty.name, levelParams := recParams
      type := type.inferImplicit (arity type) false, all
      numParams := d.nparams, numIndices := nindices[i]!, numMotives := motives.size
      numMinors := minors.size, rules := rules.toList, k, isUnsafe := d.isUnsafe }

/-! ## Nested inductive types

Each nested occurrence `I Ds` gets a copy of `I` in the declaration. The results are
then rewritten to use `I Ds` again. -/

structure Nested where
  params : Array Expr
  /-- Pairs of an occurrence `I Ds`, over `params`, and the name of its copy. -/
  aux : Array (Expr × Name) := #[]
  types : Array InductiveType
  next : Nat := 1

abbrev NestedM := StateT Nested M

def swapVars (e : Expr) (from_ to : Array Expr) : Expr := (e.abstract from_).instantiateRev to

/-- Replace the first binders of a type by the given terms. -/
def instPi (t : Expr) (args : Array Expr) : M Expr := do
  let mut t := t
  for _ in args do
    let .forallE _ _ b _ := t | fail "invalid nested inductive datatype, ill-formed declaration"
    t := b
  return t.instantiateRev args

def replaceNested (lparams : List Name) (as : Array Expr) (e : Expr) : NestedM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  if !e.isApp then return none
  let some (.inductInfo v) ← find? n | return none
  let args := e.getAppArgs
  if v.numParams > args.size then return none
  let ds := args.extract 0 v.numParams
  let rest := args.extract v.numParams args.size
  let names := (← get).types.map (·.name)
  if !ds.any (mentions names) then return none
  if ds.any (·.hasLooseBVars) then
    fail s!"invalid nested inductive datatype '{n}', nested inductive datatypes parameters cannot contain local variables."
  let levels := lparams.map Level.param
  let params := (← get).params
  let key := swapVars (mkAppN (.const n us) ds) as params
  if let some (_, aux) := (← get).aux.find? (·.1.equal key) then
    return some (mkAppN (mkAppN (.const aux levels) as) rest)
  let mut result := none
  for j in v.all do
    let jv ← getInduct j
    let mut aux := .anonymous
    repeat
      let s ← get
      aux := (`_nested ++ j).appendIndexAfter s.next
      set { s with next := s.next + 1 }
      if (← find? aux).isNone then break
    let inst (c : ConstantInfo) : M Expr := do
      mkPi as (← instPi (c.type.instantiateLevelParams c.levelParams us) ds)
    let type ← inst (.inductInfo jv)
    modify fun s => { s with aux := s.aux.push (swapVars (mkAppN (.const j us) ds) as params, aux) }
    if j == n then result := some (mkAppN (mkAppN (.const aux levels) as) rest)
    let mut ctors := #[]
    for c in jv.ctors do
      ctors := ctors.push { name := c.replacePrefix j aux, type := ← inst (← getConst c) }
    modify fun s => { s with types := s.types.push ⟨aux, type, ctors.toList⟩ }
  return result

partial def replaceAllNested (lparams : List Name) (as : Array Expr) (e : Expr) :
    StateT (Std.HashMap ExprStructEq Expr) NestedM Expr := do
  if let some r := (← get)[(⟨e⟩ : ExprStructEq)]? then return r
  let go := replaceAllNested lparams as
  let r ← match ← replaceNested lparams as e with
    | some r => pure r
    | none => match e with
      | .app f a => pure <| e.updateApp! (← go f) (← go a)
      | .lam _ d b _ => pure <| e.updateLambdaE! (← go d) (← go b)
      | .forallE _ d b _ => pure <| e.updateForallE! (← go d) (← go b)
      | .letE _ t v b _ => pure <| e.updateLetE! (← go t) (← go v) (← go b)
      | .mdata _ b => pure <| e.updateMData! (← go b)
      | .proj _ _ b => pure <| e.updateProj! (← go b)
      | _ => pure e
  modify (·.insert ⟨e⟩ r)
  return r

/-- Variables for the parameters of a type, and the rest of it. -/
def openParams (n : Nat) (t : Expr) : M (Array Expr × Expr) := do
  let mut t := t
  let mut xs := #[]
  for _ in [0:n] do
    let (name, d, b, i) ← match t with
      | .forallE n d b i | .lam n d b i => pure (n, d, b, i)
      | _ => fail "invalid inductive datatype declaration, incorrect number of parameters"
    let x ← mkLocal name d i
    xs := xs.push x
    t := b.instantiate1 x
  return (xs, t)

def elimNested (d : Decl) : M Nested := do
  let some first := d.types[0]?
    | fail "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type."
  let (params, _) ← openParams d.nparams first.type
  let go : NestedM Unit := do
    let mut i := 0
    repeat
      let some ty := (← get).types[i]? | break
      let mut ctors := #[]
      for ctor in ty.ctors do
        let (as, t) ← openParams d.nparams ctor.type
        let (t, _) ← (replaceAllNested d.lparams as t).run {}
        ctors := ctors.push { ctor with type := ← mkPi as t }
      modify fun s => { s with types := s.types.set! i { ty with ctors := ctors.toList } }
      i := i + 1
  return (← go.run { params, types := d.types }).2

/-- Undo the replacement in a type or recursor rule. -/
def restoreNested (n : Nested) (added : Std.HashMap Name ConstantInfo)
    (recNames : Std.HashMap Name Name) (e : Expr) : M Expr := do
  let isPi := e.isForall
  let np := n.params.size
  let (as, e) ← openParams np e
  let aux : Std.HashMap Name Expr := n.aux.foldl (fun m (e, a) => m.insert a e) {}
  let r := e.replace fun t => do
    if let .const c us := t then
      if let some c := recNames[c]? then return .const c us
    let .const c _ := t.getAppFn | none
    let rest := t.getAppArgs.extract np t.getAppNumArgs
    if let some e := aux[c]? then return mkAppN (swapVars e n.params as) rest
    let some (.ctorInfo v) := added[c]? | none
    let e ← aux[v.induct]?
    let e := swapVars e n.params as
    let .const i us := e.getAppFn | none
    return mkAppN (mkAppN (.const (c.replacePrefix v.induct i) us) e.getAppArgs) rest
  if isPi then mkPi as r else mkLam as r

def checkNew (n : Name) (es : List Expr) (env : Kernel.Environment) : M Unit := do
  if (← find? n).isSome then throw (.alreadyDeclared env n)
  for e in es do
    if e.hasMVar then throw (.declHasMVars env n e)
    if e.hasFVar then throw (.declHasFVars env n e)

def addInductive (d : Decl) : M Unit := do
  let n ← elimNested d
  if n.aux.isEmpty then addInductiveCore d 0
  else
    let saved ← get
    addInductiveCore { d with types := n.types } n.aux.size
    let aux := (← get).added
    modify fun s => { s with added := saved.added, order := saved.order }
    let all := d.types.map (·.name) |>.toList
    let main := mkRecName d.types[0]!.name
    let mut recNames : Std.HashMap Name Name := {}
    for ty in n.types.extract d.types.size n.types.size, i in [1:n.types.size] do
      recNames := recNames.insert (mkRecName ty.name) (main.appendIndexAfter i)
    let restoreCtor (c : Name) : Name := Id.run do
      let some (.ctorInfo v) := aux[c]? | return c
      let some (e, _) := n.aux.find? (·.2 == v.induct) | return c
      return c.replacePrefix v.induct e.getAppFn.constName!
    let addRec (r : Name) : M Unit := do
      let some (.recInfo v) := aux[r]? | fail "missing recursor"
      let mut rules := #[]
      for rule in v.rules do
        rules := rules.push { rule with
          ctor := restoreCtor rule.ctor, rhs := ← restoreNested n aux recNames rule.rhs }
      add <| .recInfo { v with
        name := recNames.getD r r, type := ← restoreNested n aux recNames v.type
        all, rules := rules.toList }
    for ty in d.types do
      let some (.inductInfo v) := aux[ty.name]? | fail "missing inductive type"
      add (.inductInfo { v with all })
      for c in v.ctors do
        let some (.ctorInfo v) := aux[c]? | fail "missing constructor"
        add (.ctorInfo { v with type := ← restoreNested n aux {} v.type })
      addRec (mkRecName ty.name)
    for ty in n.types.extract d.types.size n.types.size do
      addRec (mkRecName ty.name)

/-! ## `Quot` -/

def addQuot : M Unit := do
  let u := Level.param `u
  let v := Level.param `v
  let prop := Expr.sort 0
  let arrow (a b : Expr) : Expr := .forallE `a a b .default
  let α ← mkLocal `α (.sort u) .implicit
  let relType := arrow α (arrow α prop)
  let r ← mkLocal `r relType
  let quot (r : Expr) := mkApp2 (.const ``Quot [u]) α r
  let a ← mkLocal `a α
  add (.quotInfo ⟨⟨``Quot, [`u], ← mkPi #[α, r] (.sort u)⟩, .type⟩)
  add (.quotInfo ⟨⟨``Quot.mk, [`u], ← mkPi #[α, r, a] (quot r)⟩, .ctor⟩)
  let r ← mkLocal `r relType .implicit
  let β ← mkLocal `β (.sort v) .implicit
  let f ← mkLocal `f (arrow α β)
  let b ← mkLocal `b α
  let eq := mkApp3 (.const ``Eq [v]) β (.app f a) (.app f b)
  let sound ← mkPi #[a, b] (arrow (mkApp2 r a b) eq)
  add (.quotInfo ⟨⟨``Quot.lift, [`u, `v],
    ← mkPi #[α, r, β, f] (arrow sound (arrow (quot r) β))⟩, .lift⟩)
  let β ← mkLocal `β (arrow (quot r) prop) .implicit
  let h ← mkPi #[a] (.app β (mkApp3 (.const ``Quot.mk [u]) α r a))
  let q ← mkLocal `q (quot r)
  add (.quotInfo ⟨⟨``Quot.ind, [`u],
    ← mkPi #[α, r, β] (.forallE `mk h (← mkPi #[q] (.app β q)) .default)⟩, .ind⟩)

/-- What a declaration adds to an environment, in order. -/
def declare (d : Declaration) : M Unit := do
  match d with
  | .axiomDecl v => add (.axiomInfo v)
  | .defnDecl v => add (.defnInfo v)
  | .thmDecl v => add (.thmInfo v)
  | .opaqueDecl v => add (.opaqueInfo v)
  | .mutualDefnDecl vs => for v in vs do add (.defnInfo v)
  | .quotDecl => addQuot
  | .inductDecl lparams nparams types isUnsafe =>
    addInductive { lparams, nparams, types := types.toArray, isUnsafe }

def run (find : Find) (x : M α) : Except Kernel.Exception (α × Array ConstantInfo) := do
  let (a, s) ← (x.run find).run {}
  return (a, s.order)

/-- Work on a term in a local context. Variables with a value are replaced by it. -/
def runIn (find : Find) (lctx : LocalContext) (f : Expr → M Expr) (e : Expr) :
    Except Kernel.Exception Expr := Prod.fst <$> run find do
  let mut xs := #[]
  let mut vs := #[]
  let mut locals := {}
  for d in lctx do
    match d with
    | .cdecl _ id n t bi _ => locals := locals.insert id.name ⟨n, t.replaceFVars xs vs, bi⟩
    | .ldecl _ id _ _ v _ _ =>
      vs := vs.push (v.replaceFVars xs vs)
      xs := xs.push (.fvar id)
  modify fun s => { s with locals }
  f (e.replaceFVars xs vs)

/-- The names and terms that a declaration supplies. -/
def supplied : Declaration → List (Name × List Expr)
  | .axiomDecl v => [(v.name, [v.type])]
  | .defnDecl v => [(v.name, [v.type, v.value])]
  | .thmDecl v => [(v.name, [v.type, v.value])]
  | .opaqueDecl v => [(v.name, [v.type, v.value])]
  | .mutualDefnDecl vs => vs.map fun v => (v.name, [v.type, v.value])
  | .quotDecl => []
  | .inductDecl _ _ types _ =>
    types.flatMap fun t => (t.name, [t.type]) :: t.ctors.map fun c => (c.name, [c.type])

/-- Rejects only names that are taken and terms that are not closed. -/
def declareIn (env : Kernel.Environment) (d : Declaration) :
    Except Kernel.Exception (Array ConstantInfo) :=
  Prod.snd <$> run env.find? do
    for (n, es) in supplied d do checkNew n es env
    declare d

/-! ## `casesOn` -/

def mkCasesOn (find : Find) (n : Name) : Except Kernel.Exception Declaration := Prod.fst <$> run find do
  let ind ← getInduct n
  let .recInfo rec ← getConst (mkRecName n) | fail "recursor expected"
  let (xs, target) ← openParams (arity rec.type) rec.type
  let levels := rec.levelParams.map Level.param
  let elim := if rec.levelParams.length == ind.levelParams.length then Level.zero else levels.head!
  let unit := Expr.const ``PUnit [elim]
  let star := Expr.const ``PUnit.unit [elim]
  let rec piUnit : Expr → Expr
    | .forallE n d b _ => .forallE n d (piUnit b) .default
    | _ => unit
  let rec lamUnit : Expr → Expr
    | .forallE n d b _ => .lam n d (lamUnit b) .default
    | _ => unit
  let params := xs.extract 0 rec.numParams
  let firstMinor := rec.numParams + rec.numMotives
  let motives := xs.extract rec.numParams firstMinor
  let last := xs.extract (firstMinor + rec.numMinors) xs.size
  let some at_ := rec.all.findIdx? (· == n) | fail "invalid recursor"
  let motive := motives[at_]!
  let mut binders := params.push motive ++ last
  let mut args := params
  for m in motives, j in [0:motives.size] do
    args := args.push (← if j == at_ then pure m else lamUnit <$> Local.type <$> getLocal m)
  -- Which minor premises belong to this type.
  let mut before := 0
  for m in rec.all.take at_ do before := before + (← getInduct m).ctors.length
  for minor in xs.extract firstMinor (firstMinor + rec.numMinors), j in [0:rec.numMinors] do
    let l ← getLocal minor
    let isMain := before ≤ j && j < before + ind.ctors.length
    let mut t := l.type
    let mut ys := #[]
    let mut fields := #[]
    repeat
      let .forallE name d b i := t | break
      let y ← mkLocal name d i
      let head := d.getForallBody.getAppFn
      if head.isFVar && motives.contains head then
        ys := ys.push (← if head == motive then pure y else mkLocal name (piUnit d) i)
      else
        ys := ys.push y
        if isMain then fields := fields.push y
      t := b.instantiate1 y
    if isMain then
      let m ← mkLocal l.name (← mkPi fields t) l.info
      binders := binders.push m
      args := args.push (← mkLam ys (mkAppN m fields))
    else args := args.push (← mkLam ys star)
  let type ← mkPi binders target
  let value ← mkLam binders (mkAppN (.const rec.name levels) (args ++ last))
  let mut isUnsafe := false
  for c in type.getUsedConstants ++ value.getUsedConstants do
    if let some c ← find? c then isUnsafe := isUnsafe || c.isUnsafe
  return .defnDecl {
    name := mkCasesOnName n, levelParams := rec.levelParams, type, value, hints := .abbrev
    safety := if isUnsafe then .unsafe else .safe }

end LeanMachine.Kernel
