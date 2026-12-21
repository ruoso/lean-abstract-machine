import Lean

/-!
# The definition of `casesOn`

Lean's C++ code makes this one from the recursor (`library/constructions/cases_on.cpp`). This is
the same in Lean. What declarations add to the environment, and whether they are right, is up to
the type checker in `Lean4Lean`.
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

abbrev M := ReaderT Find <| StateT State <| Except Kernel.Exception

def fail (s : String) : M α := throw (.other s)

def find? (n : Name) : M (Option ConstantInfo) := return (← read) n

def getConst (n : Name) : M ConstantInfo := do
  let some c ← find? n | fail s!"unknown constant '{n}'"
  return c

def getInduct (n : Name) : M InductiveVal := do
  let .inductInfo v ← getConst n | fail s!"'{n}' is not an inductive type"
  return v

/-! ## Local variables -/

def mkLocal (name : Name) (type : Expr) (info : BinderInfo := .default) : M Expr := do
  let s ← get
  let id := .num `_machine s.next
  set { s with next := s.next + 1, locals := s.locals.insert id ⟨name, type, info⟩ }
  return .fvar ⟨id⟩

def getLocal (x : Expr) : M Local := do
  let some l := (← get).locals[x.fvarId!.name]? | fail "unknown free variable"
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

def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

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

def run (find : Find) (x : M α) : Except Kernel.Exception α := return (← (x.run find).run {}).1

/-! ## `casesOn` -/

def mkCasesOn (find : Find) (n : Name) : Except Kernel.Exception Declaration := run find do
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
