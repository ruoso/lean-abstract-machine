import LeanMachine.Core
import LeanMachine.Support

/-!
# The operation `instantiate`, compared with Lean's

`Core.Inst.run` is the machine's `instantiate`. Terms from the library are made into the machine's
values, each object with its own allocation number, shared as in Lean, and with the data that Lean
computed for each term in its scalars. The result must be the same values as Lean's result made
the same way, scalars included, so the operation computes each new term's data as Lean does; and
it must have as many objects as `Support.instantiateCore`'s, so it shares its parts the same way.
-/

namespace LeanMachine.InstTest

open Lean

/-- Allocation numbers, the values made for objects by address, and the terms by allocation number. -/
abbrev Conv := StateM (Nat × Std.HashMap USize Core.Val × Std.HashMap Nat Expr)

def le (d : UInt64) : ByteArray := Core.Inst.le d

/-- `x` as a value: the same object, with the same allocation number, wherever Lean shares it. -/
unsafe def shared {α : Type} (x : α) (make : Nat → Conv Core.Val) : Conv Core.Val := do
  let a := ptrAddrUnsafe x
  if let some v := (← get).2.1[a]? then return v
  let id ← modifyGet fun (i, m, t) => (i + 1, (i + 1, m, t))
  let v ← make id
  modify fun (i, m, t) => (i, m.insert a v, t)
  return v

unsafe def name (n : Name) : Conv Core.Val :=
  match n with
  | .anonymous => return .ctor 0 #[]
  | .str p s => shared n fun id => return .ctor 1 #[← name p, .str s] (le n.hash) id
  | .num p k => shared n fun id => return .ctor 2 #[← name p, .nat k] (le n.hash) id

unsafe def expr (e : Expr) : Conv Core.Val :=
  shared e fun id => do
    modify fun (i, m, t) => (i, m, t.insert id e)
    let d := le e.data
    match e with
    | .bvar i => return .ctor 0 #[.nat i] d id
    | .fvar x => return .ctor 1 #[← name x.name] d id
    | .mvar x => return .ctor 2 #[← name x.name] d id
    | .sort _ => return .ctor 3 #[.erased] d id
    | .const n _ => return .ctor 4 #[← name n, .erased] d id
    | .app f a => return .ctor 5 #[← expr f, ← expr a] d id
    | .lam n t b bi => return .ctor 6 #[← name n, ← expr t, ← expr b] (d.push bi.toUInt64.toUInt8) id
    | .forallE n t b bi => return .ctor 7 #[← name n, ← expr t, ← expr b] (d.push bi.toUInt64.toUInt8) id
    | .letE n t v b nd =>
      return .ctor 8 #[← name n, ← expr t, ← expr v, ← expr b] (d.push (if nd then 1 else 0)) id
    | .lit _ => return .ctor 9 #[.erased] d id
    | .mdata _ b => return .ctor 10 #[.erased, ← expr b] d id
    | .proj s i b => return .ctor 11 #[← name s, .nat i, ← expr b] d id

/-- The same values, allocation numbers aside. -/
partial def same (a b : Core.Val) : StateM (Std.HashSet (Nat × Nat)) Bool := do
  match a, b with
  | .ctor t fs s i, .ctor t' fs' s' j =>
    if t != t' || fs.size != fs'.size || s.data != s'.data then return false
    if i != 0 && j != 0 && (← get).contains (i, j) then return true
    for k in [0:fs.size] do
      unless ← same fs[k]! fs'[k]! do return false
    if i != 0 && j != 0 then modify (·.insert (i, j))
    return true
  | .nat x, .nat y => return x == y
  | .str x, .str y => return x == y
  | .erased, .erased => return true
  | _, _ => return false

/-- The objects of a value, by allocation number. -/
partial def objects (v : Core.Val) : StateM (Std.HashSet Nat) Unit := do
  if let .ctor _ fs _ i := v then
    if i != 0 then
      if (← get).contains i then return
      modify (·.insert i)
    fs.forM objects

/-- The machine's `instantiate` of `b` with `vs` against `expected`, which is Lean's result, and
`machine`, which is `instantiateCore`'s. -/
unsafe def check (what : String) (n : Name) (b : Expr) (vs : Array Expr) (rev : Bool)
    (expected machine : Expr) : IO Unit := do
  let ((bv, vsv), (ids, _)) := (do return (← expr b, ← vs.mapM expr) : Conv _).run (0, {}, {})
  let (r, ids') := Core.Inst.run bv vsv rev ids
  let .ctor 1 #[r] _ _ := r | throw (.userError s!"{n}: {what}: the operation gave up")
  let (ev, _) := (expr expected).run (0, {}, {})
  unless Id.run ((same r ev).run' {}) do throw (.userError s!"{n}: {what}: another term than Lean's")
  let mine := ((objects r).run {}).2.size
  let theirs := ((objects ((expr machine).run (0, {}, {})).1).run {}).2.size
  unless mine == theirs do
    throw (.userError s!"{n}: {what}: {mine} objects, but {theirs} with instantiateCore")
  -- Each new term, and the `some`, got the next allocation number.
  let made := ((objects r).run {}).2.fold (fun k i => if i > ids then k + 1 else k) 0
  unless ids' == ids + made + 1 do
    throw (.userError s!"{n}: {what}: {ids' - ids} allocation numbers for {made} new terms")

unsafe def compare (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut terms := 0
  for (n, c) in env.constants.toList do
    unless p n do continue
    let some v := c.value? (allowOpaque := true) | continue
    if v.approxDepth > 80 then continue
    let x := Expr.fvar ⟨`x⟩
    let arg := Expr.app (.const `f []) (.bvar 0)
    let mut e := v
    while e.isLambda || e.isForall do
      let b := e.bindingBody!
      check "instantiate1" n b #[x] false (b.instantiate1 x) (Support.instantiate1 b x)
      check "instantiate1 with loose variables" n b #[arg] false (b.instantiate1 arg)
        (Support.instantiate1 b arg)
      let vs := #[arg, x, .bvar 3]
      check "instantiate" n b vs false (b.instantiate vs) (Support.instantiate b vs)
      check "instantiateRev" n b vs true (b.instantiateRev vs) (Support.instantiateRev b vs)
      e := b
      terms := terms + 1
  IO.println s!"instantiate: {terms} terms, the same as Lean"
  if terms = 0 then throw (.userError "nothing compared")

/-! ## `leaves` and `replaceLeaves`

`instantiateLevelParams` on the machine: the operation `leaves` finds the constants and sorts, Lean
replaces them, and `replaceLeaves` puts them in. The result must be Lean's, shared as
`Support.instantiateLevelParams` shares it. -/

unsafe def checkLevels (n : Name) (e : Expr) (ps : List Name) (us : List Level) : IO Unit := do
  let fail (what : String) : IO Unit := throw (.userError s!"{n}: instantiateLevelParams: {what}")
  let (ev, (ids, objs, terms)) := (expr e).run (0, {}, {})
  let (r, ids) := Core.Inst.leaves ev ids
  let .ctor 1 #[.array ls] _ _ := r | fail "leaves gave up"; return
  let mut rs := #[]
  for l in ls do
    let .ctor _ _ _ id := l | fail "a leaf that is not a term"; return
    let some t := terms[id]? | fail "a leaf that is not from the term"; return
    rs := rs.push ((Support.levelLeaf ps us t).getD t)
  let (rsv, (ids, _, _)) := (rs.mapM expr).run (ids, objs, terms)
  let (r, ids') := Core.Inst.replaceLeaves ev rsv ids
  let .ctor 1 #[r] _ _ := r | fail "replaceLeaves gave up"; return
  let (expected, _) := (expr (e.instantiateLevelParams ps us)).run (0, {}, {})
  unless Id.run ((same r expected).run' {}) do fail "another term than Lean's"
  let mine := ((objects r).run {}).2.size
  let theirs := ((objects ((expr (Support.instantiateLevelParams e ps us)).run (0, {}, {})).1).run {}).2.size
  unless mine == theirs do fail s!"{mine} objects, but {theirs} with Support.instantiateLevelParams"
  let made := ((objects r).run {}).2.fold (fun k i => if i > ids then k + 1 else k) 0
  unless ids' == ids + made + 1 do fail s!"{ids' - ids} allocation numbers for {made} new terms"

unsafe def compareLevels (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut terms := 0
  for (n, c) in env.constants.toList do
    unless p n && !c.levelParams.isEmpty do continue
    if c.type.approxDepth > 80 then continue
    let us := c.levelParams.map fun _ => Level.succ (.param `v)
    checkLevels n c.type c.levelParams us
    if let some v := c.value? (allowOpaque := true) then
      if v.approxDepth ≤ 80 then checkLevels n v c.levelParams us
    terms := terms + 1
  IO.println s!"instantiateLevelParams: {terms} constants, the same as Lean"
  if terms = 0 then throw (.userError "nothing compared")

#eval show CoreM Unit from do
  unsafe compareLevels (← getEnv) fun n => n.hash % 50 == 0

#eval show CoreM Unit from do
  unsafe compare (← getEnv) fun n => n.hash % 200 == 0

end LeanMachine.InstTest
