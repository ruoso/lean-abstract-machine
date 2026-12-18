import LeanMachine.Kernel

/-!
# The declarations that Lean's kernel made, made again

Takes inductive types from the environment, declares them again with `Kernel.lean`, and
compares every constant with what Lean's own kernel produced.
-/

namespace LeanMachine.KernelTest

open Lean

/-- Equality that does not ignore binder names and annotations. -/
def same (a b : Expr) : Bool := a.equal b

/-- What is different, if anything. -/
def differ (a b : ConstantInfo) : Option String :=
  if a.name != b.name then some s!"name {a.name}"
  else if !same a.type b.type then some s!"type\n  {a.type}\n  {b.type}"
  else if a.levelParams != b.levelParams then some "universes"
  else match a, b with
    | .recInfo v, .recInfo w =>
      if { v with rules := [], type := w.type } != { w with rules := [] } then some "recursor"
      else if v.rules.length != w.rules.length then some "rules"
      else (v.rules.zip w.rules).findSome? fun (r, s) =>
        if r.ctor != s.ctor || r.nfields != s.nfields || !same r.rhs s.rhs then
          some s!"rule {r.ctor}\n  {r.rhs}\n  {s.rhs}" else none
    | _, _ => if a != b then some s!"{reprStr a.toConstantVal.name}: other fields" else none

/-- The declaration that an inductive type came from. -/
def declOf (env : Environment) (v : InductiveVal) : Option Declaration := do
  let types ← v.all.mapM fun n => do
    let some (.inductInfo v) := env.find? n | none
    let ctors ← v.ctors.mapM fun c => do return ⟨c, (← env.find? c).type⟩
    return { name := n, type := v.type, ctors : InductiveType }
  return .inductDecl v.levelParams v.numParams types v.isUnsafe

/-- The problems with the declaration `v` belongs to. Does nothing unless `v` is the first type in it. -/
def recheck (env : Environment) (v : InductiveVal) : Except String Nat := do
  if v.all.head? != some v.name then return 0
  let some d := declOf env v | throw "incomplete"
  let cs ← match Kernel.run env.find? (Kernel.declare d) with
    | .ok (_, cs) => pure cs
    | .error (.other e) => throw e
    | .error _ => throw "failed"
  for c in cs do
    let some c' := env.find? c.name | throw s!"extra constant {c.name}"
    if let some e := differ c c' then throw s!"{c.name}: {e}"
  -- The auxiliary `casesOn`, when Lean used the recursor for it.
  for n in v.all do
    let some (.defnInfo w) := env.find? (mkCasesOnName n) | continue
    if w.value.getLambdaBody.getAppFn.isConstOf (mkRecName n) then
      let .ok (.defnDecl d) := Kernel.mkCasesOn env.find? n | throw s!"casesOn {n}"
      if !same d.type w.type then throw s!"casesOn {n}: {d.type}\n  {w.type}"
      if !same d.value w.value then throw s!"casesOn {n}: {d.value}\n  {w.value}"
      if d.safety != w.safety || d.hints != w.hints then throw s!"casesOn {n}: other fields"
  return cs.size

/-- Check all inductive types whose names `p` accepts. -/
def recheckAll (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut total := 0
  let mut types := 0
  let mut bad := 0
  for (n, c) in env.constants.toList do
    let .inductInfo v := c | continue
    unless p n do continue
    match recheck env v with
    | .ok k => total := total + k; types := types + 1
    | .error e =>
      bad := bad + 1
      if bad < 8 then IO.eprintln s!"{n}: {e}"
  IO.println s!"{types} inductive types, {total} constants made, {bad} bad"
  if bad > 0 || types = 0 then throw (.userError "kernel test failed")

/-- `Quot` and its operations. -/
def recheckQuot (env : Environment) : IO Unit := do
  let .ok (_, cs) := Kernel.run env.find? Kernel.addQuot | throw (.userError "Quot failed")
  for c in cs do
    let some e := (env.find? c.name).map (differ c) | throw (.userError s!"extra {c.name}")
    if let some e := e then throw (.userError s!"{c.name}: {e}")

#eval show CoreM Unit from do
  let env ← getEnv
  recheckQuot env
  recheckAll env fun _ => true

end LeanMachine.KernelTest
