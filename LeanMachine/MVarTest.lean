import LeanMachine.InstantiateMVars

/-!
# Instantiating metavariables, compared with Lean's C++ version

Cuts terms from the library into metavariables at pseudo-random places: plain ones,
delayed ones under binders, and some that stay unassigned. Both versions must put the
terms back together in the same way and leave the same assignments behind.
-/

namespace LeanMachine.MVarTest

open Lean

structure Cut where
  seed : Nat
  next : Nat := 0
  mctx : MetavarContext := {}
  /-- Never leave a metavariable unassigned. -/
  complete : Bool
  delayedCount : Nat := 0

def random (n : Nat) : StateM Cut Nat := modifyGet fun s =>
  let x := (s.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((x >>> 33) % n, { s with seed := x })

def fresh (p : Name) : StateM Cut Name := modifyGet fun s =>
  (.num p s.next, { s with next := s.next + 1 })

/-- Perhaps replace a level by a metavariable. -/
def cutLevel (u : Level) : StateM Cut Level := do
  if (← random 4) != 0 then return u
  let m : LMVarId := ⟨← fresh `u⟩
  modify fun s => { s with mctx := assignLevelMVarExp s.mctx m u }
  return .succ (.mvar m) |> fun v => if u matches .succ _ then .mvar m else .max (.mvar m) v

mutual

partial def cut (fuel : Nat) (e : Expr) : StateM Cut Expr := do
  if fuel = 0 then return e
  let e ← cutInside (fuel - 1) e
  if e.hasLooseBVars then return e
  match ← random 9 with
  | 0 | 1 =>
    let m : MVarId := ⟨← fresh `m⟩
    modify fun s => { s with mctx := assignExp s.mctx m e }
    return .mvar m
  | 2 =>
    if (← get).complete || (← random 6) != 0 then return e
    return .mvar ⟨← fresh `open⟩
  | _ => return e

/-- A body under a binder: perhaps a delayed assignment applied to the variable. -/
partial def cutBody (fuel : Nat) (b : Expr) : StateM Cut Expr := do
  let x := Expr.fvar ⟨← fresh `x⟩
  let b ← cut fuel (b.instantiate1 x)
  if (← random 3) = 0 then return b.abstract #[x]
  let m : MVarId := ⟨← fresh `delayed⟩
  let p : MVarId := ⟨← fresh `pending⟩
  let extra := (← random 3) = 0
  modify fun s => { s with
    delayedCount := s.delayedCount + 1
    mctx := { assignExp s.mctx p b with
      dAssignment := s.mctx.dAssignment.insert m { fvars := #[x], mvarIdPending := p } } }
  if extra && b.isApp then
    -- Use it twice, at different depths.
    return (mkApp2 (.const `pair []) (.app (.mvar m) x)
      (.lam `z (.const `T []) (.app (.mvar m) x) .default)).abstract #[x]
  return (Expr.app (.mvar m) x).abstract #[x]

partial def cutInside (fuel : Nat) (e : Expr) : StateM Cut Expr := do
  match e with
  | .app f a => return .app (← cut fuel f) (← cut fuel a)
  | .lam n d b i => return .lam n (← cut fuel d) (← cutBody fuel b) i
  | .forallE n d b i => return .forallE n (← cut fuel d) (← cutBody fuel b) i
  | .letE n t v b i => return .letE n (← cut fuel t) (← cut fuel v) (← cutBody fuel b) i
  | .mdata m b => return .mdata m (← cut fuel b)
  | .proj s i b => return .proj s i (← cut fuel b)
  | .const n us => return .const n (← us.mapM cutLevel)
  | .sort u => return .sort (← cutLevel u)
  | _ => return e

end

unsafe def compare (n : Name) (e : Expr) (complete : Bool) : IO (Nat × Nat × Bool) := do
  let (e, s) := (cut 14 e).run { seed := n.hash.toNat, complete }
  let (m₁, e₁) := instantiateExprMVarsImp s.mctx e
  let (m₂, e₂) := InstantiateMVars.instantiateExpr s.mctx e
  unless e₁.equal e₂ do throw (.userError s!"{n}:\n{e₁}\n{e₂}")
  -- Lean's code compares terms by address, so the result should also share its parts as Lean's
  -- does. Lean's decides by reference counts, which the machine does not have, so this is counted.
  let sameSharing := (← e₁.numObjs) == (← e₂.numObjs)
  for (m, _) in s.mctx.eAssignment.toList do
    let some a := m₁.eAssignment.find? m | throw (.userError "lost assignment")
    let some b := m₂.eAssignment.find? m | throw (.userError "lost assignment")
    unless a.equal b do throw (.userError s!"{n}: assignment of {m.name}\n{a}\n{b}")
  for (m, _) in s.mctx.lAssignment.toList do
    unless m₁.lAssignment.find? m == m₂.lAssignment.find? m do
      throw (.userError s!"{n}: assignment of {m.name}")
  return (s.next, s.delayedCount, sameSharing)

unsafe def compareAll (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut terms := 0
  let mut mvars := 0
  let mut delayed := 0
  let mut otherwise := 0
  for (n, c) in env.constants.toList do
    unless p n do continue
    for e in c.type :: (c.value? (allowOpaque := true)).toList do
      if e.approxDepth > 60 || e.approxDepth < 5 then continue
      for complete in [true, false] do
        let (a, b, same) ← compare n e complete
        terms := terms + 1; mvars := mvars + a; delayed := delayed + b
        unless same do otherwise := otherwise + 1
  IO.println s!"{terms} terms, {mvars} metavariables and variables, {delayed} delayed; \
    {otherwise} of them shared otherwise than by Lean"
  if terms = 0 then throw (.userError "nothing compared")

#eval show CoreM Unit from do
  compareAll (← getEnv) fun n => n.hash % 400 == 0

end LeanMachine.MVarTest
