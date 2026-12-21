/-! A module that is not part of the machine's program, so its code is interpreted. -/

def addLimit (n limit : Nat) : Nat := n + limit

/-- Returns something else than its last call, which is the loop. -/
@[noinline] def addAll (r : @& IO.Ref Nat) (ns : List Nat) : BaseIO Unit := do
  for n in ns do r.modify (· + n)

/-- Aesop computes with powers of floating-point numbers. -/
@[noinline] def power (x y : Float) : Nat := (x.pow y).toUInt64.toNat

initialize limit : Nat ← do
  let r ← IO.mkRef 32
  addAll r [power 2 3, 2]
  r.get

syntax "limited " num : term
macro_rules | `(limited $n) => return Lean.Syntax.mkNatLit (addLimit n.getNat limit)

macro "by_lib" : tactic => `(tactic| (intro n; induction n <;> simp_all))
