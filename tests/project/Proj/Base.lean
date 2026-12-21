/-! The first module of a small project, which the others build on. -/

def Proj.double (n : Nat) : Nat := 2 * n

initialize Proj.offset : Nat ← pure 5

/-- A term that the next modules compute while they are compiled. -/
syntax "twice! " num : term
macro_rules | `(twice! $n) => return Lean.Syntax.mkNatLit (Proj.double n.getNat + Proj.offset)

private theorem helper (n : Nat) : Proj.double n = n + n := by unfold Proj.double; omega

theorem Proj.double_eq (n : Nat) : Proj.double n = n + n := helper n
