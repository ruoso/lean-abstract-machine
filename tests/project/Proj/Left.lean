import Proj.Base

/-! Builds on `Base`, and gives `Top` a tactic. -/

theorem Proj.left : twice! 3 = 11 := rfl

macro "by_double" : tactic => `(tactic| (intro n; rw [Proj.double_eq]; omega))

def Proj.quadruple (n : Nat) : Nat := Proj.double (Proj.double n)
