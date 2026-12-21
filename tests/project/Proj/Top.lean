import Proj.Left
import Proj.Right

/-! Uses what both `Left` and `Right` give it, and so `Base` too. -/

theorem Proj.top : ∀ n : Nat, Proj.double n ≥ n := by by_double

theorem Proj.both : twice! 1 +++ 0 = 14 := rfl

theorem Proj.quad (n : Nat) : Proj.quadruple n = 4 * n := by
  simp only [Proj.quadruple, Proj.double_eq]; omega
