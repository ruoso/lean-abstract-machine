import Lib

theorem uses : limited 8 = 50 := rfl
theorem usesTactic : ∀ n : Nat, 0 + n = n := by by_lib
theorem usesCode : addLimit 1 2 = 3 := by simp [addLimit]
