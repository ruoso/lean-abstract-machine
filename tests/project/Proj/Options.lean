import Proj.Base

/-! Lake gives the options in the lakefile, where `autoImplicit` is off. Not imported by `Top`, so
`lean-machine-dev build`, which gives no options, does not compile it. -/

/--
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
def Proj.same (x : α) : α := x

theorem Proj.double_twice (n : Nat) : Proj.double (Proj.double n) = 4 * n := by
  rw [Proj.double_eq, Proj.double_eq]; omega
