import Lean

/-! An option declared here has no value yet in this module: its initializer runs only where the
module is imported. Lean's `evalConst` says so with an error, and Mathlib's `tacticAnalysis`
attribute relies on that error. -/

open Lean

register_option proj.flag : Bool := { defValue := false }

/-- info: cannot evaluate -/
#guard_msgs in
run_cmd do
  match unsafe (← getEnv).evalConst (Lean.Option Bool) (← getOptions) `proj.flag with
  | .ok _ => logInfo "evaluated"
  | .error _ => logInfo "cannot evaluate"

-- A message, which Lake shows the same as for Lean.
#check Nat
