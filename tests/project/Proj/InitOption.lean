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

-- Mathlib's header linter caches what it finds under a lock.
/-- info: 2 -/
#guard_msgs in
run_cmd do
  let n ← show IO Nat from do
    let m ← Std.Mutex.new 0
    for _ in [0, 1] do m.atomically (modify (· + 1))
    m.atomically get
  logInfo m!"{n}"
