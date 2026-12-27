import Lean

/-!
# Proofs checked while the next declarations are

Lean checks each declaration in the kernel after the one before, in one chain. On the machine a
theorem's statement is still checked there, so that the declarations after it only ever see
well-formed types, but its proof is checked in a task of its own (`Support.addLater`). Nothing is
written to a file before all of them are accepted. If one is not, the file is compiled again with
each proof checked in the chain, which reports it as Lean does (`Compile.compileFile`).
-/

namespace LeanMachine.Proofs

open Lean

/-- Whether proofs are checked in tasks of their own. -/
initialize deferRef : IO.Ref Bool ← IO.mkRef false

initialize pending : IO.Ref (Array (Task (Except Kernel.Exception Unit))) ← IO.mkRef #[]

/-- Whether the kernel rejects one of the proofs: waits for them all. -/
def rejected : IO Bool := do
  for t in ← pending.get do
    if let .error _ := t.get then return true
  return false

/-- Before a file is written. -/
def ensure : IO Unit := do
  if ← rejected then throw (.userError "a proof is rejected by the kernel")

end LeanMachine.Proofs
