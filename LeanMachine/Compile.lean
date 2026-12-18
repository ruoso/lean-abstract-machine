import Lean
import LeanMachine.Support

/-! # Programs that run on the machine: the Lean compiler itself -/

namespace LeanMachine.Compile

/-- Only says that initialization worked. -/
def hello (input : String) : IO Unit := do
  IO.println s!"hello from inside: {input.length} characters"
  let cats := Lean.Parser.parserExtension.getState (← Lean.mkEmptyEnvironment) |>.categories
  IO.println s!"{cats.toList.map (·.1)}"

/-- Compile a Lean file that imports nothing, and say what it declares. -/
unsafe def compile (input : String) : IO Unit := do
  Lean.enableInitializersExecution
  let some env ← Lean.Elab.runFrontend input {} "input.lean" `Input
    | throw (.userError "the file has errors")
  for (n, c) in env.constants.map₂.toList do
    unless n.isInternalDetail do IO.println s!"{n} : {c.type}"

end LeanMachine.Compile
