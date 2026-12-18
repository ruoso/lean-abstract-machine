import Lean
import LeanMachine.Support

/-! # Programs that run on the machine: the Lean compiler itself -/

namespace LeanMachine.Compile

/-- Only says that initialization worked. -/
def hello (input : String) : IO Unit := do
  IO.println s!"hello from inside: {input.length} characters"
  let cats := Lean.Parser.parserExtension.getState (← Lean.mkEmptyEnvironment) |>.categories
  IO.println s!"{cats.toList.map (·.1)}"

end LeanMachine.Compile
