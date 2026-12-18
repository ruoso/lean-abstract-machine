import Lean
import LeanMachine.Support
import LeanMachine.Export

/-! # Programs that run on the machine: the Lean compiler itself -/

namespace LeanMachine.Compile

/-- Only says that initialization worked. -/
def hello (input : String) : IO Unit := do
  IO.println s!"hello from inside: {input.length} characters"
  let cats := Lean.Parser.parserExtension.getState (← Lean.mkEmptyEnvironment) |>.categories
  IO.println s!"{cats.toList.map (·.1)}"

/-- Threads that redirect their output while another one does the same. Prints what each
captured, which must not depend on the other. -/
def streams (_ : String) : IO Unit := do
  let gate ← IO.Promise.new (α := Unit)
  let a ← IO.asTask <| IO.FS.withIsolatedStreams (m := IO) do
    IO.print "a1 "
    let _ := (← IO.wait gate.result!)
    IO.print "a2"
  let b ← IO.asTask <| IO.FS.withIsolatedStreams (m := IO) do
    IO.print "b1 "
    gate.resolve ()
    IO.wait (← IO.asTask (return) : Task (Except IO.Error Unit)) |> discard
    IO.print "b2"
  let (b, _) ← IO.ofExcept (← IO.wait b)
  let (a, _) ← IO.ofExcept (← IO.wait a)
  IO.println s!"{a}; {b}"

/-- Compile a Lean file that imports nothing, and write what it declares in the format
of proof checkers. The first line of the input is the name of the module. -/
unsafe def compile (input : String) : IO Unit := do
  let module := (input.takeWhile (· != '\n')).toString
  let source := (input.drop (module.length + 1)).toString
  Lean.enableInitializersExecution
  let some env ← Lean.Elab.runFrontend source {} (module ++ ".lean") module.toName
    | throw (.userError "the file has errors")
  Export.export_ (env.constants.map₂.toList.map (·.2))

end LeanMachine.Compile
