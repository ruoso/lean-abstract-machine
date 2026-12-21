import Lean
import LeanMachine.Support
import LeanMachine.Export
import LeanMachine.Eval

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

/-- A promise that is dropped without being resolved has the result `none`. One that is only
resolved by a thread that waits for such a promise still gets its value. -/
def promises (_ : String) : IO Unit := do
  let late ← IO.Promise.new (α := Nat)
  let dropped ← do
    let p ← IO.Promise.new (α := Nat)
    pure p.result?
  let _ ← IO.mapTask (t := dropped) fun r => late.resolve (if r.isNone then 7 else 8)
  IO.println s!"{late.result?.get} {dropped.get}"

/-- A thread that waits for a promise that only it can resolve. -/
def deadlock (_ : String) : IO Unit := do
  let p ← IO.Promise.new (α := Nat)
  let r := p.result?.get
  p.resolve (r.getD 0)
  IO.println "unreachable"

/-- Compile a Lean file, and write what it declares in the format
of proof checkers. The first line of the input is the name of the module. Also write the
compiled module to `olean?`, and the other files that Lean writes with it. -/
unsafe def compileFile (input : String) (olean? : Option System.FilePath := none) : IO Export.State := do
  let module := (input.takeWhile (· != '\n')).toString
  let source := (input.drop (module.length + 1)).toString
  Lean.enableInitializersExecution
  let some env ← Lean.Elab.runFrontend source {} (module ++ ".lean") module.toName (oleanFileName? := olean?)
    | throw (.userError "the file has errors")
  Export.export_ (env.constants.map₂.toList.map (·.2)) fun n => (env.getModuleIdxFor? n).isSome

unsafe def compile (input : String) : IO Unit := discard (compileFile input)

/-- The same, with Lean itself writing the compiled module. -/
unsafe def compileTo (olean : System.FilePath) (input : String) : IO Unit :=
  discard (compileFile input olean)

/-- What `compileFile` returned. The program ends then, so it would be a waste of time to free it. -/
initialize leftover : IO.Ref Export.State ← IO.mkRef {}

/-- The same on the machine, which also gets the files to import, the functions that
they can call, and the names of the files that it can write. If there are any, the first
is the compiled module. -/
unsafe def compileWith (input : String) (files : Array Files.File)
    (builtins : Array (Array Eval.Builtin)) (outputs : Array String) : IO Unit := do
  Files.install files
  Files.installOutputs outputs
  Eval.builtinsRef.set builtins
  Lean.searchPathRef.set ["lib"]
  leftover.set (← compileFile input (outputs[0]?.map System.FilePath.mk))

end LeanMachine.Compile
