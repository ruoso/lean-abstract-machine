import Lean
import LeanMachine.Support
import LeanMachine.Export
import LeanMachine.Eval
import Lean.Compiler.LCNF.EmitC

/-! # Programs that run on the machine: the Lean compiler itself -/

namespace LeanMachine.Compile

open Lean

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

/-- How to compile a file, from the first line of the input. That is the name of its module, or
an object on one line with the module's setup under `"setup"`, as Lake writes it to `setup.json`
but with the files that the program got, `"json": true` for messages in JSON, as with
`lean --json`, and under `"file"` the name of the file, as Lean's messages give it. -/
structure Header where
  module : Name
  setup? : Option ModuleSetup := none
  json : Bool := false
  file? : Option String := none

def Header.parse (line : String) : Except String Header := do
  if !line.startsWith "{" then return { module := line.toName }
  let j ← Json.parse line
  let setup : ModuleSetup ← j.getObjValAs? _ "setup"
  if !setup.plugins.isEmpty || !setup.dynlibs.isEmpty then
    throw "plugins and shared libraries are native code, which the abstract machine cannot run"
  return { module := setup.name, setup? := some setup, json := (j.getObjValAs? Bool "json").toOption.getD false,
           file? := (j.getObjValAs? String "file").toOption }

/-- The files to write, besides the messages: the compiled module, and the other files that Lean
writes with it; what `lean -i` and `lean -c` write; and the export for proof checkers, which goes
to the standard output without this. -/
structure Outputs where
  olean? : Option System.FilePath := none
  ilean? : Option System.FilePath := none
  c? : Option System.FilePath := none
  export? : Option System.FilePath := none
  /-- Whether proofs are checked in tasks of their own: see `LeanMachine.Proofs`. Only on the
  machine: Lean's own kernel does not. -/
  deferProofs : Bool := false

/-- Compile a Lean file, and write what it declares in the format of proof checkers. -/
unsafe def compileFile (input : String) (out : Outputs := {}) : IO Export.State := do
  let line := (input.takeWhile (· != '\n')).toString
  let source := (input.drop (line.length + 1)).toString
  let h ← IO.ofExcept (Header.parse line)
  let fileName := h.file?.getD (h.module.toString ++ ".lean")
  Lean.enableInitializersExecution
  let frontend := Lean.Elab.runFrontend source {} fileName h.module (oleanFileName? := out.olean?)
      (ileanFileName? := out.ilean?) (jsonOutput := h.json) (setup? := h.setup?)
  -- With proofs checked in tasks of their own, and what Lean prints held back until they are all
  -- accepted. If one is not, again with each in the kernel's chain, to report it as Lean does.
  let r ← if !out.deferProofs then frontend else do
    Proofs.deferRef.set true
    let (printed, r) ← IO.FS.withIsolatedStreams frontend.toBaseIO
    Proofs.deferRef.set false
    if ← Proofs.rejected then
      Proofs.pending.set #[]
      Lean.enableInitializersExecution
      frontend
    else
      IO.print printed
      IO.ofExcept r
  let some env := r | throw (.userError "the file has errors")
  if let some c := out.c? then
    let code ← (Compiler.LCNF.emitC h.module).toIO' { fileName, fileMap := default } { env }
    IO.FS.writeFile c code
  let constants := env.constants.map₂.toList.map (·.2)
  let imported := fun n => (env.getModuleIdxFor? n).isSome
  match out.export? with
  | none => Export.export_ constants imported
  | some path => IO.FS.withFile path .write fun f => IO.withStdout (.ofHandle f) (Export.export_ constants imported)

unsafe def compile (input : String) : IO Unit := discard (compileFile input)

/-- For the tests: each line of the input is a path, and this says what Lean's functions for files
find there, which on the machine are the host's answers. -/
def reads (input : String) : IO Unit := do
  for p in input.splitOn "\n" do
    if p.isEmpty then continue
    let r ← try
        let m ← (p : System.FilePath).metadata
        if m.type == .dir then pure "a directory" else
        let s ← IO.FS.readFile p
        let ls ← IO.FS.lines p
        pure s!"{m.byteSize} bytes, {s.length} characters, {ls.size} lines"
      catch e => pure s!"{e}"
    IO.println s!"{p}: {r}"

/-- The same, with Lean itself writing the compiled module. -/
unsafe def compileTo (olean : System.FilePath) (input : String) : IO Unit :=
  discard (compileFile input { olean? := olean })

/-- What `compileFile` returned. The program ends then, so it would be a waste of time to free it. -/
initialize leftover : IO.Ref Export.State ← IO.mkRef {}

/-- What the program calls the files that `Outputs` can name, as `rust/src/lib.rs` does. The
compiled module is `out.olean`, and Lean adds to its name for the other files. -/
def outputNames : Outputs := { olean? := "out.olean", ilean? := "out.ilean", c? := "out.c", export? := "out.export" }

/-- The same on the machine, which also gets the files to import, the modules whose functions
they can call (`Eval.modulesRef`), and the names of the files that it can write, of those in
`outputNames`. -/
unsafe def compileWith (input : String) (files : Array Files.File)
    (modules : ByteArray) (outputs : Array String) : IO Unit := do
  Files.install files
  Files.installOutputs outputs
  Eval.modulesRef.set modules
  Lean.searchPathRef.set ["lib"]
  let has (p? : Option System.FilePath) := p?.filter (outputs.contains ·.toString)
  let n := outputNames
  leftover.set (← compileFile input
    { olean? := has n.olean?, ilean? := has n.ilean?, c? := has n.c?, export? := has n.export?,
      deferProofs := true })

end LeanMachine.Compile
