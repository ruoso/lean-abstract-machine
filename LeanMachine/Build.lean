import Lean.Elab.ParseImportsFast
import Lean.Util.Path

/-!
# Building a project

`lean-machine-dev build DIR MODULE... --out=OUT` compiles the given modules from their sources in
`DIR`, and so the imports of theirs that are there too, each after those it imports. Modules
whose source isn't in `DIR` must have been compiled already, and are found as Lean finds them.

This runs on the host, and runs no code of the project: it only reads the imports at the top of
each file, as Lean's own build does. Each module is then compiled by a program of its own,
which is given the files of its imports and the files to write its module to.

For a module `A.B` it writes, in `OUT`:

* `A/B.olean`, and the other files that Lean writes with it;
* `A/B.out`: the messages and the export for proof checkers, which `lean-machine-check` reads;
* `A/B.err`: what the program reported about its run.

The modules that it writes are imported from `OUT` by those after them, before any other
module of the same name.
-/

namespace LeanMachine.Build
open Lean System

/-- A module of the project. -/
structure Module where
  name : Name
  source : FilePath
  /-- All that it imports, in the project or not. -/
  imports : Array Name
  /-- Those of its imports whose source is in the project. -/
  local_ : Array Name

/-- The modules of the project that `roots` need, themselves included, each after those it imports. -/
partial def plan (dir : FilePath) (roots : Array Name) : IO (Array Module) := do
  let rec visit (path : List Name) (m : Name) : StateT (NameSet × Array Module) IO Unit := do
    if (← get).1.contains m then return
    if path.contains m then
      throw (.userError s!"the imports of {m} lead back to it: {(m :: path).reverse}")
    let source := modToFilePath dir m "lean"
    if !(← source.pathExists) then return
    let header ← parseImports' (← IO.FS.readFile source) source.toString
    let imports := header.imports.map (·.module)
    for i in imports do visit (m :: path) i
    let local_ ← imports.filterM fun i => (modToFilePath dir i "lean").pathExists
    modify fun (seen, out) => (seen.insert m, out.push { name := m, source, imports, local_ })
  let mut todo : StateT (NameSet × Array Module) IO Unit := pure ()
  for m in roots do
    if !(← (modToFilePath dir m "lean").pathExists) then
      throw (.userError s!"{modToFilePath dir m "lean"}: no such file")
    todo := todo *> visit [] m
  let ((), _, out) ← todo.run ({}, #[])
  return out

/-- How each module is compiled. -/
inductive Backend where
  /-- By the compiler translated to Rust, given what `argsFor` writes. -/
  | translated (program : FilePath) (argsFor : Array Name → IO ByteArray) (threads : Option Nat)
  /-- By the machine in Rust, from an image that this runner writes. -/
  | interpreted (machine : FilePath)
  /-- By Lean itself, outside the machine, for comparison. -/
  | native

/-- Runs this runner itself, with as deep a stack as reading deep terms takes. -/
def self (args : Array String) : IO IO.Process.SpawnArgs := do
  return { cmd := "sh", args := #["-c", "ulimit -s unlimited && exec \"$0\" \"$@\"", (← IO.appPath).toString] ++ args }

/-- The commands that compile `m`, one after the other, writing its files under `out`. -/
def commands (backend : Backend) (out : FilePath) (m : Module) : IO (Array IO.Process.SpawnArgs) := do
  let file := m.source.toString
  let olean := s!"--olean={modToFilePath out m.name "olean"}"
  match backend with
  | .translated program argsFor threads =>
    let args := modToFilePath out m.name "args"
    IO.FS.writeBinFile args (← argsFor m.imports)
    let threads := threads.map (s!"--threads={·}") |>.toArray
    return #[{ cmd := program.toString, args := threads ++ #[s!"--args={args}", olean, file, m.name.toString] }]
  | .interpreted machine =>
    let image := modToFilePath out m.name "img"
    return #[← self #["compile", file, m.name.toString, s!"--image={image}"],
      { cmd := machine.toString, args := #[image.toString, file, m.name.toString, olean] }]
  | .native => return #[← self #["compile", file, m.name.toString, "--native", olean]]

/-- Runs the commands one after the other, with the output of the last one to `.out`. -/
def compile (cmds : Array IO.Process.SpawnArgs) (out : FilePath) (m : Module) (path : String) :
    IO UInt32 := do
  let log ← IO.FS.Handle.mk (modToFilePath out m.name "err") .write
  let result ← IO.FS.Handle.mk (modToFilePath out m.name "out") .write
  for h : i in [:cmds.size] do
    let child ← IO.Process.spawn { cmds[i] with
      stdin := .null, stdout := .piped, stderr := .piped, env := #[("LEAN_PATH", some path)] }
    let stderr ← IO.asTask child.stderr.readToEnd .dedicated
    let stdout ← child.stdout.readToEnd
    let code ← child.wait
    log.putStr (← IO.ofExcept stderr.get)
    -- The output of the steps before the last only says how they went.
    (if i + 1 = cmds.size then result else log).putStr stdout
    if code != 0 then return code
  return 0

/-- What became of a module. -/
inductive Outcome where
  | ok (ms : Nat)
  | failed (code : UInt32)
  /-- Not tried, because it imports one that failed. -/
  | skipped (dep : Name)

/-- Compiles `modules` in order, up to `jobs` at a time, each when those it imports are compiled. -/
def run (backend : Backend) (out : FilePath) (modules : Array Module) (jobs : Nat) :
    IO (Array (Name × Outcome)) := do
  -- The modules that are written here come first, before Lean's own.
  IO.FS.createDirAll out
  let first ← IO.FS.realPath out
  let path := System.SearchPath.toString (first :: ((← IO.getEnv "LEAN_PATH").map System.SearchPath.parse).getD [])
  searchPathRef.modify (first :: ·)
  let mut done : NameMap Outcome := {}
  let mut running : Array (Module × Nat × Task (Except IO.Error UInt32)) := #[]
  let mut todo := modules
  let mut order := #[]
  while todo.size > 0 || running.size > 0 do
    -- Those that cannot start, because an import failed.
    let mut rest := #[]
    for m in todo do
      match m.local_.find? fun i => match done.find? i with | some (.ok _) | none => false | _ => true with
      | some dep =>
        done := done.insert m.name (.skipped dep)
        order := order.push (m.name, Outcome.skipped dep)
        IO.println s!"skipped: {m.name}, because {dep} failed"
      | none => rest := rest.push m
    todo := rest
    -- Those that can start.
    let mut waiting := #[]
    for m in todo do
      if running.size < jobs && m.local_.all (done.contains ·) then
        IO.FS.createDirAll (modToFilePath out m.name "olean").parent.get!
        let cmds ← commands backend out m
        let task ← IO.asTask (compile cmds out m path) .dedicated
        running := running.push (m, ← IO.monoMsNow, task)
      else waiting := waiting.push m
    todo := waiting
    if h : running.size = 0 then
      if todo.isEmpty then break
      throw (.userError s!"no module can start: {todo.map (·.name)}")
    else
    -- Wait for one of them to finish.
    let _ ← IO.waitAny (running.map (·.2.2)).toList (by simp; omega)
    let mut still := #[]
    for (m, t0, task) in running do
      if !(← IO.hasFinished task) then still := still.push (m, t0, task); continue
      let outcome ← match task.get with
        | .ok 0 => pure (Outcome.ok ((← IO.monoMsNow) - t0))
        | .ok code => pure (.failed code)
        | .error e => do IO.eprintln s!"{m.name}: {e}"; pure (.failed 255)
      done := done.insert m.name outcome
      order := order.push (m.name, outcome)
      match outcome with
      | .ok ms => IO.println s!"ok: {m.name}, {ms} ms"
      | .failed code => IO.println s!"failed: {m.name}, exit code {code}, see {modToFilePath out m.name "err"}"
      | .skipped _ => pure ()
    running := still
  return order

end LeanMachine.Build
