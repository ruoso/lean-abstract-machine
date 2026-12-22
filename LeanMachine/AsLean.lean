import LeanMachine.Image
import LeanMachine.Olean
import Lean.Setup
import Lean.Elab.ParseImportsFast

/-!
# The machine in place of `lean`, for Lake

`leanmachine lean ARGS...` takes the arguments that Lake gives `lean` to compile a module, and
compiles it with the compiler translated to Rust instead. It writes the same files, and also the
export for proof checkers, next to the compiled module, in a file that ends in `.ndjson`. It runs on
the host, and reads only what Lake says that the module imports, which it gives to the program.

The compiler translated to Rust is in the directory of its Rust package, where `leanmachine
compile` also wrote `functions`, the table of what a file can call, which `Functions` describes.
`scripts/sysroot.sh` makes a toolchain whose `lean` is this.
-/

namespace LeanMachine.AsLean
open Lean System

/-- The modules whose code is part of the program. -/
def isLean (m : Name) : Bool := [`Init, `Std, `Lean].contains m.getRoot

/-- The functions of the compiled program that a file can call, for each module that has any:
their names, the number of their arguments, and their numbers in the program. Also the program's
first function. -/
structure Functions where
  start : Nat
  modules : Array (Name × Array (Name × Nat × Nat))

/-- What the program needs besides a file to compile: the files that it imports, as `paths`, and
the functions of the modules among them that it can call. Only those: a file can declare the
names of other modules itself. -/
def argsImage (fs : Functions) (modules : Array Name) (paths : Array Image.Group) : ByteArray :=
  let imported : NameSet := modules.foldl (·.insert ·) {}
  let entries := (fs.modules.filter (imported.contains ·.1)).flatMap (·.2)
  let (table, ids) := Load.tableVal entries 0
  Image.image #[] #[] fs.start paths #[table] ids

unsafe def Functions.save (fs : Functions) (path : FilePath) : IO Unit :=
  discard <| CompactedRegion.save path `LeanMachine.AsLean.functions fs #[] none

unsafe def Functions.load (path : FilePath) : IO Functions :=
  return (← CompactedRegion.read (α := Functions) path #[]).1

/-- What Lake asks `lean` to do. -/
structure Request where
  file : FilePath
  setup : FilePath
  olean? : Option FilePath := none
  ilean? : Option FilePath := none
  c? : Option FilePath := none
  json : Bool := false
  /-- For the program. -/
  threads? : Option Nat := none

/-- The arguments that Lake passes to `lean`, and those of `leanmachine lean` itself. Others are
rejected rather than ignored, since they might change the result. -/
def Request.parse (args : List String) : Except String Request := do
  let mut file? := none
  let mut setup? := none
  let mut r : Request := { file := "", setup := "" }
  let mut rest := args
  while true do
    match rest with
    | [] => break
    | a :: more =>
      rest := more
      let arg : Except String (FilePath × List String) := match more with
        | v :: more => pure (v, more)
        | [] => throw s!"{a}: no file given"
      if a == "-o" then let (v, m) ← arg; rest := m; r := { r with olean? := v }
      else if a == "-i" then let (v, m) ← arg; rest := m; r := { r with ilean? := v }
      else if a == "-c" then let (v, m) ← arg; rest := m; r := { r with c? := v }
      else if a == "--setup" then let (v, m) ← arg; rest := m; setup? := some v
      else if a == "--json" then r := { r with json := true }
      else if let some n := a.dropPrefix? "--threads=" then
        let some n := n.toString.toNat? | throw s!"{a}: not a number"
        r := { r with threads? := n }
      else if a.startsWith "-" then throw s!"{a}: an option of lean that the abstract machine does not support"
      else if file?.isSome then throw s!"{a}: only one file can be compiled at a time"
      else file? := some (a : FilePath)
  let some file := file? | throw "no file to compile"
  let some setup := setup? | throw "no --setup: the abstract machine compiles a file only as Lake asks it to"
  return { r with file, setup }

/-- What a compiled file is, from the end of its name, of those in `Olean.groups`. -/
def extension (p : FilePath) : Option String :=
  ["olean.server", "olean.private", "olean", "ir.sig", "ir"].find? (p.toString.endsWith s!".{·}")

/-- Compile the file with the program, and return its exit code. -/
def run (r : Request) (fs : Functions) (program : FilePath) : IO UInt32 := do
  let setup ← ModuleSetup.load r.setup
  -- All that it imports. Lake leaves out Lean's own modules, which are found as Lean finds them.
  let imports ← match setup.imports? with
    | some i => pure i
    | none => pure (← parseImports' (← IO.FS.readFile r.file) r.file.toString).imports
  initSearchPath (← findSysroot)
  let modules ← Olean.closure (imports.map (·.module))
  -- The files of the imports, which the program knows by other names.
  let mut paths := #[]
  let mut arts : NameMap ImportArtifacts := {}
  for m in modules do
    let groups ← match setup.importArts.find? m with
      | some a => pure a.toArrays
      | none => do
        let o ← findOLean m
        (Olean.groups.toArray.map List.toArray).filterMapM fun g => do
          let fs ← (g.map o.withExtension).filterM (·.pathExists)
          return if fs.isEmpty then none else some fs
    let mut renamed := #[]
    for group in groups do
      let mut files := #[]
      for f in group do
        let some ext := extension f | throw (.userError s!"{f}: not a compiled Lean file")
        files := files.push (f, (modToFilePath "lib" m ext).toString)
      paths := paths.push files
      renamed := renamed.push (files.map (·.2 : _ → FilePath))
    if setup.importArts.contains m then arts := arts.insert m (.ofArrays renamed)
  let setup := { setup with importArts := arts }
  -- The file as Lake named it, which Lean's messages name too.
  let header := Json.mkObj [("setup", toJson setup), ("json", toJson r.json), ("file", toJson r.file.toString)]
  let image := argsImage fs (modules.filter isLean) paths
  let (h, args) ← IO.FS.createTempFile
  h.write image
  h.flush
  -- Too long for the command line, with many imports.
  let (h, input) ← IO.FS.createTempFile
  h.putStr (header.compress ++ "\n" ++ (← IO.FS.readFile r.file))
  h.flush
  let outputs := #[r.olean?.map (s!"--olean={·}"), r.ilean?.map (s!"--ilean={·}"), r.c?.map (s!"--c={·}"),
    r.olean?.map fun o => s!"--export={o.withExtension "ndjson"}"].filterMap id
  let threads := r.threads?.map (s!"--threads={·}") |>.toArray
  try
    let argv := threads ++ #[s!"--args={args}"] ++ outputs ++ #[input.toString]
    let child ← IO.Process.spawn
      { cmd := program.toString, args := argv, stdin := .null, stdout := .inherit, stderr := .piped }
    let err ← child.stderr.readToEnd
    let code ← child.wait
    -- How it went, which Lake would show as information about each file.
    for line in err.splitOn "\n" do
      if !line.isEmpty && !line.startsWith "finished, " then IO.eprintln line
    return code
  finally
    IO.FS.removeFile args
    IO.FS.removeFile input

end LeanMachine.AsLean
