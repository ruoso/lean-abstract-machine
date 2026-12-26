import LeanMachine.Image
import LeanMachine.Olean
import Lean.Setup
import Lean.Elab.ParseImportsFast

/-!
# The machine in place of `lean`, for Lake

`lean-machine-host ARGS...` takes the arguments that Lake gives `lean` to compile a module, and
compiles it with the compiler translated to Rust instead. It writes the same files, and also the
export for proof checkers, next to the compiled module, in a file that ends in `.ndjson`. It runs on
the host, and reads only what Lake says that the module imports, which it gives to the program.

The compiler translated to Rust is in the directory of its Rust package, where `lean-machine-dev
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

/-- The table of the functions that a file can call, with the numbers of their modules in
`modules`, which the program translated to Rust has in its binary (`LeanMachine/Functions.lean`). -/
def Functions.table (fs : Functions) : ByteArray :=
  LeanMachine.Functions.encode <| (fs.modules.mapIdx fun i (_, entries) =>
    entries.map fun (n, arity, f) => (n, i, arity, f)).flatten

/-- What the program needs besides a file to compile: the files that it imports, as `paths`, and
the modules among them whose functions it can call. Only those: a file can declare the names of
other modules itself. -/
def argsImage (fs : Functions) (modules : Array Name) (paths : Array Image.Group) : ByteArray :=
  let imported : NameSet := modules.foldl (·.insert ·) {}
  let numbers := (fs.modules.mapIdx fun i (m, _) => (i, m)).filterMap fun (i, m) =>
    if imported.contains m then some i else none
  Image.image #[] #[] fs.start paths #[.bytes (LeanMachine.Functions.modules numbers)] 0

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

/-- The arguments that Lake passes to `lean`, and those of `lean-machine-host` itself. Others are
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

/-! ## Reading other files

Lean's code reads some files besides the imports: `include_str` reads one named relative to the
source, and some of Mathlib's linters read files of the project. The program asks for them, and
this answers, for files in the directories that `--read=DIR` names, and only those. A path is
taken as Lean would take it, relative to the directory that Lake runs `lean` in, and the links in it
and `..` are followed before it is looked for in them. The answers are recorded next to the
outputs, so that a run can be checked or repeated. -/

/-- The answer of `Files.askFile`: none, a directory, or a file. -/
def answer (roots : Array FilePath) (p : String) : IO ByteArray := do
  let none' : ByteArray := ⟨#[0]⟩
  let path : FilePath := p
  let path ← if path.isAbsolute then pure path else pure ((← IO.currentDir) / path)
  let real ← try IO.FS.realPath path catch _ => return none'
  let under (root : FilePath) := root.components.isPrefixOf real.components
  if !roots.any under then return none'
  match (← real.metadata).type with
  | .dir => return ⟨#[1]⟩
  | .file => return ⟨#[2]⟩ ++ (← IO.FS.readBinFile real)
  | _ => return none'

/-- One request in the record, and its answer. -/
def recordAnswer (path : String) (b : ByteArray) : Json :=
  let data := b.extract 1 b.size
  Json.mkObj <| ("path", toJson path) :: match (b[0]? : Option UInt8).map (·.toNat) with
    | some 1 => [("dir", true)]
    | some 2 => match String.fromUTF8? data with
      | some t => [("text", toJson t)]
      | none => [("hex", toJson (String.join (data.toList.map fun x => (Nat.toDigits 16 (x.toNat + 256)).drop 1 |> String.ofList)))]
    | _ => []

/-- The requests and answers of a record. -/
def readRecord (text : String) : Except String (Array (String × ByteArray)) := do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let j ← Json.parse line
    let path ← j.getObjValAs? String "path"
    let b : ByteArray ←
      if (j.getObjValAs? Bool "dir").toOption == some true then pure ⟨#[1]⟩
      else if let .ok t := j.getObjValAs? String "text" then pure (⟨#[2]⟩ ++ t.toUTF8)
      else if let .ok h := j.getObjValAs? String "hex" then
        let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
        let cs := h.toList.toArray
        pure ⟨#[(2 : UInt8)] ++ (Array.range (cs.size / 2)).map fun i => (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!).toUInt8⟩
      else pure ⟨#[0]⟩
    out := out.push (path, b)
  return out

/-- Exactly `n` bytes, or fewer at the end. -/
partial def readExactly (h : IO.FS.Handle) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let b ← h.read (n - acc.size).toUSize
  if b.isEmpty then return acc
  readExactly h n (acc ++ b)

/-- Answer what the program asks on its standard error, and show the rest of what it writes there,
until it ends. The requests and answers, in order. A program in a sandbox cannot remove files, so it
also says which of its outputs to remove, of those in `outputs`. -/
partial def serve (err stdin : IO.FS.Handle) (answer : String → IO ByteArray) (outputs : Array FilePath)
    (done : Array Json := #[]) : IO (Array Json) := do
  let line ← err.getLine
  if line.isEmpty then return done
  let number (p : String) := (line.dropPrefix? p).bind (·.toString.trimAsciiEnd.toString.toNat?)
  if let some n := number "\x01ask " then
    let path := String.fromUTF8! (← readExactly err n)
    let b ← answer path
    stdin.putStr s!"{b.size}\n"
    stdin.write b
    stdin.flush
    return ← serve err stdin answer outputs (done.push (recordAnswer path b))
  if let some n := number "\x01remove " then
    let path : FilePath := String.fromUTF8! (← readExactly err n)
    if outputs.contains path && (← path.pathExists) then IO.FS.removeFile path
    return ← serve err stdin answer outputs done
  -- How it went, which Lake would show as information about each file.
  let line := line.trimAsciiEnd.toString
  if !line.isEmpty && !line.startsWith "finished, " then IO.eprintln line
  serve err stdin answer outputs done

/-- What a compiled file is, from the end of its name, of those in `Olean.groups`. -/
def extension (p : FilePath) : Option String :=
  ["olean.server", "olean.private", "olean", "ir.sig", "ir"].find? (p.toString.endsWith s!".{·}")

/-- Compile the file with the program, and return its exit code. -/
def run (r : Request) (fs : Functions) (program : FilePath) (roots : Array FilePath := #[])
    (sandbox := "require") : IO UInt32 := do
  let roots ← roots.mapM IO.FS.realPath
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
  let export? := r.olean?.map (·.withExtension "ndjson")
  let outputs := #[r.olean?.map (s!"--olean={·}"), r.ilean?.map (s!"--ilean={·}"), r.c?.map (s!"--c={·}"),
    export?.map (s!"--export={·}")].filterMap id
  -- All the files that it may write, as `Outputs::open` in `rust/src/lib.rs` names them.
  let parts := ["olean", "olean.server", "olean.private", "ir.sig", "ir"]
  let written := (r.olean?.map fun o => parts.toArray.map (o.withExtension ·)).getD #[] ++
    #[r.ilean?, r.c?, export?].filterMap id
  let threads := r.threads?.map (s!"--threads={·}") |>.toArray
  try
    let argv := threads ++ #[s!"--args={args}", "--ask", s!"--sandbox={sandbox}"] ++ outputs ++ #[input.toString]
    let child ← IO.Process.spawn
      { cmd := program.toString, args := argv, stdin := .piped, stdout := .inherit, stderr := .piped }
    let (stdin, child) ← child.takeStdin
    let asked ← serve child.stderr stdin (answer roots) written
    let code ← child.wait
    -- Also if it was ended, and could not say.
    if code != 0 then
      for p in written do
        if ← p.pathExists then IO.FS.removeFile p
    if let some o := r.olean? then
      IO.FS.writeFile (o.withExtension "reads") (String.join (asked.toList.map (·.compress ++ "\n")))
    return code
  finally
    IO.FS.removeFile args
    IO.FS.removeFile input

end LeanMachine.AsLean
