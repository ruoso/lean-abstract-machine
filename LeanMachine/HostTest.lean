import LeanMachine.AsLean
import LeanMachine.ToRust
import LeanMachine.Compile

/-! # Tests of what runs on the host, and of reading files, checked by `lake build`

`LeanMachine.AsLean` is what Lake runs in place of `lean`: it takes Lake's arguments, answers the
compiler's requests for files, and records them. These check it here, natively, together with the
handles through which Lean's code reads what the host answered, the compiler's first line of input,
and the paths that `LeanMachine.ToRust` writes. -/

namespace LeanMachine.HostTest

open Lean LeanMachine

/-! ## Lake's arguments -/

def lakeArgs : List String :=
  ["/p/A.lean", "-o", "/p/A.olean", "-i", "/p/A.ilean", "-c", "/p/A.c", "--setup", "/p/A.json", "--json"]

#guard match AsLean.Request.parse lakeArgs with
  | .ok r => r.file == "/p/A.lean" && r.setup == "/p/A.json" && r.olean? == some "/p/A.olean" &&
      r.ilean? == some "/p/A.ilean" && r.c? == some "/p/A.c" && r.json && r.threads?.isNone
  | .error _ => false

#guard match AsLean.Request.parse ["--threads=3", "A.lean", "--setup", "s"] with
  | .ok r => r.threads? == some 3 && r.olean?.isNone && !r.json
  | .error _ => false

/-- What the host refuses, rather than ignore: it might change the result. -/
def refused (args : List String) : Bool := (AsLean.Request.parse args) matches .error _

#guard refused ["A.lean"]                                  -- no setup
#guard refused ["A.lean", "B.lean", "--setup", "s"]        -- two files
#guard refused ["A.lean", "--setup", "s", "--server"]      -- an option it does not know
#guard refused ["A.lean", "--setup", "s", "-D", "x=1"]
#guard refused ["A.lean", "--setup"]                       -- no value
#guard refused ["A.lean", "--setup", "s", "--threads=x"]
#guard refused ["--setup", "s"]                            -- no file

/-! ## The record of what was read -/

/-- An answer, written to the record and read back. -/
def roundTrip (path : String) (b : ByteArray) : Bool :=
  match AsLean.readRecord ((AsLean.recordAnswer path b).compress ++ "\n") with
  | .ok #[(p, b')] => p == path && b'.data == b.data
  | _ => false

#guard roundTrip "missing" ⟨#[0]⟩
#guard roundTrip "a/dir" ⟨#[1]⟩
#guard roundTrip "text" (⟨#[2]⟩ ++ "héllo\nworld\n".toUTF8)
#guard roundTrip "empty" ⟨#[2]⟩
#guard roundTrip "binary" ⟨#[2, 0xff, 0, 0xc3, 0x28, 0x10]⟩
#guard roundTrip "a path with\na line break and \"quotes\"" ⟨#[0]⟩

-- Text is kept as text, so that the record can be read; other bytes as hexadecimal.
#guard (AsLean.recordAnswer "f" (⟨#[2]⟩ ++ "ab".toUTF8)).compress == "{\"path\":\"f\",\"text\":\"ab\"}"
#guard (AsLean.recordAnswer "f" ⟨#[2, 0xff, 0x0a]⟩).compress == "{\"hex\":\"ff0a\",\"path\":\"f\"}"
#guard (AsLean.recordAnswer "d" ⟨#[1]⟩).compress == "{\"dir\":true,\"path\":\"d\"}"

-- Several requests, in order, and blank lines between them.
#guard match AsLean.readRecord "{\"path\":\"a\"}\n\n{\"dir\":true,\"path\":\"b\"}\n" with
  | .ok rs => rs.map (fun (p, b) => (p, b.data)) == #[("a", #[0]), ("b", #[1])]
  | .error _ => false

#guard (AsLean.readRecord "not json\n") matches .error _
#guard (AsLean.readRecord "{\"text\":\"no path\"}\n") matches .error _

/-! ## Which files the host answers for -/

def kind (b : ByteArray) : String :=
  match (b[0]? : Option UInt8).map (·.toNat) with
  | some 1 => "a directory"
  | some 2 => s!"a file of {b.size - 1} bytes"
  | _ => "none"

/--
info: root/sub/a.txt: a file of 3 bytes
root/sub: a directory
root: a directory
root/sub/../sub/a.txt: a file of 3 bytes
root/missing: none
secret.txt: none
root/../secret.txt: none
root/sub/../../secret.txt: none
rootx/b.txt: none
-/
#guard_msgs in
#eval show IO Unit from IO.FS.withTempDir fun d => do
  let d ← IO.FS.realPath d
  IO.FS.createDirAll (d / "root" / "sub")
  IO.FS.createDirAll (d / "rootx")
  IO.FS.writeFile (d / "root" / "sub" / "a.txt") "abc"
  IO.FS.writeFile (d / "secret.txt") "s"
  -- Its name starts as the root's does, but it is not in it.
  IO.FS.writeFile (d / "rootx" / "b.txt") "b"
  for p in ["root/sub/a.txt", "root/sub", "root", "root/sub/../sub/a.txt", "root/missing",
      "secret.txt", "root/../secret.txt", "root/sub/../../secret.txt", "rootx/b.txt"] do
    IO.println s!"{p}: {kind (← AsLean.answer #[d / "root"] (d / p).toString)}"

-- With no directories given, there is nothing to read.
/-- info: none -/
#guard_msgs in
#eval show IO Unit from IO.FS.withTempDir fun d => do
  IO.FS.writeFile (d / "a.txt") "a"
  IO.println (kind (← AsLean.answer #[] (d / "a.txt").toString))

/-! ## Reading what the host answered -/

/--
info: "one\n"
"two"
"\n"
"three"
""
0
-/
#guard_msgs in
#eval show IO Unit from do
  let h : Files.Handle := { file := 0, pos := ← IO.mkRef 0, data? := some "one\ntwo\nthree".toUTF8 }
  IO.println (repr (← h.getLine))
  IO.println (repr (String.fromUTF8! (← h.read 3)))
  IO.println (repr (← h.getLine))
  IO.println (repr (← h.getLine))
  IO.println (repr (← h.getLine))
  IO.println (← h.read 10).size

/-- info: cannot write: true, cannot read: true -/
#guard_msgs in
#eval show IO Unit from do
  let r : Files.Handle := { file := 0, pos := ← IO.mkRef 0, data? := some "x".toUTF8 }
  let w : Files.Handle := { file := 0, pos := ← IO.mkRef 0 }
  let fails (x : IO Unit) : IO Bool := try x; pure false catch _ => pure true
  IO.println s!"cannot write: {← fails (r.write "y".toUTF8)}, cannot read: {← fails (discard (w.read 1))}"

/-! ## The compiler's first line -/

#guard match Compile.Header.parse "Foo.Bar" with
  | .ok h => h.module == `Foo.Bar && h.file?.isNone && h.setup?.isNone && !h.json
  | .error _ => false

def setupLine (s : ModuleSetup) (more : List (String × Json) := []) : String :=
  (Json.mkObj (("setup", toJson s) :: more)).compress

#guard match Compile.Header.parse (setupLine { name := `A.B } [("json", true), ("file", "/p/A/B.lean")]) with
  | .ok h => h.module == `A.B && h.json && h.file? == some "/p/A/B.lean" && h.setup?.isSome
  | .error _ => false

-- Plugins and shared libraries are native code, which the machine cannot run.
#guard (Compile.Header.parse (setupLine { name := `A, plugins := #["/p/x.so"] })) matches .error _
#guard (Compile.Header.parse (setupLine { name := `A, dynlibs := #["/p/x.so"] })) matches .error _
#guard (Compile.Header.parse "{not json") matches .error _

/-! ## Paths in the generated package -/

#guard ToRust.relative "/a/b/c" "/a/x" == "../../x"
#guard ToRust.relative "/a" "/a/b/c" == "b/c"
#guard ToRust.relative "/home/u/m/rust/target/compiler" "/home/u/m/rust" == "../.."
#guard ToRust.relative "/x/y" "/z" == "../../z"

end LeanMachine.HostTest
