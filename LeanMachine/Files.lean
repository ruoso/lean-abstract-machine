import Lean

/-!
# The files that a program can read

There is no file system. A run gets a fixed list of compiled Lean files as part of its
input, already in the form of values, and Lean's functions for files look there.
This code runs on the machine.
-/

namespace LeanMachine

open Lean

opaque ObjPointed : NonemptyType.{0}
/-- A value of any type. -/
def Obj : Type := ObjPointed.type
instance : Nonempty Obj := ObjPointed.property

namespace Files

structure File where
  path : String
  size : Nat
  data : Obj

initialize filesRef : IO.Ref (Std.HashMap String File) ← IO.mkRef {}
initialize dirsRef : IO.Ref (Std.HashSet String) ← IO.mkRef {}

def install (files : Array File) : BaseIO Unit := do
  let mut map : Std.HashMap String File := {}
  let mut dirs : Std.HashSet String := {}
  for f in files do
    map := map.insert f.path f
    let parts := f.path.splitOn "/"
    let mut dir := ""
    for p in parts.dropLast do
      dir := if dir.isEmpty then p else dir ++ "/" ++ p
      dirs := dirs.insert dir
  filesRef.set map
  dirsRef.set dirs

def noFile {α : Type} (p : String) : IO α :=
  throw (.noFileOrDirectory p 2 "no such file in the abstract machine")

def metadata (p : @& System.FilePath) : IO IO.FS.Metadata := do
  let info (type : IO.FS.FileType) (size : Nat) : IO.FS.Metadata :=
    { accessed := ⟨0, 0⟩, modified := ⟨0, 0⟩, byteSize := size.toUInt64, type, numLinks := 1 }
  if let some f := (← filesRef.get)[p.toString]? then return info .file f.size
  if (← dirsRef.get).contains p.toString then return info .dir 0
  noFile p.toString

/-- The same as `Lean.CompactedRegion`, whose fields are private. -/
structure Region where
  filePath : System.FilePath
  size : USize
  isMemoryMapped : Bool
  baseAddr : USize
  bufferOffset : USize
  root : Obj

unsafe def readRegion (p : @& System.FilePath) (_ : @& Array Region) : IO (Obj × Region) := do
  let some f := (← filesRef.get)[p.toString]? | noFile p.toString
  return (f.data, { filePath := p, size := f.size.toUSize, isMemoryMapped := true, baseAddr := 0,
                    bufferOffset := 0, root := f.data })

end LeanMachine.Files
