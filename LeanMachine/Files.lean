import Lean
import LeanMachine.Address
import LeanMachine.Proofs

/-!
# The files that a program can read and write

There is no file system. A run gets a fixed list of compiled Lean files as part of its
input, already in the form of values, and Lean's functions for files look there.

For any other file it asks the host, which answers with the file's bytes, says that it is a
directory, or has no answer. Which paths it answers is the host's choice: without one, none
(`askFile`). Lean's code reads such files, for `include_str` and some linters, but cannot write
them.

It can also write compiled files, but only those that the host opened for it before the run.
It names them by number, and `outputs` says which name Lean's code uses for each.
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
  throw (.noFileOrDirectory p 2 "")

/-- Ask the host for a file. The first byte of the answer is 0 for none, 1 for a directory, and 2
for a file, whose bytes follow. -/
@[extern "lean_machine_ask_file"]
opaque askFile (path : @& String) : BaseIO ByteArray

inductive Answer where
  | none
  | dir
  | file (bytes : ByteArray)

/-- What the host answered, so that it is asked about each path once. -/
initialize answersRef : IO.Ref (Std.HashMap String Answer) ← IO.mkRef {}

def ask (p : String) : BaseIO Answer := do
  if let some a := (← answersRef.get)[p]? then return a
  let b ← askFile p
  let a := match (b[0]? : Option UInt8).map (·.toNat) with
    | some 1 => .dir
    | some 2 => .file (b.extract 1 b.size)
    | _ => .none
  answersRef.modify (·.insert p a)
  return a

def metadata (p : @& System.FilePath) : IO IO.FS.Metadata := do
  let info (type : IO.FS.FileType) (size : Nat) : IO.FS.Metadata :=
    { accessed := ⟨0, 0⟩, modified := ⟨0, 0⟩, byteSize := size.toUInt64, type, numLinks := 1 }
  if let some f := (← filesRef.get)[p.toString]? then return info .file f.size
  if (← dirsRef.get).contains p.toString then return info .dir 0
  match ← ask p.toString with
  | .file b => return info .file b.size
  | .dir => return info .dir 0
  | .none => noFile p.toString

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

/-! ## Writing compiled files

`CompactedRegion.save` of Lean's runtime, rewritten. It writes the objects that a value consists of,
each after those it refers to, and the same contents only once. A pointer is the address that the
object will have when Lean maps the file into memory. -/

/-- How Lean's runtime would store a value. -/
inductive Shape where
  /-- A word that stands for the value itself, with no object. -/
  | box (word : Nat)
  | ctor (tag : Nat) (fields : Array Obj) (scalars : ByteArray)
  | array (xs : Array Obj)
  | bytes (b : ByteArray)
  | str (s : String)
  /-- A number too large for a word, and the size of a negative one. -/
  | nat (n : Nat)
  | neg (n : Nat)
  /-- Something that is not plain data. -/
  | other (kind : String)
  deriving Nonempty

@[extern "lean_machine_shape"]
opaque shape (x : @& Obj) : Shape
/-- Write bytes at a position of output file `k`. -/
@[extern "lean_machine_write"]
opaque write (k : Nat) (pos : Nat) (bytes : @& ByteArray) : BaseIO Unit

/-- What Lean's code calls the files that the host opened, by number. -/
initialize outputsRef : IO.Ref (Array String) ← IO.mkRef #[]

def installOutputs (names : Array String) : BaseIO Unit := outputsRef.set names

/-- A file as Lean's code sees it when it opens one itself: one that the host opened, to write it
from the start, or one that the host answered for, to read it. -/
structure Handle where
  file : Nat
  pos : IO.Ref Nat
  /-- The bytes of a file to read. -/
  data? : Option ByteArray := none

/-- Open a file. To write, only those that the host opened for the program; to read, those that it
answers for. -/
def openFile (p : @& String) (mode : UInt8) : IO Handle := do
  -- `IO.FS.Mode.read`.
  if mode == 0 then
    match ← ask p with
    | .file b => return { file := 0, pos := ← IO.mkRef 0, data? := some b }
    | .dir => throw (.inappropriateType (some p) 21 "is a directory")
    | .none => noFile p
  -- `IO.FS.Mode.write` and `writeNew`.
  Proofs.ensure
  let some file := (← outputsRef.get).idxOf? p | throw (.permissionDenied (some p) 13 "the abstract machine cannot write this file")
  if mode != 1 && mode != 2 then throw (.permissionDenied (some p) 13 "the abstract machine can only write this file")
  return { file, pos := ← IO.mkRef 0 }

def notWritable {α : Type} : IO α := throw (.permissionDenied none 9 "the abstract machine only reads this file")
def notReadable {α : Type} : IO α := throw (.permissionDenied none 9 "the abstract machine only writes this file")

def Handle.write (h : @& Handle) (b : @& ByteArray) : IO Unit := do
  if h.data?.isSome then notWritable
  let pos ← h.pos.modifyGet fun n => (n, n + b.size)
  Files.write h.file pos b

def Handle.putStr (h : @& Handle) (s : @& String) : IO Unit := h.write s.toUTF8
def Handle.flush (_ : @& Handle) : IO Unit := return

/-- Up to `n` bytes from where the last read stopped; none at the end. -/
def Handle.read (h : @& Handle) (n : USize) : IO ByteArray := do
  let some d := h.data? | notReadable
  let pos ← h.pos.modifyGet fun i => (i, min d.size (i + n.toNat))
  return d.extract pos (min d.size (pos + n.toNat))

/-- The next line, with its line break if it has one; the empty string at the end. -/
def Handle.getLine (h : @& Handle) : IO String := do
  let some d := h.data? | notReadable
  let pos ← h.pos.get
  let mut i := pos
  while i < d.size && d[i]! != 10 do
    i := i + 1
  let stop := if i < d.size then i + 1 else i
  h.pos.set stop
  match String.fromUTF8? (d.extract pos stop) with
  | some s => return s
  | none => throw (.userError "the file is not text in UTF-8")

/-- What a compiled file says about the Lean that wrote it, which reads only its own. -/
def leanVersion : String := "4.37.0-rc1"
def githash : String := "0b77e12952ad39077d80d8bd6b66d601f225c321"

/-- The state of `saveRegion`, which goes on in the next part of a module. Addresses are counted from
`base`, and objects already written are found again by address or by contents. -/
structure Compactor where
  base : Nat
  /-- The bytes so far, of this part and those before, with the space between them. -/
  size : IO.Ref Nat
  /-- Bytes not written yet, which end at `size`. -/
  pending : IO.Ref ByteArray
  byAddr : IO.Ref (Std.HashMap USize UInt64)
  byContents : IO.Ref (Std.HashMap (Array UInt64) UInt64)

/-- The file being written, and where it starts. -/
structure Part where
  file : Nat
  start : Nat

def pushWord (b : ByteArray) (w : UInt64) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do b := b.push (w >>> (8 * i).toUInt64).toUInt8
  return b

/-- Bytes as words, filled up with zeros. -/
def words (b : ByteArray) : Array UInt64 := Id.run do
  let mut out := .emptyWithCapacity ((b.size + 7) / 8)
  for i in [0:(b.size + 7) / 8] do
    let mut w : UInt64 := 0
    for j in [0:8] do w := w ||| (if 8 * i + j < b.size then b.get! (8 * i + j) else 0).toUInt64 <<< (8 * j).toUInt64
    out := out.push w
  return out

/-- The first word of an object: its size if it is small, the number of other things, and its kind. -/
def header (size other tag : Nat) : UInt64 :=
  (size.toUInt64 <<< 32) ||| (other.toUInt64 <<< 48) ||| (tag.toUInt64 <<< 56)

def flush (c : Compactor) (part : Part) : IO Unit := do
  let b ← c.pending.modifyGet fun b => (b, .empty)
  if b.size > 0 then write part.file ((← c.size.get) - b.size - part.start) b

/-- Add an object at the end. Its address, given the words that follow the first. -/
def emit (c : Compactor) (part : Part) (ws : Array UInt64) : IO UInt64 := do
  let at_ ← c.size.modifyGet fun n => (n, n + 8 * ws.size)
  let big ← c.pending.modifyGet fun b =>
    let b := ws.foldl pushWord b
    (decide (b.size ≥ 1 <<< 20), b)
  if big then flush c part
  return (c.base + at_).toUInt64

/-- The same, unless an object with the same contents is there already. -/
def emitShared (c : Compactor) (part : Part) (ws : Array UInt64) : IO UInt64 := do
  if let some a := (← c.byContents.get)[ws]? then return a
  let a ← emit c part ws
  c.byContents.modify (·.insert ws a)
  return a

/-- A large number, in Lean's encoding of GMP's: the number of 64-bit digits, with the sign, and
where they are. Lean writes such an object once for each copy in memory, which may share the same
value with others. The machine has no addresses for numbers, so this writes each value once. Then a
file can have fewer such objects than Lean's, and so fewer of those that refer to them. -/
def emitNat (c : Compactor) (part : Part) (n : Nat) (negative : Bool) : IO UInt64 := do
  let digits := Id.run do
    let mut out := #[]
    let mut m := n
    while m > 0 do
      out := out.push (m % 2 ^ 64).toUInt64
      m := m / 2 ^ 64
    return out
  let count := digits.size.toUInt64
  let signed := if negative then (0 - count) &&& 0xffffffff else count
  let key := #[header (24 + 8 * digits.size) 0 250, count ||| (signed <<< 32), 0] ++ digits
  if let some a := (← c.byContents.get)[key]? then return a
  let at_ := (← c.size.get) + c.base
  let a ← emit c part (key.set! 2 (at_ + 24).toUInt64)
  c.byContents.modify (·.insert key a)
  return a

def unsupported (kind : String) : IO.Error :=
  .userError s!"{kind} cannot be saved in a compiled file"

/-- The word that stands for a value in a compiled file: itself, or its address. -/
partial def wordOf (c : Compactor) (part : Part) (x : Obj) : IO UInt64 := do
  -- Only constructors are found by address: the machine has no addresses for other objects.
  let a := unsafe addrKey x
  if let some w := (← c.byAddr.get)[a]? then return w
  match shape x with
  | .box w => return w.toUInt64
  | .ctor tag fs s =>
    if tag > 244 || fs.size > 256 || s.size > 1024 then throw (unsupported s!"a constructor with tag {tag}")
    let fields ← fs.mapM fun f => wordOf c part f
    let size := 8 + 8 * fs.size + (s.size + 7) / 8 * 8
    let w ← emitShared c part (#[header size fs.size tag] ++ fields ++ words s)
    c.byAddr.modify (·.insert a w)
    return w
  | .array xs =>
    let elems ← xs.mapM fun x => wordOf c part x
    let n := xs.size.toUInt64
    emitShared c part (#[header 1 0 246, n, n] ++ elems)
  | .bytes b => emitShared c part (#[header 1 1 248, b.size.toUInt64, b.size.toUInt64] ++ words b)
  | .str s =>
    let b := s.toUTF8.push 0
    emitShared c part (#[header 1 0 249, b.size.toUInt64, b.size.toUInt64, s.length.toUInt64] ++ words b)
  | .nat n => emitNat c part n false
  | .neg n => emitNat c part n true
  | .other kind => throw (unsupported kind)

def bytesLE (n : Nat) (count : Nat) : ByteArray :=
  ⟨(Array.range count).map fun i => (n >>> (8 * i)).toUInt8⟩

def padded (s : String) (n : Nat) : ByteArray :=
  let b := s.toUTF8.extract 0 n
  b ++ ⟨.replicate (n - b.size) 0⟩

/-- Write `data` to the file that Lean's code calls `fname`. Lean's own function also takes the
regions of files that the data may refer to instead of copying from them, but is never given any
when it writes a module. Closures are not supported either. -/
unsafe def saveRegion (fname : @& System.FilePath) (key : @& Name) (data : @& Obj)
    (depRegions : @& Array Region) (prev : Option Compactor) (allowClosures : Bool) : IO Compactor := do
  let fail (why : String) : IO.Error := .userError s!"failed to write '{fname}': {why}"
  Proofs.ensure
  let some k := (← outputsRef.get).idxOf? fname.toString
    | throw (fail "the abstract machine can only write the files that the host opened for it")
  if !depRegions.isEmpty then throw (fail "objects of other files are not supported")
  if allowClosures then throw (fail "closures are not supported")
  let c ← match prev with
    | some c => pure c
    | none =>
      -- As Lean does: an address derived from the name, where `mmap` is likely to work.
      let base := key.hash.toNat % 0x7f0000000000 / 0x10000 * 0x10000
      pure { base, size := ← IO.mkRef 0, pending := ← IO.mkRef .empty,
             byAddr := ← IO.mkRef {}, byContents := ← IO.mkRef {} }
  -- Each part starts at an address that `mmap` accepts.
  let start := ((← c.size.get) + 0xffff) / 0x10000 * 0x10000
  -- The header, the size of the data, and the root, which are written last.
  c.size.set (start + 104)
  let part := { file := k, start }
  let root ← try wordOf c part data catch e => throw (fail (toString e))
  flush c part
  let size ← c.size.get
  let header := "olean".toUTF8 ++ ⟨#[4, 1]⟩ ++ padded leanVersion 33 ++ padded githash 40 ++
    bytesLE (c.base + start) 8 ++ bytesLE (size - (start + 96)) 8 ++ bytesLE root.toNat 8
  write k 0 header
  -- No closures, and no libraries that they are in.
  write k (size - start) (bytesLE 0 8)
  c.size.set (size + 8)
  return c

end LeanMachine.Files
