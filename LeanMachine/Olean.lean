import Lean
import LeanMachine.Value

/-!
# Loading compiled Lean data

Reads `.olean` and `.ir` files into values of the machine. This runs outside the machine,
which gets the values as input. Such files hold plain data only: a file with a function,
reference, thunk or task in it is refused.

Also opens the files that a program can write, and carries out its writes.
-/

namespace LeanMachine.Olean

open Lean
open LeanMachine.Core (Val)

/-- The objects of one file, by position. -/
structure Region where
  base : Nat
  size : Nat
  /-- The value of the object at each multiple of eight bytes, if one starts there. -/
  objects : Array Val
  root : Val
  deriving Inhabited

/-- The bytes before the first object: the header, the size of the data and the root. -/
def dataStart : Nat := 104

@[inline] def word (b : ByteArray) (i : Nat) : UInt64 :=
  let at_ (k : Nat) : UInt64 := (b.get! (i + k)).toUInt64 <<< (8 * k).toUInt64
  at_ 0 ||| at_ 1 ||| at_ 2 ||| at_ 3 ||| at_ 4 ||| at_ 5 ||| at_ 6 ||| at_ 7

/-- The value that a word of the file refers to: a number, or an object of this file or
of one that it builds on. -/
def resolve (deps : Array Region) (base : Nat) (objects : Array Val) (w : UInt64) :
    Except String Val := do
  if w &&& 1 = 1 then return .nat (w >>> 1).toNat
  let a := w.toNat
  if base ≤ a then
    if let some v := objects[(a - base) / 8]? then return v
  for d in deps do
    if d.base ≤ a && a < d.base + d.size then
      if let some v := d.objects[(a - d.base) / 8]? then return v
  throw s!"reference to an unknown address {a}"

/-- Read a file that builds on `deps`. `ids` is the last allocation number in use. An object's
number follows from its place in the file, so that it can be known without reading what is before
it. Each file takes as many numbers as it has words. -/
def load (b : ByteArray) (deps : Array Region) (ids : Nat) : Except String (Region × Nat) := do
  if b.size < dataStart || b.extract 0 5 != "olean".toUTF8 then throw "not a compiled Lean file"
  if b.get! 5 != 4 then throw s!"unsupported file version {b.get! 5}"
  let base := (word b 80).toNat
  let stop := 96 + (word b 88).toNat
  if stop > b.size then throw "the file is too short"
  let mut objects : Array Val := .emptyWithCapacity (stop / 8)
  let mut p := dataStart
  while p < stop do
    -- The space of the previous object, and the header, hold no values.
    while objects.size < p / 8 do objects := objects.push .erased
    let header := word b p
    let size := ((header >>> 32) &&& 0xffff).toNat
    let other := ((header >>> 48) &&& 0xff).toNat
    let tag := (header >>> 56).toNat
    let (v, length) ← if tag ≤ 243 then
        if size < 8 + 8 * other || p + size > stop then throw s!"bad constructor at {p}"
        let mut fields := .emptyWithCapacity other
        for i in [0:other] do
          fields := fields.push (← resolve deps base objects (word b (p + 8 + 8 * i)))
        let scalars := if size = 8 + 8 * other then .empty else b.extract (p + 8 + 8 * other) (p + size)
        pure (Val.ctor tag fields scalars (ids + p / 8), size)
      else
        let n := (word b (p + 8)).toNat
        match tag with
        | 246 =>
          if p + 24 + 8 * n > stop then throw s!"bad array at {p}"
          let mut xs := .emptyWithCapacity n
          for i in [0:n] do xs := xs.push (← resolve deps base objects (word b (p + 24 + 8 * i)))
          pure (.array xs, 24 + 8 * n)
        | 248 =>
          if other != 1 then throw "arrays of floating-point numbers are not supported"
          if p + 24 + n > stop then throw s!"bad byte array at {p}"
          pure (.bytes (b.extract (p + 24) (p + 24 + n)), 24 + n)
        | 249 =>
          if n = 0 || p + 32 + n > stop then throw s!"bad string at {p}"
          let some s := String.fromUTF8? (b.extract (p + 32) (p + 31 + n)) | throw s!"bad string at {p}"
          pure (.str s, 32 + n)
        | 250 =>
          if b.get! 6 &&& 1 = 0 then throw "unsupported format of large numbers"
          -- The sign is that of the number of 64-bit digits.
          let digits := Int.bmod ((word b (p + 8)) >>> 32).toNat (2 ^ 32)
          let count := digits.natAbs
          if p + 24 + 8 * count > stop then throw s!"bad number at {p}"
          let mut m := 0
          for i in [0:count] do m := m ||| ((word b (p + 24 + 8 * i)).toNat <<< (64 * i))
          -- A small natural number is never stored like this, but an integer may be.
          let v : Val := if digits < 0 then .int (-m) else if m < 2 ^ 63 then .int m else .nat m
          pure (v, 24 + 8 * count)
        | _ => throw s!"an object of kind {tag}, which is not plain data"
    objects := objects.push v
    p := p + (length + 7) / 8 * 8
  let root ← resolve deps base objects (word b 96)
  return ({ base, size := b.size, objects, root }, ids + (b.size + 7) / 8)

/-- What compiled files a module has, besides the first. A file builds on those before it. -/
def groups : List (List String) := [["olean", "olean.server", "olean.private"], ["ir.sig", "ir"]]

/-- All modules that the given ones need, themselves included. -/
partial def closure (imports : Array Name) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := imports
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    out := out.push m
    let (data, _) ← readModuleData (← findOLean m)
    for i in data.imports do todo := todo.push i.module
    -- Imports that only the module itself sees.
    let priv := (← findOLean m).addExtension "private"
    if ← priv.pathExists then
      let parts ← readModuleDataParts #[← findOLean m, (← findOLean m).addExtension "server", priv]
      for (d, _) in parts do for i in d.imports do todo := todo.push i.module
  return out

/-- The files of these modules, as the array that `Files.install` expects. -/
def files (modules : Array Name) (ids : Nat) : IO (Array Val × Nat) := do
  let mut out := #[]
  let mut ids := ids
  for m in modules do
    let path ← findOLean m
    for group in groups do
      let mut deps := #[]
      for ext in group do
        let f := path.withExtension ext
        if !(← f.pathExists) then continue
        match load (← IO.FS.readBinFile f) deps ids with
        | .error e => throw (.userError s!"{f}: {e}")
        | .ok (r, ids') =>
          ids := ids'
          deps := deps.push r
          out := out.push (.ctor 0 #[.str (modToFilePath "lib" m ext).toString, .nat r.size, r.root])
  return (out, ids)

/-- The same files, unread: for each group where they are, and what the program calls them. -/
def paths (modules : Array Name) : IO (Array (Array (System.FilePath × String))) := do
  let mut out := #[]
  for m in modules do
    let path ← findOLean m
    for group in groups do
      let mut files := #[]
      for ext in group do
        let f := path.withExtension ext
        if ← f.pathExists then files := files.push (f, (modToFilePath "lib" m ext).toString)
      out := out.push files
  return out

/-- What the program calls the files of a compiled module, which Lean writes for `out.olean`.
The same as `OLEAN_PARTS` in `rust/src/lib.rs`. -/
def oleanParts : Array String := #["out.olean", "out.olean.server", "out.olean.private", "out.ir.sig", "out.ir"]

/-- The files that a program can write, opened by the host before the run. Those that it never
writes are removed at the end. Lean's handles cannot seek, so a write before the end of what is
written already waits until then, when the file is read back once to put it in. -/
structure Outputs where
  files : Array (System.FilePath × IO.FS.Handle) := #[]
  sizes : Array Nat := #[]
  later : Array (Array (Nat × ByteArray)) := #[]
  written : Array Bool := #[]

/-- The files that the options `--olean=PATH`, `--ilean=PATH`, `--c=PATH` and `--export=PATH`
name, by the names that the program knows them by, as in `rust/src/lib.rs`. With `--olean`, also
the other files that Lean writes with a compiled module. -/
def outputFiles (options : List String) : Except String (Array (String × System.FilePath)) := do
  let mut out := #[]
  for a in options do
    if let some path := a.dropPrefix? "--olean=" then
      let some stem := path.toString.dropSuffix? ".olean" | throw s!"{path}: not the name of an .olean file"
      for name in oleanParts do out := out.push (name, ⟨stem.toString ++ (name.drop 3).toString⟩)
  for (option, name) in [("--ilean=", "out.ilean"), ("--c=", "out.c"), ("--export=", "out.export")] do
    for a in options do
      if let some path := a.dropPrefix? option then out := out.push (name, ⟨path.toString⟩)
  return out

/-- Open these files, to be written. -/
def Outputs.open (files : Array (String × System.FilePath)) : IO Outputs := do
  let mut out : Outputs := {}
  for (_, p) in files do
    out := { files := out.files.push (p, ← IO.FS.Handle.mk p .write), sizes := out.sizes.push 0,
             later := out.later.push #[], written := out.written.push false }
  return out

/-- Write `b` at position `pos` of file `k`. -/
partial def Outputs.write (o : Outputs) (k pos : Nat) (b : ByteArray) : IO Outputs := do
  let some (_, h) := o.files[k]? | throw (.userError s!"no output file {k}")
  let size := o.sizes[k]!
  let o := { o with written := o.written.set! k true }
  if pos < size then
    -- What goes before the end waits, and the rest goes on.
    let o := { o with later := o.later.modify k (·.push (pos, b.extract 0 (size - pos))) }
    if pos + b.size ≤ size then return o
    o.write k size (b.extract (size - pos) b.size)
  else
    if pos > size then h.write ⟨.replicate (pos - size) 0⟩
    h.write b
    return { o with sizes := o.sizes.set! k (pos + b.size) }

/-- Remove the files that were not written, or all if the program did not succeed. -/
def Outputs.finish (o : Outputs) (success : Bool) : IO Unit := do
  for (path, h) in o.files, w in o.written, later in o.later do
    h.flush
    if !w || !success then IO.FS.removeFile path
    else if !later.isEmpty then
      let mut bytes ← IO.FS.readBinFile path
      for (pos, b) in later do bytes := b.copySlice 0 bytes pos b.size
      IO.FS.writeBinFile path bytes

end LeanMachine.Olean
