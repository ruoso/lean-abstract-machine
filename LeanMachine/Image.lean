import LeanMachine.Load

/-!
# Writing programs to a file

An image has all that another implementation of the machine needs to run a program: its
functions, their names, and the input. `rust/src/image.rs` reads it.

Numbers are written seven bits at a time, lowest first. The top bit says that more follow.
-/

namespace LeanMachine.Image

open Lean
open LeanMachine.Core

structure Out where
  bytes : ByteArray := .empty
  /-- The allocation numbers of objects already written. -/
  seen : Std.HashSet Nat := {}

abbrev Put := StateM Out Unit

@[inline] def byte (b : UInt8) : Put := modify fun o => { o with bytes := o.bytes.push b }

partial def nat (n : Nat) : Put :=
  if n < 128 then byte n.toUInt8 else do byte (n % 128 + 128).toUInt8; nat (n / 128)

def raw (b : ByteArray) : Put := do
  nat b.size
  modify fun o => { o with bytes := o.bytes ++ b }

def str (s : String) : Put := raw s.toUTF8

@[inline] def all {α : Type} (xs : Array α) (f : α → Put) : Put := do
  nat xs.size
  xs.forM f

def ty (t : IntTy) : UInt8 := match t with | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3 | .usize => 4

/-- A reference, thunk, cell or task cannot be written: the input is plain data. -/
partial def val (v : Val) : Put :=
  match v with
  | .nat n => do byte 0; nat n
  | .int n => do byte 1; byte (if n < 0 then 1 else 0); nat n.natAbs
  | .uint t n => do byte 2; byte (ty t); nat n.toNat
  | .float b => do byte 3; nat b.toNat
  | .float32 b => do byte 4; nat b.toNat
  | .ctor tag fs s id => do
    if id != 0 && (← get).seen.contains id then byte 11; nat id
    else
      byte 5; nat tag; nat id
      all fs val
      raw s
      if id != 0 then modify fun o => { o with seen := o.seen.insert id }
  | .clo f args => do byte 6; nat f; all args val
  | .erased => byte 7
  | .str s => do byte 8; str s
  | .array xs => do byte 9; all xs val
  | .bytes b => do byte 10; raw b
  | .ref .. | .promise _ | .task _ | .cell .. | .thunk .. => panic! "not plain data"

def binOp : BinOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .pow => 5 | .gcd => 6
  | .land => 7 | .lor => 8 | .xor => 9 | .shl => 10 | .shr => 11

def cmp : Cmp → UInt8
  | .eq => 0 | .lt => 1 | .le => 2

def intOp : IntOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .tdiv => 3 | .tmod => 4 | .ediv => 5 | .emod => 6

def floatOp : FloatOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3

def optTy : Option IntTy → UInt8
  | none => 5 | some t => ty t

/-- An operation as three bytes: its number, and up to two parameters. -/
def prim : Prim → UInt8 × UInt8 × UInt8
  | .natBin o => (0, binOp o, 0) | .natCmp o => (1, cmp o, 0) | .natLog2 => (2, 0, 0)
  | .natPred => (3, 0, 0) | .natPowMod => (4, 0, 0)
  | .intBin o => (5, intOp o, 0) | .intCmp o => (6, cmp o, 0) | .intOfNat => (7, 0, 0)
  | .intNegSucc => (8, 0, 0) | .intNeg => (9, 0, 0) | .intNatAbs => (10, 0, 0)
  | .uintBin t o => (11, ty t, binOp o) | .uintCmp t o => (12, ty t, cmp o)
  | .uintNot t => (13, ty t, 0) | .uintNeg t => (14, ty t, 0) | .uintLog2 t => (15, ty t, 0)
  | .uintOfNat t => (16, ty t, 0) | .uintToNat t => (17, ty t, 0) | .uintCast s d => (18, ty s, ty d)
  | .sintBin t o => (19, ty t, binOp o) | .sintCmp t o => (20, ty t, cmp o)
  | .sintOfInt t => (21, ty t, 0) | .sintToInt t => (22, ty t, 0)
  | .floatBin o => (23, floatOp o, 0) | .floatCmp o => (24, cmp o, 0) | .floatNeg => (25, 0, 0)
  | .floatIsNaN => (26, 0, 0) | .floatIsInf => (27, 0, 0) | .floatOfBits => (28, 0, 0)
  | .floatToBits => (29, 0, 0) | .floatToString => (30, 0, 0) | .floatToU64 => (31, 0, 0)
  | .floatOfU64 => (32, 0, 0) | .floatRound => (33, 0, 0)
  | .float32Bin o => (34, floatOp o, 0) | .float32Neg => (35, 0, 0) | .float32OfBits => (36, 0, 0)
  | .float32ToBits => (37, 0, 0) | .float32OfU64 => (38, 0, 0)
  | .boolAnd => (39, 0, 0) | .boolOr => (40, 0, 0) | .mixHash => (41, 0, 0) | .mixHash32 => (42, 0, 0)
  | .last n => (43, n.toUInt8, 0) | .tag => (44, 0, 0)
  | .objField => (45, 0, 0) | .objSetField => (46, 0, 0) | .objSetTag => (47, 0, 0)
  | .objScalar => (48, 0, 0) | .objSetScalar => (49, 0, 0)
  | .promiseResult => (50, 0, 0) | .firstScalar => (51, 0, 0) | .nameEq => (52, 0, 0)
  | .exprEq b => (102, if b then 1 else 0, 0)
  | .strOfList => (53, 0, 0) | .strAppend => (54, 0, 0) | .strPush => (55, 0, 0)
  | .strLength => (56, 0, 0) | .strByteSize => (57, 0, 0) | .strEq => (58, 0, 0)
  | .strLt => (59, 0, 0) | .strCompare => (60, 0, 0) | .strHash => (61, 0, 0)
  | .strGet => (62, 0, 0) | .strGet? => (63, 0, 0) | .strNext => (64, 0, 0) | .strPrev => (65, 0, 0)
  | .strAtEnd => (66, 0, 0) | .strSet => (67, 0, 0) | .strExtract => (68, 0, 0)
  | .strIsValidPos => (69, 0, 0) | .strGetFast => (70, 0, 0) | .strNextFast => (71, 0, 0)
  | .strExtractFast => (72, 0, 0) | .strGetByte t => (73, optTy t, 0) | .strMemEq => (74, 0, 0)
  | .strOfUSize => (75, 0, 0) | .strToBytes => (76, 0, 0) | .strOfBytes => (77, 0, 0)
  | .arrOfList => (78, 0, 0) | .arrToList => (79, 0, 0) | .arrEmpty => (80, 0, 0)
  | .arrReplicate => (81, 0, 0) | .arrSize => (82, 0, 0) | .arrUSize => (83, 0, 0)
  | .arrPush => (84, 0, 0) | .arrPop => (85, 0, 0) | .arrSetD => (86, 0, 0) | .arrSwapD => (87, 0, 0)
  | .arrGet t => (88, optTy t, 0) | .arrSet t => (89, optTy t, 0) | .arrSwap => (90, 0, 0)
  | .bytesOfArray => (91, 0, 0) | .bytesEmpty => (92, 0, 0) | .bytesSize => (93, 0, 0)
  | .bytesPush => (94, 0, 0) | .bytesGet t => (95, optTy t, 0) | .bytesGetD => (96, 0, 0)
  | .bytesSetD => (97, 0, 0) | .bytesCopySlice => (98, 0, 0) | .bytesValid => (99, 0, 0)
  | .shape => (100, 0, 0) | .floatPow => (101, 0, 0)

def sys : Sys → UInt8
  | .mkRef => 0 | .getRef => 1 | .setRef => 2 | .takeRef => 3 | .swapRef => 4
  | .mkThunk => 5 | .thunkPure => 6 | .addr => 7
  | .threadSpawn => 8 | .threadPure => 9 | .threadMap => 10 | .threadBind => 11
  | .threadMapIO => 12 | .threadBindIO => 13 | .threadState => 14
  | .newCell => 15 | .resolveCell => 16 | .output => 17 | .panic => 18
  | .initializing => 19 | .endInit => 20 | .mkCtor => 21 | .writeFile => 22 | .askFile => 23
  | .findFunction => 24 | .instantiate => 25 | .leaves => 26 | .replaceLeaves => 27
  | .cacheFind => 28 | .cacheAdd => 29 | .isShared => 30

/-- The lowest bit says whether this is the last use. -/
def var (x : Var) : Put := nat (2 * x.i + if x.move then 1 else 0)
def vars (xs : Array Var) : Put := all xs var

def putPrim (p : Prim) : Put := do let (a, b, c) := prim p; byte a; byte b; byte c

def expr : Core.Expr → Put
  | .lit v => do byte 0; val v
  | .ctor tag xs s => do byte 1; nat tag; nat s; vars xs
  | .proj i x => do byte 2; nat i; var x
  | .getScalar t w o x => do byte 3; byte (ty t); nat w; nat o; var x
  | .getFloat w o x => do byte 4; nat w; nat o; var x
  | .prim p xs => do byte 5; putPrim p; vars xs
  | .arrGetD d xs i => do byte 6; var d; var xs; var i
  | .unbox t x => do byte 7; byte (ty t); var x
  | .fap f xs => do byte 8; nat f; vars xs
  | .pap f xs => do byte 9; nat f; vars xs
  | .ap x ys => do byte 10; var x; vars ys
  | .const f => do byte 11; nat f
  | .setConst f x => do byte 12; nat f; var x
  | .sys op xs => do byte 13; byte (sys op); vars xs
  | .force x => do byte 14; var x
  | .wait x => do byte 15; var x
  | .thread => byte 16
  -- Machine tasks: no Lean code uses them.
  | .spawn _ | .newPromise | .resolve .. | .await _ | .memo _ => byte 17

partial def body : Body → Put
  | .ret x => do byte 0; var x
  | .bind e b => do byte 1; expr e; body b
  | .drop x b => do byte 2; nat x; body b
  | .setField x i y b => do byte 3; nat x; nat i; var y; body b
  | .setScalar x w o n y b => do byte 4; nat x; nat w; nat o; nat n; var y; body b
  | .setTag x t b => do byte 5; nat x; nat t; body b
  | .join n jp b => do byte 6; nat n; body jp; body b
  | .jmp j ys => do byte 7; nat j; vars ys
  | .case x alts d => do
    byte 8; nat x
    all alts.toArray fun (t, b) => do nat t; body b
    match d with | none => byte 0 | some b => do byte 1; body b
  | .unreachable => byte 9
  | .missing s => do byte 10; str s

/-- A file to load: where it is, and what the program calls it. Files of one group refer to
each other, and to nothing else. -/
abbrev Group := Array (System.FilePath × String)

/-- The program, with the allocation numbers in `args` counted from the end of those in `files`.
If there are files, they are the argument after the text that the program gets. -/
def image (prog : Program) (names : Array Name) (start : FnId) (files : Array Group)
    (args : Array Val) (ids : Nat) (functions : ByteArray := .empty) : ByteArray :=
  let put : Put := do
    modify fun o => { o with bytes := o.bytes ++ "LEANMACHINE 1\n".toUTF8 }
    all prog fun f => nat f.arity
    prog.forM fun f => body f.body
    all names fun n => str n.toString
    nat start
    all files fun g => all g fun (p, n) => do str p.toString; str n
    nat ids
    raw functions
    all args val
  (put.run {}).2.bytes

/-! ## Test cases for the primitive operations

Each is run here, and the result written next to it, for the other implementation to compare. -/

def big : Nat := 2 ^ 200 + 2 ^ 130 + 12345678901234567890

def nats : Array Val :=
  #[0, 1, 2, 3, 7, 63, 64, 65, 255, 256, 1000, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1,
    2 ^ 64, 2 ^ 64 + 1, 2 ^ 128 - 1, 2 ^ 128, big, big * big + 17, 3 ^ 200].map .nat

def ints : Array Val :=
  #[0, 1, -1, 2, -2, 3, 7, -7, 100, 2 ^ 31, -(2 ^ 31), 2 ^ 63 - 1, 2 ^ 63, -(2 ^ 63), -(2 ^ 63) - 1,
    2 ^ 64, -(2 ^ 64), (big : Int), -(big : Int), -(3 : Int) ^ 170].map .int

def tys : Array IntTy := #[.u8, .u16, .u32, .u64, .usize]

def uints (t : IntTy) : Array Val :=
  #[0, 1, 2, 5, 7, 31, 64, 127, 128, 200, 255, 2 ^ 15, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1].map
    (.ofNat t ·)

def floats : Array Val :=
  #[0, -0.0, 1, -1.5, 2.5, 3.14159, 1e300, 1e-300, 123456789.987, 1.8446744073709552e19, 0/0, 1/0, -1/0].map
    (.ofFloat ·)

def float32s : Array Val := #[0, -0.0, 1, -1.5, 3.14159, 1e30, 0/0, 1/0].map (.ofFloat32 ·)

def strs : Array Val :=
  #["", "a", "ab", "b", "héllo", "日本語 text", "😀x😀", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaab", "z\x00y"].map .str

def arrays : Array Val := #[.array #[], .array #[.nat 1], .array #[.nat 1, .str "x", .erased, .nat 4]]

def byteArrays : Array Val :=
  #[.bytes .empty, .bytes ⟨#[1, 2, 3, 4, 5, 6, 7]⟩, .bytes "héé".toUTF8, .bytes ⟨#[0xc3]⟩, .bytes ⟨#[0xed, 0xa0, 0x80]⟩]

def chars : Array Val := #[0x41, 0x7f, 0x80, 0xe9, 0x65e5, 0x1f600, 0xd800, 0x110000].map (.uint .u32 ·)

def name (p : Val) (x : Val) (tag : Nat) (h : UInt8) (id : Nat) : Val :=
  .ctor tag #[p, x] ⟨#[h, 0, 0, 0, 0, 0, 0, 0]⟩ id

def objects : Array Val :=
  let a := name (.nat 0) (.str "a") 1 1 5
  #[.ctor 0 #[], .ctor 3 #[], .nat 0, .erased, a, name (.ctor 0 #[]) (.str "a") 1 1 6, name a (.str "b") 1 2 7,
    name a (.nat 3) 2 2 8, name a (.str "c") 1 2 9, .ctor 0 #[] ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩ 10,
    .ctor 1 #[.nat 5] ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩ 11,
    .ctor 2 ((Array.range 12).map .nat) ⟨#[9]⟩ 12, .ofList [.nat 1, .nat 2], .ofList [.uint .u32 65, .nat 0x65e5],
    .ctor promiseTag #[.erased] .empty 13]

/-- One value of each kind, to see that the others are refused. -/
def mixed : Array Val := nats.take 3 ++ ints.take 3 ++ tys.map (.ofNat · 2) ++ floats.take 2 ++ float32s.take 1 ++
  strs.take 3 ++ arrays ++ byteArrays.take 2 ++ objects

def pairs (xs ys : Array Val) : Array (Array Val) := xs.flatMap fun x => ys.map fun y => #[x, y]

def cases (_ : Unit) : Array (Prim × Array (Array Val)) := Id.run do
  let one (p : Prim) (xs : Array Val) := (p, (xs ++ mixed).map (#[·]))
  let two (p : Prim) (xs ys : Array Val) := (p, pairs xs ys ++ pairs mixed mixed)
  let mut out := #[]
  let binOps : Array BinOp := #[.add, .sub, .mul, .div, .mod, .pow, .gcd, .land, .lor, .xor, .shl, .shr]
  let cmps : Array Cmp := #[.eq, .lt, .le]
  let small := nats.take 11
  for o in binOps do
    out := out.push (two (.natBin o) nats (if o matches .pow | .shl | .shr then small else nats))
  for o in cmps do out := (out.push (two (.natCmp o) nats nats)).push (two (.intCmp o) ints ints)
  for p in [Prim.natLog2, .natPred, .intOfNat, .intNegSucc] do out := out.push (one p nats)
  out := out.push (.natPowMod, (pairs nats nats).flatMap fun xs => #[1, 7, 2 ^ 64, big].map (xs.push <| .nat ·))
  for o in [IntOp.add, .sub, .mul, .tdiv, .tmod, .ediv, .emod] do out := out.push (two (.intBin o) (ints ++ nats) ints)
  for p in [Prim.intNeg, .intNatAbs] do out := out.push (one p (ints ++ nats))
  for t in tys do
    let us := uints t
    for o in binOps do
      if o matches .pow | .gcd then out := out.push (.uintBin t o, pairs us (us.take 6))
      else out := (out.push (two (.uintBin t o) us us)).push (two (.sintBin t o) us us)
    for o in cmps do out := (out.push (two (.uintCmp t o) us us)).push (two (.sintCmp t o) us us)
    for p in [Prim.uintNot t, .uintNeg t, .uintLog2 t, .uintToNat t, .sintToInt t] do out := out.push (one p us)
    for d in tys do out := out.push (one (.uintCast t d) us)
    out := (out.push (one (.uintOfNat t) nats)).push (one (.sintOfInt t) ints)
  for o in [FloatOp.add, .sub, .mul, .div] do
    out := (out.push (two (.floatBin o) floats floats)).push (two (.float32Bin o) float32s float32s)
  out := out.push (two .floatPow floats floats)
  for o in cmps do out := out.push (two (.floatCmp o) floats floats)
  for p in [Prim.floatNeg, .floatIsNaN, .floatIsInf, .floatToBits, .floatToString, .floatToU64, .floatRound] do
    out := out.push (one p floats)
  let bits := uints .u64 ++ floats.map fun | .float b => .uint .u64 b | v => v
  for p in [Prim.floatOfBits, .floatOfU64, .float32OfU64] do out := out.push (one p bits)
  for p in [Prim.float32Neg, .float32ToBits] do out := out.push (one p float32s)
  out := out.push (one .float32OfBits (uints .u32 |>.push (.uint .u32 0x7fc12345)))
  for p in [Prim.boolAnd, .boolOr] do out := out.push (two p (uints .u8) (uints .u8))
  out := out.push (two .mixHash (uints .u64) (uints .u64))
  out := out.push (two .mixHash32 (uints .u32) (uints .u32))
  for p in [Prim.last 1, .tag, .promiseResult, .firstScalar, .strOfList, .arrOfList] do out := out.push (one p nats)
  for p in [Prim.last 2, .objField, .objSetTag, .nameEq] do out := out.push (two p objects (small.take 5))
  out := out.push (one .shape (nats ++ ints ++ uints .u8 ++ uints .u32 ++ uints .u64 ++ uints .usize ++ floats ++
    float32s ++ objects ++ strs ++ arrays ++ byteArrays ++ #[.erased, .ctor 3 #[], .ctor 0 #[] (.mk #[1, 2])]))
  out := out.push (.objSetField, (pairs objects small).map (·.push (.str "new")))
  let kinds := (Array.range 8).map Val.nat
  let at_ := (pairs kinds (small.take 4)).flatMap fun a => (small.take 5).map (a.push ·)
  out := out.push (.objScalar, objects.flatMap fun x => at_.map (#[x] ++ ·))
  let news : Array Val := #[.uint .u8 9, .uint .u32 70000, .uint .u64 (2 ^ 60), .float 7, .float32 8, .nat 300]
  out := out.push (.objSetScalar, objects.flatMap fun x => at_.flatMap fun a => news.map fun n => #[x] ++ a.push n)
  for p in [Prim.strLength, .strByteSize, .strHash, .strToBytes] do out := out.push (one p strs)
  for p in [Prim.strAppend, .strEq, .strLt, .strCompare] do out := out.push (two p strs strs)
  let poss := (Array.range 12).map Val.nat ++ #[.nat 40, .nat (2 ^ 63), .nat (2 ^ 64), .nat big]
  for p in [Prim.strGet, .strGet?, .strNext, .strPrev, .strAtEnd, .strIsValidPos, .strGetFast, .strNextFast, .strGetByte none] do
    out := out.push (two p strs poss)
  out := out.push (two (.strGetByte (some .usize)) strs (uints .usize))
  out := out.push (two .strPush strs chars)
  out := out.push (.strSet, (pairs strs poss).flatMap fun a => chars.map (a.push ·))
  for p in [Prim.strExtract, .strExtractFast] do out := out.push (p, (pairs strs poss).flatMap fun a => poss.map (a.push ·))
  let few := (Array.range 5).map Val.nat
  out := out.push (.strMemEq, (pairs strs strs).flatMap fun a => (pairs few few).flatMap fun b => few.map fun n => a ++ b.push n)
  out := out.push (one .strOfUSize (uints .usize))
  for p in [Prim.strOfBytes, .bytesSize, .bytesValid] do out := out.push (one p byteArrays)
  for p in [Prim.arrToList, .arrSize, .arrUSize, .arrPop, .bytesOfArray] do
    out := out.push (one p (arrays.push (.array #[.uint .u8 3, .nat 4])))
  for p in [Prim.arrEmpty, .bytesEmpty] do out := out.push (one p small)
  out := out.push (.arrReplicate, pairs few mixed)
  for p in [Prim.arrPush, .arrGet none] do out := out.push (two p arrays small)
  out := out.push (two (.arrGet (some .usize)) arrays (uints .usize))
  for p in [Prim.arrSetD, .arrSwapD, .arrSwap, .arrSet none] do
    out := out.push (p, (pairs arrays poss).flatMap fun a => few.map (a.push ·))
  out := out.push (.arrSet (some .usize), (pairs arrays (uints .usize)).map (·.push .erased))
  out := out.push (two .bytesPush byteArrays (uints .u8))
  for p in [Prim.bytesGet none, .bytesGetD] do out := out.push (two p byteArrays poss)
  out := out.push (two (.bytesGet (some .usize)) byteArrays (uints .usize))
  out := out.push (.bytesSetD, (pairs byteArrays poss).map (·.push (.uint .u8 77)))
  out := out.push (.bytesCopySlice, byteArrays.flatMap fun s => byteArrays.flatMap fun d =>
    -- Lean gives up entirely on a position that is not a tagged word.
    let poss := poss.filter fun | .nat n => n < 2 ^ 63 | _ => false
    (pairs few poss).flatMap fun a => poss.map fun n => #[s, a[0]!, d, a[1]!, n, .uint .u8 1])
  return out

/-- For each case the operation, the arguments, and the result or the trap. -/
def primCases (_ : Unit) : ByteArray × Nat := Id.run do
  let mut o : Out := {}
  let mut n := 0
  for (p, argss) in cases () do
    for args in argss do
      n := n + 1
      let put : Put := do
        byte 1
        putPrim p
        all args val
        match p.eval args with
        | .ok v => do
          byte 1
          -- An updated object keeps its number, so it must not be taken for the argument.
          modify fun o => { o with seen := {} }
          val v
        | .error e => do byte 0; str ((repr e).pretty.splitOn "." |>.getLast!)
      -- Objects are shared only within one case.
      o := (put.run { o with seen := {} }).2
  return (o.bytes.push 0, n)

end LeanMachine.Image
