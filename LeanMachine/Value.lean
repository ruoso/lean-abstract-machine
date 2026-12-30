import LeanMachine.Concurrent

/-!
# Values (spec section 2)
-/

namespace LeanMachine.Core

abbrev FnId := Nat

/-- The fixed-width integer types. `usize` is taken to have 64 bits. Signed
integers use the unsigned type of the same width, in two's complement. -/
inductive IntTy where
  | u8 | u16 | u32 | u64 | usize
  deriving Repr, DecidableEq, Inhabited

def IntTy.bits : IntTy → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 | .usize => 64

def IntTy.bytes : IntTy → Nat
  | .u8 => 1 | .u16 => 2 | .u32 => 4 | .u64 | .usize => 8

/-- Plain data: a value that names no reference, promise or task. Used as memo keys. -/
inductive Data where
  | nat (n : Nat)
  | int (n : Int)
  | uint (ty : IntTy) (n : UInt64)
  | float (bits : UInt64)
  | float32 (bits : UInt32)
  | ctor (tag : Nat) (fields : List Data) (scalars : List UInt8)
  | clo (fn : FnId) (args : List Data)
  | erased
  | str (s : String)
  | array (xs : List Data)
  | bytes (xs : List UInt8)
  deriving Repr

def Data.kind : Data → Nat
  | .nat _ => 0 | .int _ => 1 | .uint .. => 2 | .float _ => 3 | .float32 _ => 4 | .ctor .. => 5
  | .clo .. => 6 | .erased => 7 | .str _ => 8 | .array _ => 9 | .bytes _ => 10

-- Lean cannot derive this for a type nested in `List`.
mutual
def Data.decEq (a b : Data) : Decidable (a = b) :=
  if h : a.kind = b.kind then
    match a, b, h with
    | .nat a, .nat b, _ => decidable_of_iff (a = b) (by simp)
    | .int a, .int b, _ => decidable_of_iff (a = b) (by simp)
    | .uint a m, .uint b n, _ => decidable_of_iff (a = b ∧ m = n) (by simp)
    | .float a, .float b, _ => decidable_of_iff (a = b) (by simp)
    | .float32 a, .float32 b, _ => decidable_of_iff (a = b) (by simp)
    | .ctor a as s, .ctor b bs t, _ =>
      have := Data.decEqList as bs
      decidable_of_iff (a = b ∧ as = bs ∧ s = t) (by simp)
    | .clo a as, .clo b bs, _ =>
      have := Data.decEqList as bs
      decidable_of_iff (a = b ∧ as = bs) (by simp)
    | .erased, .erased, _ => isTrue rfl
    | .str a, .str b, _ => decidable_of_iff (a = b) (by simp)
    | .array as, .array bs, _ =>
      have := Data.decEqList as bs
      decidable_of_iff (as = bs) (by simp)
    | .bytes a, .bytes b, _ => decidable_of_iff (a = b) (by simp)
  else isFalse fun e => h (e ▸ rfl)

def Data.decEqList : (as bs : List Data) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Data.decEq a b
    have := Data.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end

instance : DecidableEq Data := Data.decEq

abbrev TaskId := LeanMachine.TaskId Data
abbrev PromiseId := LeanMachine.PromiseId Data

instance : Repr ByteArray := ⟨fun b _ => repr b.toList⟩

inductive Val where
  | nat (n : Nat)
  | int (n : Int)
  /-- A fixed-width value, already reduced to its width. -/
  | uint (ty : IntTy) (n : UInt64)
  | float (bits : UInt64)
  | float32 (bits : UInt32)
  /-- A constructor. `scalars` are the bytes of its unboxed fields. `id` is the
  allocation number behind its address, or 0 for none. -/
  | ctor (tag : Nat) (fields : Array Val) (scalars : ByteArray := .empty) (id : Nat := 0)
  /-- A function applied to fewer arguments than it takes. -/
  | clo (fn : FnId) (args : Array Val)
  /-- The `i`-th reference created by task `owner`. -/
  | ref (owner : TaskId) (i : Nat)
  | promise (p : PromiseId)
  | task (t : TaskId)
  /-- A Lean task or promise: the `i`-th cell of machine task `owner`. -/
  | cell (owner : TaskId) (i : Nat)
  /-- A suspended computation: the `i`-th thunk of machine task `owner`. -/
  | thunk (owner : TaskId) (i : Nat)
  /-- A type or proof removed by the compiler. -/
  | erased
  | str (s : String)
  | array (xs : Array Val)
  | bytes (xs : ByteArray)
  deriving Repr, Inhabited

namespace Val

def unit : Val := .ctor 0 #[]

/-- Equality up to allocation numbers. -/
partial def same : Val → Val → Bool
  | .nat a, .nat b => a == b
  | .int a, .int b => a == b
  | .uint s a, .uint t b => s == t && a == b
  | .float a, .float b => a == b
  | .float32 a, .float32 b => a == b
  | .ctor a as s _, .ctor b bs t _ => a == b && s.data == t.data && all as bs
  | .clo a as, .clo b bs => a == b && all as bs
  | .ref a i, .ref b j | .cell a i, .cell b j | .thunk a i, .thunk b j => a == b && i == j
  | .promise a, .promise b => a == b
  | .task a, .task b => a == b
  | .erased, .erased => true
  | .str a, .str b => a == b
  | .array a, .array b => all a b
  | .bytes a, .bytes b => a.data == b.data
  | _, _ => false
where
  all (as bs : Array Val) : Bool := as.size == bs.size && (as.zip bs).all fun (a, b) => same a b

instance : BEq Val := ⟨same⟩

/-- The value as plain data, if it is. Allocation numbers are dropped. -/
def toData? : Val → Option Data
  | .nat n => some (.nat n)
  | .int n => some (.int n)
  | .uint ty n => some (.uint ty n)
  | .float b => some (.float b)
  | .float32 b => some (.float32 b)
  | .ctor tag ⟨fs⟩ s _ => (fs.mapM toData?).map (.ctor tag · s.data.toList)
  | .clo fn ⟨args⟩ => (args.mapM toData?).map (.clo fn)
  | .erased => some .erased
  | .str s => some (.str s)
  | .array ⟨xs⟩ => (xs.mapM toData?).map .array
  | .bytes b => some (.bytes b.data.toList)
  | .ref .. | .promise _ | .task _ | .cell .. | .thunk .. => none

end Val

def Data.toVal : Data → Val
  | .nat n => .nat n
  | .int n => .int n
  | .uint ty n => .uint ty n
  | .float b => .float b
  | .float32 b => .float32 b
  | .ctor tag fs s => .ctor tag (fs.map Data.toVal).toArray ⟨s.toArray⟩
  | .clo fn args => .clo fn (args.map Data.toVal).toArray
  | .erased => .erased
  | .str s => .str s
  | .array xs => .array (xs.map Data.toVal).toArray
  | .bytes b => .bytes ⟨b.toArray⟩

inductive CoreTrap where
  | unboundVar | unknownFn | arityMismatch
  | notNat | notInt | notUInt | notFloat | notCtor | notClosure | notRef | notPromise
  | notAwaitable | notData | notArray | notString | notBytes | notThunk | notCell
  /-- A `u32` that is not a Unicode scalar value. -/
  | notChar
  | fieldOutOfRange | noAlternative | unreachable
  /-- A task used a reference, thunk or cell created by another task. -/
  | foreignRef
  | danglingRef
  | unknownJoin
  | primArity
  /-- An index or position out of range, where Lean relies on a proof that it isn't. -/
  | outOfRange
  /-- Every Lean task is waiting for another. -/
  | deadlock
  | missing (name : String)
  deriving Repr, BEq

def readBytes (b : ByteArray) (offset n : Nat) : Except CoreTrap UInt64 :=
  if offset + n ≤ b.size then
    .ok (n.fold (fun i _ r => r ||| ((b.get! (offset + i)).toUInt64 <<< (8 * i).toUInt64)) 0)
  else .error .fieldOutOfRange

namespace Val

/-- The low bits of `n`, as a value of the given type. -/
@[inline] def wrap (ty : IntTy) (n : UInt64) : Val :=
  match ty with
  | .u8 => .uint .u8 (n &&& 0xff)
  | .u16 => .uint .u16 (n &&& 0xffff)
  | .u32 => .uint .u32 (n &&& 0xffffffff)
  | .u64 => .uint .u64 n
  | .usize => .uint .usize n

/-- A fixed-width value, wrapping around. -/
def ofNat (ty : IntTy) (n : Nat) : Val := wrap ty (.ofNat n)

def char (c : Char) : Val := .uint .u32 c.toNat.toUInt64

/-- A comparison result: Lean represents `Bool` as a byte. -/
@[inline] def bool (b : Bool) : Val := .uint .u8 (if b then 1 else 0)

/-! Each of these reads a value of one kind, and traps on any other.

A file of compiled Lean data does not say what a tagged word is: a small number, a small
fixed-width value or a constructor without fields. It is loaded as a number, so the
readers of the other kinds accept numbers too. -/

@[inline] def nat? : Val → Except CoreTrap Nat
  | .nat n => .ok n
  -- Lean represents both a small number and a constructor without fields as a
  -- tagged word, and casts between them.
  | .ctor n fs _ _ => if fs.isEmpty then .ok n else .error .notNat
  | .erased => .ok 0
  | _ => .error .notNat

@[inline] def int? : Val → Except CoreTrap Int
  | .int n => .ok n
  -- Lean keeps a small integer in the low 32 bits of a tagged word, and a large natural
  -- number is the same object as the integer.
  | .nat n => .ok (if n < 2 ^ 63 then Int.bmod n (2 ^ 32) else n)
  | _ => .error .notInt

/-- A fixed-width value in the form of an ordinary object: a small one is a tagged word,
a 64-bit one is a constructor that has only those bytes. -/
def boxed? (ty : IntTy) : Val → Except CoreTrap UInt64
  | .nat n => if n < 2 ^ ty.bits then .ok (.ofNat n) else .error .notUInt
  | .ctor 0 fs s _ =>
    if fs.isEmpty ∧ s.size = 8 ∧ ty.bytes = 8 then readBytes s 0 8 else .error .notUInt
  | _ => .error .notUInt

@[inline] def uint? (ty : IntTy) : Val → Except CoreTrap UInt64
  | .uint ty' n => if ty' = ty then .ok n else .error .notUInt
  | v => boxed? ty v

@[inline] def float? : Val → Except CoreTrap Float
  | .float b => .ok (.ofBits b)
  | v => return .ofBits (← v.boxed? .u64)

@[inline] def float32? : Val → Except CoreTrap Float32
  | .float32 b => .ok (.ofBits b)
  | _ => .error .notFloat

def ofFloat (x : Float) : Val := .float x.toBits
def ofFloat32 (x : Float32) : Val := .float32 x.toBits

/-- An index, which is a `Nat` unless a fixed-width type is given. -/
@[inline] def index? : Option IntTy → Val → Except CoreTrap Nat
  | none, v => v.nat?
  | some ty, v => return (← v.uint? ty).toNat

@[inline] def pos? (v : Val) : Except CoreTrap String.Pos.Raw := return ⟨← v.nat?⟩

def char? (v : Val) : Except CoreTrap Char := do
  let n := (← v.uint? .u32).toNat
  if n.isValidChar then return Char.ofNat n else throw .notChar

@[inline] def str? : Val → Except CoreTrap String
  | .str s => .ok s
  | _ => .error .notString

@[inline] def array? : Val → Except CoreTrap (Array Val)
  | .array xs => .ok xs
  | _ => .error .notArray

@[inline] def bytes? : Val → Except CoreTrap ByteArray
  | .bytes xs => .ok xs
  | _ => .error .notBytes

def ofList (vs : List Val) : Val :=
  vs.foldr (fun v l => .ctor 1 #[v, l]) (.ctor 0 #[])

partial def list? (v : Val) : Except CoreTrap (List Val) :=
  go #[] v
where
  go (acc : Array Val) : Val → Except CoreTrap (List Val)
    | .ctor 0 #[] _ _ | .nat 0 => .ok acc.toList
    | .ctor 1 #[v, vs] _ _ => go (acc.push v) vs
    | _ => .error .notCtor

end Val

/-- The tag of the object that stands for a Lean promise: as in Lean's runtime, the largest an object
can have. Lean's constructors have smaller ones. -/
def promiseTag : Nat := 244

/-- The cell that a promise refers to. -/
def promiseResult : Val → Except CoreTrap Val
  | .ctor tag #[c] _ _ => if tag = promiseTag then .ok c else .error .notPromise
  | _ => .error .notPromise

/-! ## Scalar fields -/

/-- The position of a scalar field among the scalar bytes. -/
@[inline] def scalarAt (fields word offset : Nat) : Except CoreTrap Nat :=
  if fields ≤ word then .ok (8 * (word - fields) + offset) else .error .fieldOutOfRange

/-- Little endian. -/
def writeBytes (b : ByteArray) (offset n : Nat) (v : UInt64) : Except CoreTrap ByteArray :=
  if offset + n ≤ b.size then
    .ok (n.fold (fun i _ b => b.set! (offset + i) (v >>> (8 * i).toUInt64).toUInt8) b)
  else .error .fieldOutOfRange

def zeros (n : Nat) : ByteArray := n.fold (fun _ _ b => b.push 0) (.emptyWithCapacity n)

/-- Write a scalar field that is `width` bytes wide. -/
def writeScalar (b : ByteArray) (offset width : Nat) : Val → Except CoreTrap ByteArray
  | .uint ty n => if ty.bytes = width then writeBytes b offset width n else .error .notUInt
  | .float n => if width = 8 then writeBytes b offset 8 n else .error .notFloat
  | .float32 n => if width = 4 then writeBytes b offset 4 n.toUInt64 else .error .notFloat
  | .nat n => if n < 2 ^ (8 * width) then writeBytes b offset width (.ofNat n) else .error .notUInt
  | .ctor 0 ⟨[]⟩ s _ => do
    if s.size = 8 ∧ width = 8 then writeBytes b offset 8 (← readBytes s 0 8) else throw .notUInt
  | _ => .error .notUInt

end LeanMachine.Core
