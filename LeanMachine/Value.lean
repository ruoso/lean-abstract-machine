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

/-! Each of these reads a value of one kind, and traps on any other. -/

@[inline] def nat? : Val → Except CoreTrap Nat
  | .nat n => .ok n
  -- Lean represents both a small number and a constructor without fields as a
  -- tagged word, and casts between them.
  | .ctor n fs _ _ => if fs.isEmpty then .ok n else .error .notNat
  | .erased => .ok 0
  | _ => .error .notNat

@[inline] def int? : Val → Except CoreTrap Int
  | .int n => .ok n
  | _ => .error .notInt

@[inline] def uint? (ty : IntTy) : Val → Except CoreTrap UInt64
  | .uint ty' n => if ty' = ty then .ok n else .error .notUInt
  | _ => .error .notUInt

@[inline] def float? : Val → Except CoreTrap Float
  | .float b => .ok (.ofBits b)
  | _ => .error .notFloat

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
    | .ctor 0 #[] _ _ => .ok acc.toList
    | .ctor 1 #[v, vs] _ _ => go (acc.push v) vs
    | _ => .error .notCtor

end Val

def readBytes (b : ByteArray) (offset n : Nat) : Except CoreTrap UInt64 :=
  if offset + n ≤ b.size then
    .ok (n.fold (fun i _ r => r ||| ((b.get! (offset + i)).toUInt64 <<< (8 * i).toUInt64)) 0)
  else .error .fieldOutOfRange

end LeanMachine.Core
