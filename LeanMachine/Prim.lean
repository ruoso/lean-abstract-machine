import LeanMachine.Value

/-!
# Operations on plain values (spec section 5)

Each is defined by the Lean function it implements. None touches a task's state.
-/

namespace LeanMachine.Core

inductive BinOp where
  | add | sub | mul | div | mod | pow | gcd | land | lor | xor | shl | shr
  deriving Repr, BEq

inductive Cmp where
  | eq | lt | le
  deriving Repr, BEq

/-- Division on `Int`: rounding towards zero, or with a remainder that is never negative. -/
inductive IntOp where
  | add | sub | mul | tdiv | tmod | ediv | emod
  deriving Repr, BEq

inductive FloatOp where
  | add | sub | mul | div
  deriving Repr, BEq

inductive Prim where
  | natBin (op : BinOp) | natCmp (op : Cmp) | natLog2 | natPred | natPowMod
  | intBin (op : IntOp) | intCmp (op : Cmp) | intOfNat | intNegSucc | intNeg | intNatAbs
  | uintBin (ty : IntTy) (op : BinOp) | uintCmp (ty : IntTy) (op : Cmp)
  | uintNot (ty : IntTy) | uintNeg (ty : IntTy) | uintLog2 (ty : IntTy)
  | uintOfNat (ty : IntTy) | uintToNat (ty : IntTy)
  /-- Convert between widths, dropping the high bits if need be. -/
  | uintCast (src dst : IntTy)
  /-- Where signed integers differ from unsigned ones. `shr` copies the sign bit. -/
  | sintBin (ty : IntTy) (op : BinOp) | sintCmp (ty : IntTy) (op : Cmp)
  | sintOfInt (ty : IntTy) | sintToInt (ty : IntTy)
  | floatBin (op : FloatOp) | floatCmp (op : Cmp) | floatNeg | floatIsNaN | floatIsInf
  | floatOfBits | floatToBits | floatToString | floatToU64 | floatOfU64 | floatRound | floatPow
  | float32Bin (op : FloatOp) | float32Neg | float32OfBits | float32ToBits | float32OfU64
  | boolAnd | boolOr
  | mixHash | mixHash32
  /-- Return the last argument: for operations that only matter to Lean's runtime. -/
  | last (arity : Nat)
  /-- The tag of a constructor. -/
  | tag
  /-- Read and replace parts of a constructor at positions that are only known at run time.
  Scalars are given by kind (`scalarKind?`), word and offset, as in `Expr.getScalar`. -/
  | objField | objSetField | objSetTag | objScalar | objSetScalar
  /-- The task that has the result of a promise. -/
  | promiseResult
  /-- The first scalar field of a constructor, when it is 64 bits wide. -/
  | firstScalar
  /-- Equality of hierarchical names, which are lists of strings and numbers. -/
  | nameEq
  /-- Equality of Lean's expressions, as `Expr.eqv` computes it, or with `binders` as `Expr.equal`
  does, which also compares the names and kinds of binders: `1` if they are equal, `0` if not, and
  `2` if it cannot tell, when their metadata differ or a value is not an expression. Lean's code
  then decides (`LeanMachine.Support.exprEqvFast`). See `exprEq`. -/
  | exprEq (binders : Bool)
  | strOfList | strAppend | strPush | strLength | strByteSize | strEq | strLt | strCompare | strHash
  | strGet | strGet? | strNext | strPrev | strAtEnd | strSet | strExtract | strIsValidPos
  /-- The variants that Lean calls only with a proof that the position is in range. -/
  | strGetFast | strNextFast | strExtractFast | strGetByte (ty : Option IntTy)
  /-- Whether two ranges of bytes are equal. -/
  | strMemEq
  | strOfUSize | strToBytes
  /-- Given bytes that Lean has a proof are valid UTF-8. -/
  | strOfBytes
  | arrOfList | arrToList | arrEmpty | arrReplicate | arrSize | arrUSize | arrPush | arrPop
  /-- Write and swap, doing nothing if an index is out of range. -/
  | arrSetD | arrSwapD
  /-- The variants that Lean calls only with a proof that the index is in range. -/
  | arrGet (ty : Option IntTy) | arrSet (ty : Option IntTy) | arrSwap
  | bytesOfArray | bytesEmpty | bytesSize | bytesPush | bytesGet (ty : Option IntTy) | bytesGetD
  | bytesSetD | bytesCopySlice | bytesValid
  /-- How Lean's runtime would store a value (`shapeOf`), for writing compiled files. -/
  | shape
  deriving Repr, BEq

@[inline] def BinOp.eval (op : BinOp) (a b : Nat) : Nat :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b | .mod => a % b
  | .pow => a ^ b | .gcd => a.gcd b | .land => a &&& b | .lor => a ||| b | .xor => a ^^^ b
  | .shl => a <<< b | .shr => a >>> b

/-- The low bits are right for every width; the caller drops the others. -/
@[inline] def BinOp.evalUInt (bits : UInt64) (op : BinOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b | .mod => a % b
  | .land => a &&& b | .lor => a ||| b | .xor => a ^^^ b
  | .shl => a <<< (b % bits) | .shr => a >>> (b % bits)
  | .pow | .gcd => .ofNat (op.eval a.toNat b.toNat)

@[inline] def Cmp.eval [LT α] [LE α] [DecidableEq α] [DecidableLT α] [DecidableLE α]
    (op : Cmp) (a b : α) : Bool :=
  match op with
  | .eq => a = b | .lt => a < b | .le => a ≤ b

def IntOp.eval : IntOp → Int → Int → Int
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)
  | .tdiv => Int.tdiv | .tmod => Int.tmod | .ediv => Int.ediv | .emod => Int.emod

def FloatOp.eval : FloatOp → Float → Float → Float
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·)

def FloatOp.eval32 : FloatOp → Float32 → Float32 → Float32
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·)

/-- A two's complement number. -/
def signed (ty : IntTy) (n : UInt64) : Int := Int.bmod n.toNat (2 ^ ty.bits)

def ofSigned (ty : IntTy) (n : Int) : Val := .ofNat ty (n.emod (2 ^ ty.bits)).toNat

def sintBinEval (ty : IntTy) (op : BinOp) (a b : UInt64) : Val :=
  let x := signed ty a; let y := signed ty b
  match op with
  | .div => ofSigned ty (x.tdiv y)
  | .mod => ofSigned ty (x.tmod y)
  | .shr => ofSigned ty (x >>> (y.emod ty.bits).toNat)
  | _ => .wrap ty (op.evalUInt (.ofNat ty.bits) a b)

/-- Names are `anonymous`, `str prefix s` or `num prefix n`. The scalar field is a hash. -/
partial def nameEq (a b : Val) : Except CoreTrap Bool :=
  match a, b with
  | .nat 0, .nat 0 => return true
  | .nat 0, .ctor t _ _ _ | .ctor t _ _ _, .nat 0 => return t == 0
  | .ctor s ps h i, .ctor t qs k j =>
    if i == j && i != 0 then return true
    else if s != t || h.data != k.data then return false
    else match ps, qs with
      | #[], #[] => return true
      | #[p, .str x], #[q, .str y] => if x == y then nameEq p q else return false
      | #[p, .nat x], #[q, .nat y] => if x == y then nameEq p q else return false
      | _, _ => throw .notCtor
  | _, _ => throw .notCtor

/-! ### Expressions

What `exprEq` compares, in the layout of Lean's runtime: each constructor of `Expr` and of `Level`
but `Level.zero`, which is a scalar, has the cached `data` of the term in its first 8 bytes of scalars, which include its hash; binders
have their kind in the next byte, and `letE` whether it is dependent. Single-field structures such as
`FVarId` may be the name itself or a constructor around it. Anything else makes the answer `none`. -/

/-- A constructor: its tag, scalars, fields and allocation number. -/
def ctorView? : Val → Option (Nat × ByteArray × Array Val × Nat)
  | .ctor t fs s i => some (t, s, fs, i)
  | _ => none

def unwrapName : Val → Val
  | v@(.ctor 0 #[n] s _) => if s.size == 0 then n else v
  | v => v

def natValEq : Val → Val → Option Bool
  | .nat x, .nat y => some (x == y)
  | _, _ => none

def isNil : Val → Bool
  | .nat 0 => true
  | .ctor 0 #[] _ _ => true
  | _ => false

/-- The same first 8 bytes, or `none` if there are fewer. -/
def sameData (s t : ByteArray) : Option Bool :=
  if s.size < 8 || t.size < 8 then none
  else some ((List.range 8).all fun k => s.get! k == t.get! k)

def byteAt? (s : ByteArray) (k : Nat) : Option UInt8 := if k < s.size then some (s.get! k) else none

def andThen (x : Option Bool) (y : Unit → Option Bool) : Option Bool :=
  match x with
  | some true => y ()
  | r => r

/-- `Level.zero` is a scalar in Lean's runtime, which computes its data when asked; here it may also
be a constructor without fields. It is the only level with tag 0. -/
def levelZero : Val → Bool
  | .nat 0 => true
  | .ctor 0 #[] _ _ => true
  | _ => false

partial def levelEqView (a b : Val) : Option Bool := do
  match levelZero a, levelZero b with
  | true, true => return true
  | true, false | false, true => return false
  | _, _ => pure ()
  let (s, hs, ps, i) ← ctorView? a
  let (t, ht, qs, j) ← ctorView? b
  if i == j && i != 0 then return true
  if !(← sameData hs ht) || s != t then return false
  match s, ps, qs with
  | 0, #[], #[] => return true
  | 1, #[x], #[y] => levelEqView x y
  | 2, #[x, x'], #[y, y'] | 3, #[x, x'], #[y, y'] => andThen (levelEqView x y) fun _ => levelEqView x' y'
  | 4, #[x], #[y] | 5, #[x], #[y] => (nameEq (unwrapName x) (unwrapName y)).toOption
  | _, _, _ => none

partial def levelsEqView (a b : Val) : Option Bool :=
  if isNil a && isNil b then some true
  else if isNil a || isNil b then some false
  else match a, b with
    | .ctor 1 #[x, xs] _ _, .ctor 1 #[y, ys] _ _ => andThen (levelEqView x y) fun _ => levelsEqView xs ys
    | _, _ => none

def literalEq (a b : Val) : Option Bool :=
  match a, b with
  | .ctor 0 #[x] _ _, .ctor 0 #[y] _ _ => natValEq x y
  | .ctor 1 #[.str x] _ _, .ctor 1 #[.str y] _ _ => some (x == y)
  | .ctor s _ _ _, .ctor t _ _ _ => if s != t then some false else none
  | _, _ => none

/-- `DataValue`'s `==`, for strings, booleans, names and numbers. -/
def dataValueEq (a b : Val) : Option Bool := do
  let (s, hs, ps, _) ← ctorView? a
  let (t, ht, qs, _) ← ctorView? b
  if s != t then return false
  match s, ps, qs with
  | 0, #[.str x], #[.str y] => return x == y
  | 1, #[], #[] => return byteAt? hs 0 == byteAt? ht 0
  | 2, #[x], #[y] => (nameEq x y).toOption
  | 3, #[x], #[y] => natValEq x y
  | _, _, _ => none

/-- The entries of two `KVMap`s, lists of pairs of a name and a value, the same in order, as
`expr_eq_fn.cpp` compares them. `known` is whether all values compared so far could be. -/
partial def kvMapEq (a b : Val) (known : Bool := true) : Option Bool :=
  match isNil a, isNil b with
  | true, true => if known then some true else none
  | true, false | false, true => some false
  | false, false => match a, b with
    | .ctor 1 #[.ctor 0 #[k, v] _ _, xs] _ _, .ctor 1 #[.ctor 0 #[k', v'] _ _, ys] _ _ =>
      match (nameEq k k').toOption, dataValueEq v v' with
      | none, _ => none
      | some false, _ | _, some false => some false
      | some true, r => kvMapEq xs ys (known && r.isSome)
    | _, _ => none

partial def exprEq (binders : Bool) (a b : Val) : Option Bool := do
  let (s, hs, ps, i) ← ctorView? a
  let (t, ht, qs, j) ← ctorView? b
  if i == j && i != 0 then return true
  if !(← sameData hs ht) || s != t then return false
  let go := exprEq binders
  let name (x y : Val) : Option Bool := (nameEq (unwrapName x) (unwrapName y)).toOption
  match s, ps, qs with
  | 0, #[x], #[y] => natValEq x y
  | 1, #[x], #[y] | 2, #[x], #[y] => name x y
  | 3, #[x], #[y] => levelEqView x y
  | 4, #[n, us], #[m, vs] => andThen (name n m) fun _ => levelsEqView us vs
  | 5, #[f, x], #[g, y] => andThen (go x y) fun _ => go f g
  | 6, #[n, d, e], #[n', d', e'] | 7, #[n, d, e], #[n', d', e'] =>
    let names := if binders then andThen (name n n') fun _ => some (byteAt? hs 8 == byteAt? ht 8)
      else some true
    andThen names fun _ => andThen (go d d') fun _ => go e e'
  | 8, #[n, ty, v, e], #[n', ty', v', e'] =>
    let names := if binders then name n n' else some true
    andThen (some (byteAt? hs 8 == byteAt? ht 8)) fun _ => andThen names fun _ =>
      andThen (go ty ty') fun _ => andThen (go v v') fun _ => go e e'
  | 9, #[x], #[y] => literalEq x y
  | 10, #[m, e], #[m', e'] =>
    andThen (go e e') fun _ =>
      match m, m' with
      | .ctor _ _ _ k, .ctor _ _ _ k' => if k == k' && k != 0 then some true else kvMapEq m m'
      | _, _ => kvMapEq m m'
  | 11, #[n, x, e], #[n', y, e'] => andThen (name n n') fun _ => andThen (natValEq x y) fun _ => go e e'
  | _, _, _ => none

def ordering (o : Ordering) : Val :=
  .uint .u8 (match o with | .lt => 0 | .eq => 1 | .gt => 2)

/-- The kinds of scalar fields, by number: a width, or what else it is. -/
def scalarKind? (v : Val) : Except CoreTrap (IntTy ⊕ Bool) := do
  match ← v.nat? with
  | 0 => return .inl .u8 | 1 => return .inl .u16 | 2 => return .inl .u32
  | 3 => return .inl .u64 | 4 => return .inl .usize
  | 5 => return .inr true | 6 => return .inr false
  | _ => throw .outOfRange

def scalarWidth : IntTy ⊕ Bool → Nat
  | .inl ty => ty.bytes | .inr true => 8 | .inr false => 4

def sliceEq (a b : String) (i j n : Nat) : Bool := Id.run do
  let a := a.toUTF8; let b := b.toUTF8
  for k in [0:n] do
    if a[i + k]? != b[j + k]? then return false
  return true

/-- The bytes of a number, least significant first. -/
def bytesLE (n : Nat) (count : Nat) : ByteArray :=
  ⟨(Array.range count).map fun i => (n >>> (8 * i)).toUInt8⟩

/-- How Lean's runtime would store a value, as a value of `LeanMachine.Support.Shape`:
* `box w`: the word `w` stands for the value itself, with no object;
* `ctor tag fields scalars`;
* `array xs`, `bytes b`, `str s`;
* `nat n`, `neg n`: a number too large for a word, and the size of a negative one;
* `other kind`: something that is not plain data.

A small number takes a word, and so does a constructor without fields or scalars. A boxed
number of 64 bits is an object with scalars only, and so is a float. -/
def shapeOf : Val → Val
  | .nat n => if n < 2 ^ 63 then box n else .ctor 5 #[.nat n]
  | .int n =>
    -- On 64-bit platforms, Lean boxes the 32 bits of a small integer as an unsigned number.
    if -2 ^ 31 ≤ n ∧ n < 2 ^ 31 then box (n % 2 ^ 32).toNat
    else if n ≥ 0 then .ctor 5 #[.nat n.toNat] else .ctor 6 #[.nat n.natAbs]
  | .uint .u64 n | .uint .usize n | .float n => scalars (bytesLE n.toNat 8)
  | .uint _ n => box n.toNat
  | .float32 n => scalars (bytesLE n.toNat 4)
  | .ctor t fs s _ => if fs.isEmpty && s.size = 0 then box t else .ctor 1 #[.nat t, .array fs, .bytes s]
  | .erased => box 0
  | .array xs => .ctor 2 #[.array xs]
  | .bytes b => .ctor 3 #[.bytes b]
  | .str s => .ctor 4 #[.str s]
  | .clo .. => other "a closure"
  | .ref .. => other "a reference"
  | .promise _ | .cell .. => other "a task or promise"
  | .task _ => other "a machine task"
  | .thunk .. => other "a thunk"
where
  box (n : Nat) : Val := .ctor 0 #[.nat (2 * n % 2 ^ 64 + 1)]
  scalars (b : ByteArray) : Val := .ctor 1 #[.nat 0, .array #[], .bytes b]
  other (kind : String) : Val := .ctor 7 #[.str kind]

namespace Prim

def eval1 (p : Prim) (x : Val) : Except CoreTrap Val :=
  match p with
  | .natLog2 => return .nat (← x.nat?).log2
  | .natPred => return .nat (← x.nat?).pred
  | .intOfNat => return .int (← x.nat?)
  | .intNegSucc => return .int (.negSucc (← x.nat?))
  | .intNeg => return .int (-(← x.int?))
  | .intNatAbs => return .nat (← x.int?).natAbs
  | .uintNot ty => return .wrap ty (~~~(← x.uint? ty))
  | .uintNeg ty => return .wrap ty (0 - (← x.uint? ty))
  | .uintLog2 ty => return .wrap ty (← x.uint? ty).log2
  | .uintOfNat ty => return .ofNat ty (← x.nat?)
  | .uintToNat ty => return .nat (← x.uint? ty).toNat
  | .uintCast src dst => return .wrap dst (← x.uint? src)
  | .sintOfInt ty => return ofSigned ty (← x.int?)
  | .sintToInt ty => return .int (signed ty (← x.uint? ty))
  | .floatNeg => return .ofFloat (-(← x.float?))
  | .floatIsNaN => return .bool (← x.float?).isNaN
  | .floatIsInf => return .bool (← x.float?).isInf
  | .floatOfBits => return .ofFloat (.ofBits (← x.uint? .u64))
  | .floatToBits => return .uint .u64 (← x.float?).toBits
  | .floatToString => return .str (← x.float?).toString
  | .floatToU64 => return .uint .u64 (← x.float?).toUInt64
  | .floatOfU64 => return .ofFloat (← x.uint? .u64).toFloat
  | .floatRound => return .ofFloat (← x.float?).round
  | .float32Neg => return .ofFloat32 (-(← x.float32?))
  | .float32OfBits => return .ofFloat32 (.ofBits (← x.uint? .u32).toUInt32)
  | .float32ToBits => return .uint .u32 (← x.float32?).toBits.toUInt64
  | .float32OfU64 => return .ofFloat32 (← x.uint? .u64).toFloat32
  | .last 1 => return x
  | .tag => do
    match x with
    | .ctor t _ _ _ => return .nat t
    | .uint _ n => return .nat n.toNat
    | .nat n => return .nat n
    | _ => throw .notCtor
  | .promiseResult => Core.promiseResult x
  | .shape => return shapeOf x
  | .firstScalar => do
    let .ctor _ _ s _ := x | throw .notCtor
    return .uint .u64 (← readBytes s 0 8)
  | .strOfList => return .str (.ofList (← (← x.list?).mapM Val.char?))
  | .strLength => return .nat (← x.str?).length
  | .strByteSize => return .nat (← x.str?).utf8ByteSize
  | .strHash => return .uint .u64 (← x.str?).hash
  | .strOfUSize => return .str (Nat.repr (← x.uint? .usize).toNat)
  | .strToBytes => return .bytes (← x.str?).toUTF8
  | .strOfBytes => do
    match String.fromUTF8? (← x.bytes?) with
    | some s => return .str s
    | none => throw .outOfRange
  | .arrOfList => return .array (← x.list?).toArray
  | .arrToList => return .ofList (← x.array?).toList
  -- The argument is only a hint of how large the array will get.
  | .arrEmpty => do let _ ← x.nat?; return .array #[]
  | .arrSize => return .nat (← x.array?).size
  | .arrUSize => return .ofNat .usize (← x.array?).size
  | .arrPop => return .array (← x.array?).pop
  | .bytesOfArray => return .bytes ⟨← (← x.array?).mapM fun v => return (← v.uint? .u8).toUInt8⟩
  | .bytesEmpty => do let _ ← x.nat?; return .bytes .empty
  | .bytesSize => return .nat (← x.bytes?).size
  | .bytesValid => return .bool (← x.bytes?).validateUTF8
  | _ => throw .primArity

def eval2 (p : Prim) (x y : Val) : Except CoreTrap Val :=
  match p with
  | .natBin op => return .nat (op.eval (← x.nat?) (← y.nat?))
  | .natCmp op => return .bool (op.eval (← x.nat?) (← y.nat?))
  | .uintBin ty op => return .wrap ty (op.evalUInt (.ofNat ty.bits) (← x.uint? ty) (← y.uint? ty))
  | .uintCmp ty op => return .bool (op.eval (← x.uint? ty) (← y.uint? ty))
  | .intBin op => return .int (op.eval (← x.int?) (← y.int?))
  | .intCmp op => return .bool (op.eval (← x.int?) (← y.int?))
  | .sintBin ty op => return sintBinEval ty op (← x.uint? ty) (← y.uint? ty)
  | .sintCmp ty op => return .bool (op.eval (signed ty (← x.uint? ty)) (signed ty (← y.uint? ty)))
  | .floatBin op => return .ofFloat (op.eval (← x.float?) (← y.float?))
  | .floatPow => return .ofFloat ((← x.float?).pow (← y.float?))
  | .floatCmp op => do
    let x ← x.float?; let y ← y.float?
    return .bool (match op with | .eq => x == y | .lt => x < y | .le => x ≤ y)
  | .float32Bin op => return .ofFloat32 (op.eval32 (← x.float32?) (← y.float32?))
  | .boolAnd => return .bool ((← x.uint? .u8) != 0 && (← y.uint? .u8) != 0)
  | .boolOr => return .bool ((← x.uint? .u8) != 0 || (← y.uint? .u8) != 0)
  | .mixHash => return .uint .u64 (_root_.mixHash (← x.uint? .u64) (← y.uint? .u64))
  | .mixHash32 =>
    return .uint .u32 (_root_.mixHash32 (← x.uint? .u32).toUInt32 (← y.uint? .u32).toUInt32).toUInt64
  | .last 2 => return y
  | .nameEq => return .bool (← Core.nameEq x y)
  | .exprEq binders => return .uint .u8 (match Core.exprEq binders x y with | some true => 1 | some false => 0 | none => 2)
  | .strAppend => return .str ((← x.str?) ++ (← y.str?))
  | .strPush => return .str ((← x.str?).push (← y.char?))
  | .strEq => return .bool ((← x.str?) == (← y.str?))
  | .objField => do
    let .ctor _ fs _ _ := x | throw .notCtor
    let i ← y.nat?
    if h : i < fs.size then return fs[i] else throw .fieldOutOfRange
  | .objSetTag => do
    let .ctor _ fs s id := x | throw .notCtor
    return .ctor (← y.nat?) fs s id
  | .strLt => return .bool (decide ((← x.str?) < (← y.str?)))
  | .strCompare => return ordering (compare (← x.str?) (← y.str?))
  | .strGet => return .char ((← y.pos?).get (← x.str?))
  | .strGet? =>
    return match (← y.pos?).get? (← x.str?) with
      | none => .ctor 0 #[]
      | some c => .ctor 1 #[.char c]
  | .strNext => return .nat ((← y.pos?).next (← x.str?)).byteIdx
  | .strPrev => return .nat ((← y.pos?).prev (← x.str?)).byteIdx
  | .strAtEnd => return .bool ((← y.pos?).atEnd (← x.str?))
  | .strIsValidPos => return .bool ((← y.pos?).isValid (← x.str?))
  | .strGetFast => do
    let s ← x.str?; let p ← y.pos?
    if p.atEnd s then throw .outOfRange else return .char (p.get s)
  | .strNextFast => do
    let s ← x.str?; let p ← y.pos?
    if p.atEnd s then throw .outOfRange else return .nat (p.next s).byteIdx
  | .strGetByte ty => do
    let s ← x.str?; let i ← y.index? ty
    if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then
      return .uint .u8 (s.getUTF8Byte ⟨i⟩ h).toUInt64
    else throw .outOfRange
  | .arrReplicate => return .array (.replicate (← x.nat?) y)
  | .arrPush => return .array ((← x.array?).push y)
  | .arrGet ty => do
    let xs ← x.array?; let i ← y.index? ty
    if h : i < xs.size then return xs[i] else throw .outOfRange
  | .bytesPush => return .bytes ((← x.bytes?).push (← y.uint? .u8).toUInt8)
  | .bytesGet ty => do
    let xs ← x.bytes?; let i ← y.index? ty
    if h : i < xs.size then return .uint .u8 xs[i].toUInt64 else throw .outOfRange
  | .bytesGetD => do
    let xs ← x.bytes?; let i ← y.nat?
    if h : i < xs.size then return .uint .u8 xs[i].toUInt64 else return .uint .u8 0
  | _ => throw .primArity

def eval3 (p : Prim) (x y z : Val) : Except CoreTrap Val :=
  match p with
  | .objSetField => do
    let .ctor t fs s id := x | throw .notCtor
    let i ← y.nat?
    if i < fs.size then return .ctor t (fs.setIfInBounds i z) s id else throw .fieldOutOfRange
  | .natPowMod => return .nat (Nat.powMod (← x.nat?) (← y.nat?) (← z.nat?))
  | .strSet => return .str ((← y.pos?).set (← x.str?) (← z.char?))
  | .strExtract => return .str ((← y.pos?).extract (← x.str?) (← z.pos?))
  | .strExtractFast => do
    let s ← x.str?; let b ← y.pos?; let e ← z.pos?
    if b.isValid s && e.isValid s then return .str (b.extract s e) else throw .outOfRange
  | .arrSetD => return .array ((← x.array?).setIfInBounds (← y.nat?) z)
  | .arrSwapD => return .array ((← x.array?).swapIfInBounds (← y.nat?) (← z.nat?))
  | .arrSet ty => do
    let xs ← x.array?; let i ← y.index? ty
    if i < xs.size then return .array (xs.setIfInBounds i z) else throw .outOfRange
  | .arrSwap => do
    let xs ← x.array?; let i ← y.nat?; let j ← z.nat?
    if i < xs.size ∧ j < xs.size then return .array (xs.swapIfInBounds i j) else throw .outOfRange
  | .bytesSetD => return .bytes ((← x.bytes?).set! (← y.nat?) (← z.uint? .u8).toUInt8)
  | _ => throw .primArity

def eval (p : Prim) (args : Array Val) : Except CoreTrap Val :=
  match p, args with
  | p, #[x] => p.eval1 x
  | p, #[x, y] => p.eval2 x y
  | p, #[x, y, z] => p.eval3 x y z
  | .objScalar, #[x, kind, word, offset] => do
    let .ctor _ fs s _ := x | throw .notCtor
    let kind ← scalarKind? kind
    let n ← readBytes s (← scalarAt fs.size (← word.nat?) (← offset.nat?)) (scalarWidth kind)
    return match kind with
      | .inl ty => .uint ty n | .inr true => .float n | .inr false => .float32 n.toUInt32
  | .objSetScalar, #[x, kind, word, offset, v] => do
    let .ctor t fs s id := x | throw .notCtor
    let at_ ← scalarAt fs.size (← word.nat?) (← offset.nat?)
    return .ctor t fs (← writeScalar s at_ (scalarWidth (← scalarKind? kind)) v) id
  | .strMemEq, #[x, y, i, j, n] => do
    let a ← x.str?; let b ← y.str?
    let i ← i.nat?; let j ← j.nat?; let n ← n.nat?
    if i + n ≤ a.utf8ByteSize ∧ j + n ≤ b.utf8ByteSize then return .bool (sliceEq a b i j n)
    else throw .outOfRange
  | .bytesCopySlice, #[src, i, dst, j, n, exact] =>
    return .bytes ((← src.bytes?).copySlice (← i.nat?) (← dst.bytes?) (← j.nat?) (← n.nat?)
      ((← exact.uint? .u8) != 0))
  | _, _ => throw .primArity

end Prim

end LeanMachine.Core
