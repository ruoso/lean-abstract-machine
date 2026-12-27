//! Operations on plain values, as in `LeanMachine/Prim.lean`. The argument order of every
//! function is that of the operation. `tests/run.sh` compares all of them with Lean.

use crate::big;
use crate::olean::{self, Region};
use crate::val::*;
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Bin {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Gcd,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cmp {
    Eq,
    Lt,
    Le,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum IntOp {
    Add,
    Sub,
    Mul,
    TDiv,
    TMod,
    EDiv,
    EMod,
}

/// In the order of their numbers in an image. `Option<Ty>` is the type of an index.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Prim {
    NatBin(Bin),
    NatCmp(Cmp),
    NatLog2,
    NatPred,
    NatPowMod,
    IntBin(IntOp),
    IntCmp(Cmp),
    IntOfNat,
    IntNegSucc,
    IntNeg,
    IntNatAbs,
    UIntBin(Ty, Bin),
    UIntCmp(Ty, Cmp),
    UIntNot(Ty),
    UIntNeg(Ty),
    UIntLog2(Ty),
    UIntOfNat(Ty),
    UIntToNat(Ty),
    UIntCast(Ty, Ty),
    SIntBin(Ty, Bin),
    SIntCmp(Ty, Cmp),
    SIntOfInt(Ty),
    SIntToInt(Ty),
    FloatBin(IntOp),
    FloatCmp(Cmp),
    FloatNeg,
    FloatIsNaN,
    FloatIsInf,
    FloatOfBits,
    FloatToBits,
    FloatToString,
    FloatToU64,
    FloatOfU64,
    FloatRound,
    FloatPow,
    Float32Bin(IntOp),
    Float32Neg,
    Float32OfBits,
    Float32ToBits,
    Float32OfU64,
    BoolAnd,
    BoolOr,
    MixHash,
    MixHash32,
    Last(u8),
    Tag,
    ObjField,
    ObjSetField,
    ObjSetTag,
    ObjScalar,
    ObjSetScalar,
    PromiseResult,
    FirstScalar,
    NameEq,
    /// Equality of Lean's expressions, with that of binders' names and kinds if true.
    ExprEq(bool),
    StrOfList,
    StrAppend,
    StrPush,
    StrLength,
    StrByteSize,
    StrEq,
    StrLt,
    StrCompare,
    StrHash,
    StrGet,
    StrGetOpt,
    StrNext,
    StrPrev,
    StrAtEnd,
    StrSet,
    StrExtract,
    StrIsValidPos,
    StrGetFast,
    StrNextFast,
    StrExtractFast,
    StrGetByte(Option<Ty>),
    StrMemEq,
    StrOfUSize,
    StrToBytes,
    StrOfBytes,
    ArrOfList,
    ArrToList,
    ArrEmpty,
    ArrReplicate,
    ArrSize,
    ArrUSize,
    ArrPush,
    ArrPop,
    ArrSetD,
    ArrSwapD,
    ArrGet(Option<Ty>),
    ArrSet(Option<Ty>),
    ArrSwap,
    BytesOfArray,
    BytesEmpty,
    BytesSize,
    BytesPush,
    BytesGet(Option<Ty>),
    BytesGetD,
    BytesSetD,
    BytesCopySlice,
    BytesValid,
    Shape,
}

pub fn ty(n: u8) -> Option<Ty> {
    [Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::Usize].get(n as usize).copied()
}

impl Prim {
    pub fn decode(n: u8, a: u8, b: u8) -> Option<Prim> {
        use Prim::*;
        let bin = |n: u8| {
            use Bin::*;
            [Add, Sub, Mul, Div, Mod, Pow, Gcd, And, Or, Xor, Shl, Shr].get(n as usize).copied()
        };
        let cmp = |n: u8| [Cmp::Eq, Cmp::Lt, Cmp::Le].get(n as usize).copied();
        let int = |n: u8| {
            use IntOp::*;
            [Add, Sub, Mul, TDiv, TMod, EDiv, EMod].get(n as usize).copied()
        };
        Some(match n {
            0 => NatBin(bin(a)?),
            1 => NatCmp(cmp(a)?),
            2 => NatLog2,
            3 => NatPred,
            4 => NatPowMod,
            5 => IntBin(int(a)?),
            6 => IntCmp(cmp(a)?),
            7 => IntOfNat,
            8 => IntNegSucc,
            9 => IntNeg,
            10 => IntNatAbs,
            11 => UIntBin(ty(a)?, bin(b)?),
            12 => UIntCmp(ty(a)?, cmp(b)?),
            13 => UIntNot(ty(a)?),
            14 => UIntNeg(ty(a)?),
            15 => UIntLog2(ty(a)?),
            16 => UIntOfNat(ty(a)?),
            17 => UIntToNat(ty(a)?),
            18 => UIntCast(ty(a)?, ty(b)?),
            19 => SIntBin(ty(a)?, bin(b)?),
            20 => SIntCmp(ty(a)?, cmp(b)?),
            21 => SIntOfInt(ty(a)?),
            22 => SIntToInt(ty(a)?),
            23 => FloatBin(int(a)?),
            24 => FloatCmp(cmp(a)?),
            25 => FloatNeg,
            26 => FloatIsNaN,
            27 => FloatIsInf,
            28 => FloatOfBits,
            29 => FloatToBits,
            30 => FloatToString,
            31 => FloatToU64,
            32 => FloatOfU64,
            33 => FloatRound,
            34 => Float32Bin(int(a)?),
            35 => Float32Neg,
            36 => Float32OfBits,
            37 => Float32ToBits,
            38 => Float32OfU64,
            39 => BoolAnd,
            40 => BoolOr,
            41 => MixHash,
            42 => MixHash32,
            43 => Last(a),
            44 => Tag,
            45 => ObjField,
            46 => ObjSetField,
            47 => ObjSetTag,
            48 => ObjScalar,
            49 => ObjSetScalar,
            50 => PromiseResult,
            51 => FirstScalar,
            52 => NameEq,
            102 => ExprEq(a != 0),
            53 => StrOfList,
            54 => StrAppend,
            55 => StrPush,
            56 => StrLength,
            57 => StrByteSize,
            58 => StrEq,
            59 => StrLt,
            60 => StrCompare,
            61 => StrHash,
            62 => StrGet,
            63 => StrGetOpt,
            64 => StrNext,
            65 => StrPrev,
            66 => StrAtEnd,
            67 => StrSet,
            68 => StrExtract,
            69 => StrIsValidPos,
            70 => StrGetFast,
            71 => StrNextFast,
            72 => StrExtractFast,
            73 => StrGetByte(ty(a)),
            74 => StrMemEq,
            75 => StrOfUSize,
            76 => StrToBytes,
            77 => StrOfBytes,
            78 => ArrOfList,
            79 => ArrToList,
            80 => ArrEmpty,
            81 => ArrReplicate,
            82 => ArrSize,
            83 => ArrUSize,
            84 => ArrPush,
            85 => ArrPop,
            86 => ArrSetD,
            87 => ArrSwapD,
            88 => ArrGet(ty(a)),
            89 => ArrSet(ty(a)),
            90 => ArrSwap,
            91 => BytesOfArray,
            92 => BytesEmpty,
            93 => BytesSize,
            94 => BytesPush,
            95 => BytesGet(ty(a)),
            96 => BytesGetD,
            97 => BytesSetD,
            98 => BytesCopySlice,
            99 => BytesValid,
            100 => Shape,
            101 => FloatPow,
            _ => return None,
        })
    }

    /// Whether the first argument may be updated in place. Such an operation is given its
    /// arguments, and the others only look at them.
    pub fn consumes(self) -> bool {
        use Prim::*;
        matches!(
            self,
            Last(_) | ObjSetField | ObjSetTag | ObjSetScalar | StrAppend | StrPush | StrSet | ArrPush
                | ArrPop | ArrSetD | ArrSwapD | ArrSet(_) | ArrSwap | BytesPush | BytesSetD
                | BytesCopySlice | ArrReplicate
        )
    }
}

impl Cmp {
    #[inline(always)]
    fn holds(self, o: Ordering) -> bool {
        match self {
            Cmp::Eq => o.is_eq(),
            Cmp::Lt => o.is_lt(),
            Cmp::Le => o.is_le(),
        }
    }
    #[inline]
    fn of(self, o: Ordering) -> Val {
        Val::bool(self.holds(o))
    }
}

#[cold]
fn nat_bin_slow(op: Bin, x: &Val, y: &Val) -> Res<Val> {
    let (mut s, mut t) = ([0], [0]);
    let (a, b) = (x.nat_digits(&mut s)?, y.nat_digits(&mut t)?);
    // An exponent or a shift. More would not fit in memory, except for these trivial cases.
    let amount = || match b {
        [] => Ok(0),
        [n] if *n < 1 << 40 => Ok(*n),
        _ => Err(Trap::tooLarge),
    };
    Ok(Val::big_nat(match op {
        Bin::Add => big::add(a, b),
        Bin::Sub => {
            if big::cmp(a, b).is_le() {
                vec![]
            } else {
                big::sub(a, b)
            }
        }
        Bin::Mul => big::mul(a, b),
        Bin::Div if b.is_empty() => vec![],
        Bin::Mod if b.is_empty() => a.to_vec(),
        Bin::Div => big::divrem(a, b).0,
        Bin::Mod => big::divrem(a, b).1,
        Bin::Pow if b.is_empty() => vec![1],
        Bin::Pow if a.is_empty() || *a == [1] => a.to_vec(),
        Bin::Pow => big::pow(a, amount()?),
        Bin::Gcd => big::gcd(a, b),
        Bin::And => big::bitwise(a, b, |x, y| x & y),
        Bin::Or => big::bitwise(a, b, |x, y| x | y),
        Bin::Xor => big::bitwise(a, b, |x, y| x ^ y),
        Bin::Shl if a.is_empty() => vec![],
        Bin::Shl => big::shl(a, amount()? as usize),
        Bin::Shr => big::shr(a, b.first().map_or(0, |n| if b.len() > 1 { usize::MAX } else { *n as usize })),
    }))
}

/// An operation on two small natural numbers, unless the result is not one.
#[inline(always)]
fn small_bin(op: Bin, a: u64, b: u64) -> Option<u64> {
    match op {
        Bin::Add => a.checked_add(b),
        Bin::Sub => Some(a.saturating_sub(b)),
        Bin::Mul => a.checked_mul(b),
        Bin::Div => Some(a.checked_div(b).unwrap_or(0)),
        Bin::Mod => Some(a.checked_rem(b).unwrap_or(a)),
        Bin::And => Some(a & b),
        Bin::Or => Some(a | b),
        Bin::Xor => Some(a ^ b),
        Bin::Shr => Some(if b < 64 { a >> b } else { 0 }),
        Bin::Shl | Bin::Pow | Bin::Gcd => None,
    }
}

#[inline(always)]
fn nat_bin(op: Bin, x: &Val, y: &Val) -> Res<Val> {
    if let (Some(a), Some(b)) = (x.as_nat(), y.as_nat()) {
        if let Some(r) = small_bin(op, a, b) {
            return Ok(Val::Nat(r));
        }
    }
    nat_bin_any(op, x, y)
}

/// For compiled programs, the operations on numbers that are mostly a few instructions. Only the
/// usual case is where they are used: the operands then stay in registers. Anything else is one
/// call, so that there is little code at each use, which the compiler would take long over.
#[inline(always)]
pub fn fast_nat_bin(op: Bin, x: B<'_>, y: B<'_>) -> Res<Val> {
    if let (Some(a), Some(b)) = (x.as_nat(), y.as_nat()) {
        if let Some(r) = small_bin(op, a, b) {
            return Ok(Val::Nat(r));
        }
    }
    slow_nat_bin(op, x, y)
}

#[inline(never)]
fn slow_nat_bin(op: Bin, x: B<'_>, y: B<'_>) -> Res<Val> {
    nat_bin(op, &x.v(), &y.v())
}

#[inline(always)]
pub fn fast_nat_cmp(op: Cmp, x: B<'_>, y: B<'_>) -> Res<u64> {
    if let (Some(a), Some(b)) = (x.as_nat(), y.as_nat()) {
        return Ok(op.holds(a.cmp(&b)) as u64);
    }
    slow_nat_cmp(op, x, y)
}

#[inline(never)]
fn slow_nat_cmp(op: Cmp, x: B<'_>, y: B<'_>) -> Res<u64> {
    Ok(op.holds(nat_cmp(&x.v(), &y.v())?) as u64)
}

#[inline(always)]
pub fn fast_uint_bin(ty: Ty, op: Bin, a: u64, b: u64) -> Res<u64> {
    Ok(uint_bin(ty, op, a, b) & ty.mask())
}

/// Operations on fixed-width numbers that compiled programs keep in registers: without values.
#[inline(always)]
pub fn fast_uint_cast(to: Ty, x: u64) -> Res<u64> {
    Ok(x & to.mask())
}
#[inline(always)]
pub fn fast_uint_to_nat(x: u64) -> Res<Val> {
    Ok(Val::Nat(x))
}
#[inline(always)]
pub fn fast_mix_hash(a: u64, b: u64) -> Res<u64> {
    Ok(mix_hash(a, b))
}
#[inline(always)]
pub fn fast_mix_hash32(a: u64, b: u64) -> Res<u64> {
    Ok(mix_hash32(a as u32, b as u32) as u64)
}
#[inline(always)]
pub fn fast_sint_cmp(ty: Ty, op: Cmp, a: u64, b: u64) -> Res<u64> {
    Ok(op.holds(signed(ty, a).cmp(&signed(ty, b))) as u64)
}
#[inline(always)]
pub fn fast_sint_bin(ty: Ty, op: Bin, a: u64, b: u64) -> Res<u64> {
    Ok(sint_bin_u64(ty, op, a, b))
}

/// The first scalar of a constructor: where Lean keeps what it knows of an expression, which is
/// read very often, also of expressions in files.
#[inline(always)]
pub fn fast_first_scalar(x: B<'_>) -> Res<u64> {
    match x.header() {
        Some(c) if c.data.len() >= 8 => read_bytes(c.data, 0, 8),
        _ => slow_first_scalar(x),
    }
}

#[inline(never)]
fn slow_first_scalar(x: B<'_>) -> Res<u64> {
    look1(Prim::FirstScalar, &x.v())?.uint(Ty::U64)
}

#[inline(always)]
pub fn fast_uint_cmp(op: Cmp, a: u64, b: u64) -> Res<u64> {
    Ok(op.holds(a.cmp(&b)) as u64)
}

#[inline(never)]
fn nat_bin_any(op: Bin, x: &Val, y: &Val) -> Res<Val> {
    if let (Some(a), Some(b)) = (x.small_nat()?, y.small_nat()?) {
        let r = match op {
            Bin::Add => a.checked_add(b),
            Bin::Sub => Some(a.saturating_sub(b)),
            Bin::Mul => a.checked_mul(b),
            Bin::Div => Some(a.checked_div(b).unwrap_or(0)),
            Bin::Mod => Some(a.checked_rem(b).unwrap_or(a)),
            Bin::And => Some(a & b),
            Bin::Or => Some(a | b),
            Bin::Xor => Some(a ^ b),
            Bin::Shr => Some(if b < 64 { a >> b } else { 0 }),
            Bin::Shl if b < 64 && a.leading_zeros() as u64 >= b => Some(a << b),
            Bin::Pow => u32::try_from(b).ok().and_then(|b| a.checked_pow(b)),
            _ => None,
        };
        if let Some(r) = r {
            return Ok(Val::Nat(r));
        }
    }
    nat_bin_slow(op, x, y)
}

#[inline(always)]
fn nat_cmp(x: &Val, y: &Val) -> Res<Ordering> {
    match (x.as_nat(), y.as_nat()) {
        (Some(a), Some(b)) => Ok(a.cmp(&b)),
        _ => nat_cmp_any(x, y),
    }
}

#[inline(never)]
fn nat_cmp_any(x: &Val, y: &Val) -> Res<Ordering> {
    match (x.small_nat()?, y.small_nat()?) {
        (Some(a), Some(b)) => Ok(a.cmp(&b)),
        _ => {
            let (mut s, mut t) = ([0], [0]);
            Ok(big::cmp(x.nat_digits(&mut s)?, y.nat_digits(&mut t)?))
        }
    }
}

/// Sign and size.
fn int_digits(v: &Val) -> Res<(bool, big::Big)> {
    match v.int()?.v() {
        V::Int(n) => Ok((n < 0, big::norm(vec![n.unsigned_abs()]))),
        V::BigInt(b) => Ok(b.clone()),
        _ => Err(Trap::notInt),
    }
}

fn int_add(a: (bool, &[u64]), b: (bool, &[u64])) -> Val {
    if a.0 == b.0 {
        return Val::big_int(a.0, big::add(a.1, b.1));
    }
    match big::cmp(a.1, b.1) {
        Ordering::Less => Val::big_int(b.0, big::sub(b.1, a.1)),
        _ => Val::big_int(a.0, big::sub(a.1, b.1)),
    }
}

fn int_bin(op: IntOp, x: &Val, y: &Val) -> Res<Val> {
    let (x, y) = (x.int()?, y.int()?);
    if let (V::Int(a), V::Int(b)) = (x.v(), y.v()) {
        let (a, b) = (a as i128, b as i128);
        return Ok(Val::int128(match op {
            IntOp::Add => a + b,
            IntOp::Sub => a - b,
            IntOp::Mul => a * b,
            IntOp::TDiv => a.checked_div(b).unwrap_or(0),
            IntOp::TMod => a.checked_rem(b).unwrap_or(a),
            IntOp::EDiv => a.checked_div_euclid(b).unwrap_or(0),
            IntOp::EMod => a.checked_rem_euclid(b).unwrap_or(a),
        }));
    }
    let ((s, a), (t, b)) = (int_digits(&x)?, int_digits(&y)?);
    Ok(match op {
        IntOp::Add => int_add((s, &a), (t, &b)),
        IntOp::Sub => int_add((s, &a), (!t, &b)),
        IntOp::Mul => Val::big_int(s != t, big::mul(&a, &b)),
        IntOp::TDiv | IntOp::EDiv if b.is_empty() => Val::Int(0),
        IntOp::TMod | IntOp::EMod if b.is_empty() => Val::big_int(s, a),
        _ => {
            let (q, r) = big::divrem(&a, &b);
            // The remainder has the sign of `a`. If that is negative, move to the next multiple.
            let adjust = s && !r.is_empty();
            match op {
                IntOp::TDiv => Val::big_int(s != t, q),
                IntOp::TMod => Val::big_int(s, r),
                IntOp::EDiv if adjust => Val::big_int(s != t, big::add(&q, &[1])),
                IntOp::EDiv => Val::big_int(s != t, q),
                _ if adjust => Val::big_int(false, big::sub(&b, &r)),
                _ => Val::big_int(false, r),
            }
        }
    })
}

fn int_cmp(x: &Val, y: &Val) -> Res<Ordering> {
    let (x, y) = (x.int()?, y.int()?);
    if let (V::Int(a), V::Int(b)) = (x.v(), y.v()) {
        return Ok(a.cmp(&b));
    }
    let ((s, a), (t, b)) = (int_digits(&x)?, int_digits(&y)?);
    Ok(match (s, t) {
        (false, true) => Ordering::Greater,
        (true, false) => Ordering::Less,
        (false, false) => big::cmp(&a, &b),
        (true, true) => big::cmp(&b, &a),
    })
}

/// The caller drops the bits that the type does not have.
#[inline]
fn uint_bin(ty: Ty, op: Bin, a: u64, b: u64) -> u64 {
    let amount = (b % ty.bits() as u64) as u32;
    match op {
        Bin::Add => a.wrapping_add(b),
        Bin::Sub => a.wrapping_sub(b),
        Bin::Mul => a.wrapping_mul(b),
        Bin::Div => a.checked_div(b).unwrap_or(0),
        Bin::Mod => a.checked_rem(b).unwrap_or(a),
        Bin::And => a & b,
        Bin::Or => a | b,
        Bin::Xor => a ^ b,
        Bin::Shl => a << amount,
        Bin::Shr => a >> amount,
        Bin::Pow => {
            let (mut base, mut n, mut out) = (a, b, 1u64);
            while n > 0 {
                if n & 1 == 1 {
                    out = out.wrapping_mul(base);
                }
                base = base.wrapping_mul(base);
                n >>= 1;
            }
            out
        }
        Bin::Gcd => {
            let (mut a, mut b) = (a, b);
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        }
    }
}

#[inline]
fn signed(ty: Ty, n: u64) -> i64 {
    match ty {
        Ty::U8 => n as u8 as i8 as i64,
        Ty::U16 => n as u16 as i16 as i64,
        Ty::U32 => n as u32 as i32 as i64,
        Ty::U64 | Ty::Usize => n as i64,
    }
}

fn sint_bin(ty: Ty, op: Bin, a: u64, b: u64) -> Val {
    Val::num(ty, sint_bin_u64(ty, op, a, b))
}

#[inline(always)]
fn sint_bin_u64(ty: Ty, op: Bin, a: u64, b: u64) -> u64 {
    let (x, y) = (signed(ty, a), signed(ty, b));
    let r = match op {
        Bin::Div => x.checked_div(y).unwrap_or(if y == 0 { 0 } else { x }),
        Bin::Mod => x.checked_rem(y).unwrap_or(if y == 0 { x } else { 0 }),
        Bin::Shr => x >> y.rem_euclid(ty.bits() as i64),
        _ => uint_bin(ty, op, a, b) as i64,
    };
    r as u64 & ty.mask()
}

/// The lowest 64 bits in two's complement.
fn low_bits(v: &Val) -> Res<u64> {
    let (neg, n) = int_digits(v)?;
    let x = n.first().copied().unwrap_or(0);
    Ok(if neg { x.wrapping_neg() } else { x })
}

fn float_bin<T>(op: IntOp, a: T, b: T) -> T
where
    T: std::ops::Add<Output = T> + std::ops::Sub<Output = T> + std::ops::Mul<Output = T> + std::ops::Div<Output = T>,
{
    match op {
        IntOp::Add => a + b,
        IntOp::Sub => a - b,
        IntOp::Mul => a * b,
        _ => a / b,
    }
}

#[inline]
pub fn mix_hash(h: u64, k: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    let k = k.wrapping_mul(M);
    let k = (k ^ k >> 47) ^ M;
    (h ^ k).wrapping_mul(M)
}

fn mix_hash32(h: u32, k: u32) -> u32 {
    let k = k.wrapping_mul(0xcc9e2d51);
    let k = (k ^ k >> 15).wrapping_mul(0x1b873593);
    (h ^ k).rotate_left(13).wrapping_mul(5).wrapping_add(0xe6546b64)
}

/// MurmurHash64A, as in Lean's runtime.
pub fn hash_bytes(b: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    let mut h = seed ^ (b.len() as u64).wrapping_mul(M);
    let mut chunks = b.chunks_exact(8);
    for c in &mut chunks {
        let k = c.iter().rev().fold(0u64, |r, x| r << 8 | *x as u64).wrapping_mul(M);
        h = (h ^ (k ^ k >> 47).wrapping_mul(M)).wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        h = (h ^ rest.iter().rev().fold(0u64, |r, x| r << 8 | *x as u64)).wrapping_mul(M);
    }
    h = (h ^ h >> 47).wrapping_mul(M);
    h ^ h >> 47
}

pub fn name_eq(a: &Val, b: &Val) -> Res<bool> {
    names_eq(B::R(a), B::R(b))
}

// The comparisons below are written once, for any kind of value (`Term`). They are used for two:
// values of every kind (`B`), and those of files only (`F`). An object of a file only refers to
// objects of files, so once both sides are, they stay so: the comparison goes on with `F`, which
// reads them without asking each time what kind they are.

/// A value that the comparisons read.
trait Term<'a>: Copy {
    type C: Fields<'a, Self>;
    /// A constructor, also one that is a number.
    fn ctor_view(self) -> Option<Self::C>;
    fn is_zero(self) -> bool;
    fn str_bytes(self) -> Option<&'a [u8]>;
    fn nat_eq(self, other: Self) -> Option<bool>;
    /// Both, if they are objects of files.
    #[inline(always)]
    fn files(_: Self, _: Self) -> Option<(F, F)> {
        None
    }
}

/// A constructor of `T`s.
trait Fields<'a, T>: Copy {
    fn tag(&self) -> u32;
    /// The allocation number, or 0.
    fn id(&self) -> u64;
    fn data(&self) -> &'a [u8];
    fn len(&self) -> usize;
    /// Field `i`, which is there.
    fn field(&self, i: usize) -> T;
    /// All fields, if there are `N`.
    fn fields<const N: usize>(&self) -> Option<[T; N]>;
}

impl<'a> Term<'a> for B<'a> {
    type C = Ctor<'a>;
    #[inline(always)]
    fn ctor_view(self) -> Option<Ctor<'a>> {
        if let B::R(v) = self {
            if let V::Enum(t) = v.v() {
                return Some(Ctor::number(t as u32));
            }
        }
        self.as_ctor()
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.as_nat() == Some(0)
    }
    #[inline(always)]
    fn str_bytes(self) -> Option<&'a [u8]> {
        B::str_bytes(self)
    }
    fn nat_eq(self, y: Self) -> Option<bool> {
        if let (B::N(a), B::N(b)) = (self, y) {
            return Some(a == b);
        }
        let (x, y) = (self.v(), y.v());
        let nat = |v: &Val| matches!(v.v(), V::Nat(_) | V::BigNat(_));
        if nat(&x) && nat(&y) { nat_cmp(&x, &y).ok().map(|o| o.is_eq()) } else { None }
    }
    #[inline(always)]
    fn files(a: Self, b: Self) -> Option<(F, F)> {
        Some((F::of(a)?, F::of(b)?))
    }
}

impl<'a> Fields<'a, B<'a>> for Ctor<'a> {
    #[inline(always)]
    fn tag(&self) -> u32 {
        self.tag
    }
    #[inline(always)]
    fn id(&self) -> u64 {
        self.id
    }
    #[inline(always)]
    fn data(&self) -> &'a [u8] {
        self.data
    }
    #[inline(always)]
    fn len(&self) -> usize {
        Ctor::len(self)
    }
    #[inline(always)]
    fn field(&self, i: usize) -> B<'a> {
        Ctor::field(self, i)
    }
    #[inline(always)]
    fn fields<const N: usize>(&self) -> Option<[B<'a>; N]> {
        Ctor::fields(self)
    }
}

/// A value of a file: an object, or a number in a field.
#[derive(Clone, Copy)]
enum F {
    M(&'static Region, u32),
    N(u64),
}

impl F {
    #[inline(always)]
    fn of(b: B<'_>) -> Option<F> {
        match b {
            B::M(r, at) => Some(F::M(r, at)),
            B::R(v) => match v.v() {
                V::Mapped(r, at) => Some(F::M(r, at)),
                _ => None,
            },
            _ => None,
        }
    }
    /// The word at `off` of the object at `at`, which is a value of a file.
    #[inline(always)]
    fn get(r: &'static Region, at: u32, off: usize) -> F {
        match r.get(at, off) {
            B::M(r, at) => F::M(r, at),
            B::N(n) => F::N(n),
            B::R(_) => unreachable!("a file refers to objects of files"),
        }
    }
}

/// A constructor of a file.
#[derive(Clone, Copy)]
struct FCtor {
    tag: u32,
    id: u64,
    data: &'static [u8],
    r: &'static Region,
    at: u32,
    n: usize,
}

impl Term<'static> for F {
    type C = FCtor;
    #[inline(always)]
    fn ctor_view(self) -> Option<FCtor> {
        match self {
            F::M(r, at) => match r.kind(at) {
                olean::Kind::Ctor { tag, n, data } => Some(FCtor { tag, id: r.id(at), data, r, at, n }),
                _ => None,
            },
            // A word is a number, never a constructor.
            F::N(_) => None,
        }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        matches!(self, F::N(0))
    }
    #[inline(always)]
    fn str_bytes(self) -> Option<&'static [u8]> {
        match self {
            F::M(r, at) => match r.kind(at) {
                olean::Kind::Str(b) => Some(b),
                _ => None,
            },
            F::N(_) => None,
        }
    }
    fn nat_eq(self, y: Self) -> Option<bool> {
        match (self, y) {
            (F::N(a), F::N(b)) => Some(a == b),
            (F::M(r, at), F::M(s, bt)) => B::M(r, at).nat_eq(B::M(s, bt)),
            (F::M(r, at), F::N(n)) | (F::N(n), F::M(r, at)) => B::M(r, at).nat_eq(B::N(n)),
        }
    }
}

impl Fields<'static, F> for FCtor {
    #[inline(always)]
    fn tag(&self) -> u32 {
        self.tag
    }
    #[inline(always)]
    fn id(&self) -> u64 {
        self.id
    }
    #[inline(always)]
    fn data(&self) -> &'static [u8] {
        self.data
    }
    #[inline(always)]
    fn len(&self) -> usize {
        self.n
    }
    #[inline(always)]
    fn field(&self, i: usize) -> F {
        if i < self.n {
            F::get(self.r, self.at, 8 + 8 * i)
        } else {
            F::N(0)
        }
    }
    #[inline(always)]
    fn fields<const N: usize>(&self) -> Option<[F; N]> {
        if self.n != N {
            return None;
        }
        let mut out = [F::N(0); N];
        for (i, f) in out.iter_mut().enumerate() {
            *f = F::get(self.r, self.at, 8 + 8 * i);
        }
        Some(out)
    }
}

fn names_eq<'a, T: Term<'a>>(a: T, b: T) -> Res<bool> {
    match T::files(a, b) {
        Some((a, b)) => names_eq_of(a, b),
        None => names_eq_of(a, b),
    }
}

fn names_eq_of<'a, T: Term<'a>>(mut a: T, mut b: T) -> Res<bool> {
    loop {
        let (c, d) = match (a.ctor_view(), b.ctor_view()) {
            (Some(x), Some(y)) => (x, y),
            (Some(x), None) if b.is_zero() => return Ok(x.tag() == 0),
            (None, Some(y)) if a.is_zero() => return Ok(y.tag() == 0),
            (None, None) if a.is_zero() && b.is_zero() => return Ok(true),
            _ => return Err(Trap::notCtor),
        };
        if c.id() == d.id() && c.id() != 0 {
            return Ok(true);
        }
        if c.tag() != d.tag() || c.data() != d.data() {
            return Ok(false);
        }
        if c.len() == 0 && d.len() == 0 {
            return Ok(true);
        }
        let (Some([p, x]), Some([q, y])) = (c.fields(), d.fields()) else { return Err(Trap::notCtor) };
        let same = match (x.str_bytes(), y.str_bytes()) {
            (Some(x), Some(y)) => x == y,
            _ => x.nat_eq(y).ok_or(Trap::notCtor)?,
        };
        if !same {
            return Ok(false);
        }
        (a, b) = (p, q);
    }
}

/// Equality of Lean's expressions, as `exprEq` in `LeanMachine/Prim.lean` says: 1 if equal, 0 if
/// not, 2 if it cannot tell. As in Lean's runtime, it remembers pairs of deep terms that it has
/// begun to compare, which only saves time: a pair met again has been found equal, or the whole
/// comparison ended.
pub fn expr_eq(binders: bool, a: &Val, b: &Val) -> u64 {
    let mut eq = ExprEq { binders, seen: None };
    match eq.expr(B::R(a), B::R(b)) {
        Some(true) => 1,
        Some(false) => 0,
        None => 2,
    }
}

struct ExprEq {
    binders: bool,
    seen: Option<std::collections::HashSet<(u64, u64)>>,
}

/// A single-field structure around a name, such as `FVarId`, or the name itself.
fn unwrap_name<'a, T: Term<'a>>(v: T) -> T {
    match v.ctor_view() {
        Some(c) if c.tag() == 0 && c.data().is_empty() && c.len() == 1 => c.field(0),
        _ => v,
    }
}

/// The empty list, or `Level.zero`: in Lean's runtime a scalar, which computes its data when asked;
/// here it may also be an object without fields. It is the only level with tag 0.
fn is_nil<'a, T: Term<'a>>(v: T) -> bool {
    v.is_zero() || matches!(v.ctor_view(), Some(c) if c.tag() == 0 && c.len() == 0)
}

fn str_eq<'a, T: Term<'a>>(x: T, y: T) -> Option<bool> {
    Some(x.str_bytes()? == y.str_bytes()?)
}

fn name_eqv<'a, T: Term<'a>>(x: T, y: T) -> Option<bool> {
    names_eq(unwrap_name(x), unwrap_name(y)).ok()
}

/// Both have 8 bytes of data first: whether they are the same.
fn same_data(s: &[u8], t: &[u8]) -> Option<bool> {
    (s.len() >= 8 && t.len() >= 8).then(|| s[..8] == t[..8])
}

macro_rules! all {
    ($($e:expr),+) => {{ $( if !$e? { return Some(false); } )+ Some(true) }};
}

fn level_eq<'a, T: Term<'a>>(a: T, b: T) -> Option<bool> {
    match (is_nil(a), is_nil(b)) {
        (true, true) => return Some(true),
        (true, false) | (false, true) => return Some(false),
        _ => {}
    }
    let (c, d) = (a.ctor_view()?, b.ctor_view()?);
    if c.id() == d.id() && c.id() != 0 {
        return Some(true);
    }
    if !same_data(c.data(), d.data())? || c.tag() != d.tag() {
        return Some(false);
    }
    match c.tag() {
        1 => {
            let ([x], [y]) = (c.fields()?, d.fields()?);
            level_eq(x, y)
        }
        2 | 3 => {
            let ([x, x2], [y, y2]) = (c.fields()?, d.fields()?);
            all!(level_eq(x, y), level_eq(x2, y2))
        }
        4 | 5 => {
            let ([x], [y]) = (c.fields()?, d.fields()?);
            name_eqv(x, y)
        }
        _ => None,
    }
}

fn levels_eq<'a, T: Term<'a>>(mut a: T, mut b: T) -> Option<bool> {
    loop {
        match (is_nil(a), is_nil(b)) {
            (true, true) => return Some(true),
            (false, false) => {}
            _ => return Some(false),
        }
        let (c, d) = (a.ctor_view()?, b.ctor_view()?);
        let (1, 1, Some([x, xs]), Some([y, ys])) = (c.tag(), d.tag(), c.fields(), d.fields()) else { return None };
        if !level_eq(x, y)? {
            return Some(false);
        }
        (a, b) = (xs, ys);
    }
}

fn literal_eq<'a, T: Term<'a>>(a: T, b: T) -> Option<bool> {
    let (c, d) = (a.ctor_view()?, b.ctor_view()?);
    match (c.tag(), d.tag(), c.fields(), d.fields()) {
        (0, 0, Some([x]), Some([y])) => x.nat_eq(y),
        (1, 1, Some([x]), Some([y])) => str_eq(x, y),
        (s, t, ..) if s != t => Some(false),
        _ => None,
    }
}

/// `DataValue`'s `==`, for strings, booleans, names and numbers.
fn data_value_eq<'a, T: Term<'a>>(a: T, b: T) -> Option<bool> {
    let (c, d) = (a.ctor_view()?, b.ctor_view()?);
    if c.tag() != d.tag() {
        return Some(false);
    }
    if c.tag() == 1 {
        let (s, t) = (c.data(), d.data());
        return (c.len() == 0 && d.len() == 0 && !s.is_empty() && !t.is_empty()).then(|| s[0] == t[0]);
    }
    match (c.tag(), c.fields(), d.fields()) {
        (0, Some([x]), Some([y])) => str_eq(x, y),
        (2, Some([x]), Some([y])) => names_eq(x, y).ok(),
        (3, Some([x]), Some([y])) => x.nat_eq(y),
        _ => None,
    }
}

/// The entries of two `KVMap`s, lists of pairs of a name and a value, the same in order, as
/// `expr_eq_fn.cpp` compares them.
fn kvmap_eq<'a, T: Term<'a>>(mut a: T, mut b: T) -> Option<bool> {
    let mut known = true;
    loop {
        match (is_nil(a), is_nil(b)) {
            (true, true) => return known.then_some(true),
            (false, false) => {}
            _ => return Some(false),
        }
        let (c, d) = (a.ctor_view()?, b.ctor_view()?);
        let (1, 1, Some([e, xs]), Some([e2, ys])) = (c.tag(), d.tag(), c.fields(), d.fields()) else { return None };
        let (c, d) = (e.ctor_view()?, e2.ctor_view()?);
        let (0, 0, Some([k, v]), Some([k2, v2])) = (c.tag(), d.tag(), c.fields(), d.fields()) else { return None };
        match (names_eq(k, k2).ok()?, data_value_eq(v, v2)) {
            (false, _) | (_, Some(false)) => return Some(false),
            (_, None) => known = false,
            _ => {}
        }
        (a, b) = (xs, ys);
    }
}

impl ExprEq {
    fn expr<'a, T: Term<'a>>(&mut self, a: T, b: T) -> Option<bool> {
        match T::files(a, b) {
            Some((a, b)) => self.expr_of(a, b),
            None => self.expr_of(a, b),
        }
    }

    fn expr_of<'a, T: Term<'a>>(&mut self, a: T, b: T) -> Option<bool> {
        let (c, d) = (a.ctor_view()?, b.ctor_view()?);
        let (i, j, hs, ht) = (c.id(), d.id(), c.data(), d.data());
        if i == j && i != 0 {
            return Some(true);
        }
        if !same_data(hs, ht)? || c.tag() != d.tag() {
            return Some(false);
        }
        // The approximate depth, as `exprEqAux` in `LeanMachine/Support.lean` decides.
        if hs[4] >= 6 && i != 0 && j != 0 && !self.seen.get_or_insert_with(Default::default).insert((i, j)) {
            return Some(true);
        }
        let byte = |s: &[u8], k: usize| s.get(k).copied();
        match c.tag() {
            0 => {
                let ([x], [y]) = (c.fields()?, d.fields()?);
                x.nat_eq(y)
            }
            1 | 2 => {
                let ([x], [y]) = (c.fields()?, d.fields()?);
                name_eqv(x, y)
            }
            3 => {
                let ([x], [y]) = (c.fields()?, d.fields()?);
                level_eq(x, y)
            }
            4 => {
                let ([n, us], [m, vs]) = (c.fields()?, d.fields()?);
                all!(name_eqv(n, m), levels_eq(us, vs))
            }
            5 => {
                let ([f, x], [g, y]) = (c.fields()?, d.fields()?);
                all!(self.expr(x, y), self.expr(f, g))
            }
            6 | 7 => {
                let ([n, d, e], [n2, d2, e2]) = (c.fields()?, d.fields()?);
                if self.binders && !(name_eqv(n, n2)? && byte(hs, 8) == byte(ht, 8)) {
                    return Some(false);
                }
                all!(self.expr(d, d2), self.expr(e, e2))
            }
            8 => {
                let ([n, ty, v, e], [n2, ty2, v2, e2]) = (c.fields()?, d.fields()?);
                if byte(hs, 8) != byte(ht, 8) || self.binders && !name_eqv(n, n2)? {
                    return Some(false);
                }
                all!(self.expr(ty, ty2), self.expr(v, v2), self.expr(e, e2))
            }
            9 => {
                let ([x], [y]) = (c.fields()?, d.fields()?);
                literal_eq(x, y)
            }
            10 => {
                let ([m, e], [m2, e2]) = (c.fields()?, d.fields()?);
                if !self.expr(e, e2)? {
                    return Some(false);
                }
                match (m.ctor_view(), m2.ctor_view()) {
                    (Some(k), Some(k2)) if k.id() == k2.id() && k.id() != 0 => Some(true),
                    _ => kvmap_eq(m, m2),
                }
            }
            11 => {
                let ([n, x, e], [n2, y, e2]) = (c.fields()?, d.fields()?);
                all!(name_eqv(n, n2), x.nat_eq(y), self.expr(e, e2))
            }
            _ => None,
        }
    }
}

/// What Lean reads at a position that is not the start of a character.
const DEFAULT_CHAR: char = 'A';

fn char_at(s: &str, p: usize) -> Option<char> {
    s.get(p..).and_then(|t| t.chars().next())
}
fn next(s: &str, p: usize) -> usize {
    p + char_at(s, p).unwrap_or(DEFAULT_CHAR).len_utf8()
}
fn chr(c: char) -> Val {
    Val::num(Ty::U32, c as u64)
}

fn extract(s: &str, b: usize, e: usize) -> &str {
    if b >= e || b >= s.len() || !s.is_char_boundary(b) {
        return "";
    }
    if e < s.len() && s.is_char_boundary(e) {
        &s[b..e]
    } else {
        &s[b..]
    }
}

/// The position after the one that is too large to represent here.
fn far_position(v: &Val, op: Bin) -> Option<Res<Val>> {
    matches!(v.small_nat(), Ok(None)).then(|| nat_bin(op, v, &Val::Nat(1)))
}

enum Kind {
    Int(Ty),
    Float,
    Float32,
}

fn scalar_kind(v: &Val) -> Res<(Kind, usize)> {
    let n = v.small_nat()?.unwrap_or(u64::MAX);
    match n {
        0..=4 => ty(n as u8).map(|t| (Kind::Int(t), t.bytes())).ok_or(Trap::outOfRange),
        5 => Ok((Kind::Float, 8)),
        6 => Ok((Kind::Float32, 4)),
        _ => Err(Trap::outOfRange),
    }
}

/// The view of a constructor, with or without an object.
#[inline]
fn ctor_of(v: &Val) -> Res<Ctor<'_>> {
    match v.v() {
        V::Enum(t) => Ok(Ctor::number(t as u32)),
        _ => v.as_ctor().ok_or(Trap::notCtor),
    }
}

/// How Lean's runtime would store a value, as `shapeOf` in `Prim.lean` says.
fn shape(x: &Val) -> Val {
    let x = &*x.view();
    let boxed = |n: u64| Val::plain(0, vec![Val::Nat(n.wrapping_mul(2) + 1)]);
    let scalars = |b: &[u8]| Val::plain(1, vec![Val::Nat(0), Val::array(vec![]), Val::Bytes(b.to_vec())]);
    let other = |kind: &str| Val::plain(7, vec![Val::str(kind.into())]);
    match x.v() {
        V::Nat(n) if n < 1 << 63 => boxed(n),
        V::Nat(_) | V::BigNat(_) => Val::plain(5, vec![x.clone()]),
        V::Int(n) if (-(1 << 31)..1 << 31).contains(&n) => boxed(n as u32 as u64),
        V::Int(n) => Val::plain(if n < 0 { 6 } else { 5 }, vec![Val::Nat(n.unsigned_abs())]),
        V::BigInt(b) => Val::plain(if b.0 { 6 } else { 5 }, vec![Val::big_nat(b.1.clone())]),
        V::U8(n) | V::U16(n) | V::U32(n) => boxed(n),
        V::U64(n) | V::Usize(n) | V::Float(n) => scalars(&n.to_le_bytes()),
        V::Float32(n) => scalars(&(n as u32).to_le_bytes()),
        V::Enum(t) => boxed(t),
        V::Erased(_) => boxed(0),
        V::Str(_) => Val::plain(4, vec![x.clone()]),
        V::Array(_) => Val::plain(2, vec![x.clone()]),
        V::Bytes(_) => Val::plain(3, vec![x.clone()]),
        V::Clo(_) => other("a closure"),
        V::Ref(_) => other("a reference"),
        V::Cell(_) => other("a task or promise"),
        V::Thunk(_) => other("a thunk"),
        _ => match x.as_ctor() {
            Some(c) if c.len() == 0 && c.data.is_empty() => boxed(c.tag as u64),
            Some(c) => Val::plain(
                1,
                vec![Val::Nat(c.tag as u64), Val::array((0..c.len()).map(|i| c.field(i).val()).collect()), Val::Bytes(c.data.to_vec())],
            ),
            None => other("a task or promise"),
        },
    }
}

/// An operation that only looks at its arguments.
#[inline(always)]
pub fn look(p: Prim, args: &[&Val]) -> Res<Val> {
    match *args {
        [x] => look1(p, x),
        [x, y] => look2(p, x, y),
        [x, y, z] => look3(p, x, y, z),
        [x, kind, word, offset] if p == Prim::ObjScalar => {
            let c = ctor_of(x)?;
            let (kind, width) = scalar_kind(kind)?;
            let n = read_bytes(c.data, scalar_at(c.len(), word.pos()?, offset.pos()?)?, width)?;
            Ok(match kind {
                Kind::Int(ty) => Val::num(ty, n),
                Kind::Float => Val::Float(n),
                Kind::Float32 => Val::Float32(n),
            })
        }
        [x, y, i, j, n] if p == Prim::StrMemEq => {
            let (a, b) = (x.as_str()?.as_bytes(), y.as_str()?.as_bytes());
            let (i, j, n) = (i.pos()?, j.pos()?, n.pos()?);
            let part = |s: &[u8], i: usize| i.checked_add(n).is_some_and(|e| e <= s.len());
            if part(a, i) && part(b, j) {
                Ok(Val::bool(a[i..i + n] == b[j..j + n]))
            } else {
                Err(Trap::outOfRange)
            }
        }
        _ => Err(Trap::primArity),
    }
}

#[inline(always)]
pub fn look1(p: Prim, x: &Val) -> Res<Val> {
    use Prim::*;
    Ok(match p {
        NatLog2 => {
            let mut s = [0];
            Val::Nat(big::bits(x.nat_digits(&mut s)?).saturating_sub(1) as u64)
        }
        NatPred => nat_bin(Bin::Sub, x, &Val::Nat(1))?,
        IntOfNat => {
            let mut s = [0];
            Val::big_int(false, x.nat_digits(&mut s)?.to_vec())
        }
        IntNegSucc => {
            let mut s = [0];
            Val::big_int(true, big::add(x.nat_digits(&mut s)?, &[1]))
        }
        IntNeg => {
            let (s, n) = int_digits(x)?;
            Val::big_int(!s, n)
        }
        IntNatAbs => Val::big_nat(int_digits(x)?.1),
        UIntNot(ty) => Val::wrap(ty, !x.uint(ty)?),
        UIntNeg(ty) => Val::wrap(ty, x.uint(ty)?.wrapping_neg()),
        UIntLog2(ty) => Val::wrap(ty, x.uint(ty)?.checked_ilog2().unwrap_or(0) as u64),
        UIntOfNat(ty) => match x.v() {
            V::BigNat(b) => Val::wrap(ty, b[0]),
            _ => Val::wrap(ty, x.small_nat()?.unwrap_or(0)),
        },
        UIntToNat(ty) => Val::Nat(x.uint(ty)?),
        UIntCast(a, b) => Val::wrap(b, x.uint(a)?),
        SIntOfInt(ty) => Val::wrap(ty, low_bits(x)?),
        SIntToInt(ty) => Val::Int(signed(ty, x.uint(ty)?)),
        FloatNeg => Val::float(-x.f64()?),
        FloatIsNaN => Val::bool(x.f64()?.is_nan()),
        FloatIsInf => Val::bool(x.f64()?.is_infinite()),
        FloatOfBits => Val::float(f64::from_bits(x.uint(Ty::U64)?)),
        FloatToBits => {
            let v = Val::float(x.f64()?);
            match v.v() {
                V::Float(b) => Val::num(Ty::U64, b),
                _ => v,
            }
        }
        FloatToString => Val::str(format!("{:.6}", x.f64()?)),
        FloatToU64 => Val::num(Ty::U64, x.f64()? as u64),
        FloatOfU64 => Val::float(x.uint(Ty::U64)? as f64),
        FloatRound => Val::float(x.f64()?.round()),
        Float32Neg => Val::float32(-x.f32()?),
        Float32OfBits => Val::float32(f32::from_bits(x.uint(Ty::U32)? as u32)),
        Float32ToBits => {
            let v = Val::float32(x.f32()?);
            match v.v() {
                V::Float32(b) => Val::num(Ty::U32, b),
                _ => v,
            }
        }
        Float32OfU64 => Val::float32(x.uint(Ty::U64)? as f32),
        Tag => match x.v() {
            V::BigNat(_) => x.clone(),
            _ => Val::Nat(x.branch()?),
        },
        PromiseResult => match x.v() {
            // In compiled programs there is something else in it, as a second field.
            V::C(o) if o.info().tag() == PROMISE && matches!(o.len(), 1 | 2) => o.fields()[0].clone(),
            _ => return Err(Trap::notPromise),
        },
        FirstScalar => Val::num(Ty::U64, read_bytes(ctor_of(x)?.data, 0, 8)?),
        Shape => shape(x),
        StrOfList => Val::str(x.list()?.iter().map(Val::char).collect::<Res<String>>()?),
        StrLength => Val::Nat(x.as_str()?.chars().count() as u64),
        StrByteSize => Val::Nat(x.as_str()?.len() as u64),
        StrHash => Val::num(Ty::U64, hash_bytes(x.as_str()?.as_bytes(), 11)),
        StrOfUSize => Val::str(x.uint(Ty::Usize)?.to_string()),
        StrToBytes => Val::Bytes(x.as_str()?.as_bytes().to_vec()),
        StrOfBytes => match String::from_utf8(x.as_bytes()?.to_vec()) {
            Ok(s) => Val::str(s),
            Err(_) => return Err(Trap::outOfRange),
        },
        ArrOfList => Val::array(x.list()?),
        ArrToList => Val::of_list(&x.as_array()?.to_vec()),
        ArrEmpty => {
            // Only a hint of how large the array will get.
            x.small_nat()?;
            Val::array(vec![])
        }
        ArrSize => Val::Nat(x.as_array()?.len() as u64),
        ArrUSize => Val::num(Ty::Usize, x.as_array()?.len() as u64),
        BytesOfArray => {
            let bytes: Res<Vec<u8>> = x.as_array()?.iter().map(|v| Ok(v.uint(Ty::U8)? as u8)).collect();
            Val::Bytes(bytes?)
        }
        BytesEmpty => {
            x.small_nat()?;
            Val::Bytes(vec![])
        }
        BytesSize => Val::Nat(x.as_bytes()?.len() as u64),
        BytesValid => Val::bool(std::str::from_utf8(x.as_bytes()?).is_ok()),
        _ => return Err(Trap::primArity),
    })
}

#[inline(always)]
pub fn look2(p: Prim, x: &Val, y: &Val) -> Res<Val> {
    use Prim::*;
    Ok(match p {
        NatBin(op) => nat_bin(op, x, y)?,
        NatCmp(op) => op.of(nat_cmp(x, y)?),
        UIntBin(ty, op) => Val::wrap(ty, uint_bin(ty, op, x.uint(ty)?, y.uint(ty)?)),
        UIntCmp(ty, op) => op.of(x.uint(ty)?.cmp(&y.uint(ty)?)),
        IntBin(op) => int_bin(op, x, y)?,
        IntCmp(op) => op.of(int_cmp(x, y)?),
        SIntBin(ty, op) => sint_bin(ty, op, x.uint(ty)?, y.uint(ty)?),
        SIntCmp(ty, op) => op.of(signed(ty, x.uint(ty)?).cmp(&signed(ty, y.uint(ty)?))),
        FloatBin(op) => Val::float(float_bin(op, x.f64()?, y.f64()?)),
        FloatPow => Val::float(x.f64()?.powf(y.f64()?)),
        FloatCmp(op) => {
            let (x, y) = (x.f64()?, y.f64()?);
            Val::bool(match op {
                Cmp::Eq => x == y,
                Cmp::Lt => x < y,
                Cmp::Le => x <= y,
            })
        }
        Float32Bin(op) => Val::float32(float_bin(op, x.f32()?, y.f32()?)),
        BoolAnd | BoolOr => {
            // Both are checked, even if the first decides the result.
            let (x, y) = (x.uint(Ty::U8)? != 0, y.uint(Ty::U8)? != 0);
            Val::bool(if p == BoolAnd { x && y } else { x || y })
        }
        MixHash => Val::num(Ty::U64, mix_hash(x.uint(Ty::U64)?, y.uint(Ty::U64)?)),
        MixHash32 => Val::num(Ty::U32, mix_hash32(x.uint(Ty::U32)? as u32, y.uint(Ty::U32)? as u32) as u64),
        NameEq => Val::bool(name_eq(x, y)?),
        ExprEq(binders) => Val::num(Ty::U8, expr_eq(binders, x, y)),
        ObjField => ctor_of(x)?.get(y.pos()?).map(B::val).ok_or(Trap::fieldOutOfRange)?,
        StrEq => Val::bool(x.as_str()? == y.as_str()?),
        StrLt => Val::bool(x.as_str()? < y.as_str()?),
        StrCompare => Val::num(Ty::U8, (x.as_str()?.cmp(y.as_str()?) as i8 + 1) as u64),
        StrGet => {
            let p = y.pos()?;
            chr(char_at(x.as_str()?, p).unwrap_or(DEFAULT_CHAR))
        }
        StrGetOpt => {
            let p = y.pos()?;
            match char_at(x.as_str()?, p) {
                None => Val::Enum(0),
                Some(c) => Val::plain(1, vec![chr(c)]),
            }
        }
        StrNext => {
            let s = {
                y.pos()?;
                x.as_str()?
            };
            match y.small_nat()? {
                Some(p) if p < s.len() as u64 => Val::Nat(next(s, p as usize) as u64),
                _ => nat_bin(Bin::Add, y, &Val::Nat(1))?,
            }
        }
        StrPrev => {
            let p = y.pos()?;
            let s = x.as_str()?;
            if let Some(r) = far_position(y, Bin::Sub) {
                return r;
            }
            if p == 0 {
                Val::Nat(0)
            } else if p > s.len() {
                Val::Nat(p as u64 - 1)
            } else {
                let mut i = p - 1;
                while !s.is_char_boundary(i) {
                    i -= 1;
                }
                Val::Nat(i as u64)
            }
        }
        StrAtEnd => {
            let p = y.pos()?;
            Val::bool(p >= x.as_str()?.len())
        }
        StrIsValidPos => {
            let p = y.pos()?;
            Val::bool(x.as_str()?.is_char_boundary(p))
        }
        StrGetFast => {
            let (s, p) = (x.as_str()?, y.pos()?);
            if p >= s.len() {
                return Err(Trap::outOfRange);
            }
            chr(char_at(s, p).unwrap_or(DEFAULT_CHAR))
        }
        StrNextFast => {
            let (s, p) = (x.as_str()?, y.pos()?);
            if p >= s.len() {
                return Err(Trap::outOfRange);
            }
            Val::Nat(next(s, p) as u64)
        }
        StrGetByte(ty) => {
            let (s, i) = (x.as_str()?, y.index(ty)?);
            Val::num(Ty::U8, *s.as_bytes().get(i).ok_or(Trap::outOfRange)? as u64)
        }
        ArrGet(ty) => {
            let (xs, i) = (x.as_array()?, y.index(ty)?);
            xs.get(i).map(B::val).ok_or(Trap::outOfRange)?
        }
        BytesGet(ty) => {
            let (xs, i) = (x.as_bytes()?, y.index(ty)?);
            Val::num(Ty::U8, *xs.get(i).ok_or(Trap::outOfRange)? as u64)
        }
        BytesGetD => {
            let (xs, i) = (x.as_bytes()?, y.pos()?);
            Val::num(Ty::U8, xs.get(i).copied().unwrap_or(0) as u64)
        }
        _ => return Err(Trap::primArity),
    })
}

#[inline(always)]
pub fn look3(p: Prim, x: &Val, y: &Val, z: &Val) -> Res<Val> {
    use Prim::*;
    Ok(match p {
        NatPowMod => {
            let (mut s, mut t, mut u) = ([0], [0], [0]);
            let (a, n, m) = (x.nat_digits(&mut s)?, y.nat_digits(&mut t)?, z.nat_digits(&mut u)?);
            Val::big_nat(big::pow_mod(a, n, m))
        }
        StrExtract => {
            let b = y.pos()?;
            let s = x.as_str()?;
            Val::str(extract(s, b, z.pos()?).to_string())
        }
        StrExtractFast => {
            let (s, b, e) = (x.as_str()?, y.pos()?, z.pos()?);
            if !s.is_char_boundary(b) || !s.is_char_boundary(e) {
                return Err(Trap::outOfRange);
            }
            Val::str(extract(s, b, e).to_string())
        }
        _ => return Err(Trap::primArity),
    })
}

/// An operation that takes its arguments, and updates the first in place if nothing else
/// refers to it. It may leave anything in `args`.
#[inline(always)]
pub fn consume(p: Prim, args: &mut [Val]) -> Res<Val> {
    use Prim::*;
    use std::mem::{replace, take};
    match (p, args) {
        (ArrPush, [x, y]) => {
            x.array_mut()?.push(take(y));
            Ok(take(x))
        }
        (ArrSet(ty), [x, y, z]) => {
            let i = {
                x.as_array()?;
                y.index(ty)?
            };
            let slot = x.array_mut()?.get_mut(i).ok_or(Trap::outOfRange)?;
            replace(slot, take(z)).done();
            Ok(take(x))
        }
        (ArrSetD, [x, y, z]) => {
            let i = {
                x.as_array()?;
                y.pos()?
            };
            if let Some(slot) = x.array_mut()?.get_mut(i) {
                replace(slot, take(z)).done();
            }
            Ok(take(x))
        }
        (ArrSwapD | ArrSwap, [x, y, z]) => {
            let n = x.as_array()?.len();
            let (i, j) = (y.pos()?, z.pos()?);
            if i < n && j < n {
                x.array_mut()?.swap(i, j);
            } else if p == ArrSwap {
                return Err(Trap::outOfRange);
            }
            Ok(take(x))
        }
        (ArrPop, [x]) => {
            x.array_mut()?.pop();
            Ok(take(x))
        }
        (ArrReplicate, [x, y]) => {
            let n = x.small_nat()?.filter(|n| *n < 1 << 36).ok_or(Trap::tooLarge)?;
            Ok(Val::array(vec![take(y); n as usize]))
        }
        (StrAppend, [x, y]) => {
            x.as_str()?;
            let t = y.as_str()?;
            x.str_mut()?.push_str(t);
            Ok(take(x))
        }
        (StrPush, [x, y]) => {
            x.as_str()?;
            let c = y.char()?;
            x.str_mut()?.push(c);
            Ok(take(x))
        }
        (StrSet, [x, y, z]) => {
            let i = y.pos()?;
            let old = char_at(x.as_str()?, i);
            let c = z.char()?;
            if let Some(old) = old {
                x.str_mut()?.replace_range(i..i + old.len_utf8(), c.encode_utf8(&mut [0; 4]));
            }
            Ok(take(x))
        }
        (BytesPush, [x, y]) => {
            x.as_bytes()?;
            let b = y.uint(Ty::U8)? as u8;
            x.bytes_mut()?.push(b);
            Ok(take(x))
        }
        (BytesSetD, [x, y, z]) => {
            x.as_bytes()?;
            let (i, b) = (y.pos()?, z.uint(Ty::U8)? as u8);
            if let Some(slot) = x.bytes_mut()?.get_mut(i) {
                *slot = b;
            }
            Ok(take(x))
        }
        (BytesCopySlice, [src, i, dst, j, n, exact]) => {
            src.as_bytes()?;
            let i = i.pos()?;
            dst.as_bytes()?;
            let (j, n) = (j.pos()?, n.pos()?);
            exact.uint(Ty::U8)?;
            let s = src.as_bytes()?;
            let part = &s[i.min(s.len())..i.saturating_add(n).min(s.len())];
            let d = dst.bytes_mut()?;
            let at = j.min(d.len());
            let end = j.saturating_add(n.min(s.len().saturating_sub(i))).min(d.len());
            d.splice(at..end, part.iter().copied());
            Ok(take(dst))
        }
        (Last(1), [x]) => Ok(take(x)),
        (Last(2), [_, y]) => Ok(take(y)),
        (ObjSetField, [x, y, z]) => {
            ctor_of(x)?;
            let i = y.pos()?;
            let slot = x.parts_mut().and_then(|(_, fs, _)| fs.get_mut(i)).ok_or(Trap::fieldOutOfRange)?;
            replace(slot, take(z)).done();
            Ok(take(x))
        }
        (ObjSetTag, [x, y]) => {
            ctor_of(x)?;
            let tag = y.small_nat()?.filter(|t| *t < 1 << 16).ok_or(Trap::tooLarge)? as u32;
            x.set_tag(tag)?;
            Ok(take(x))
        }
        (ObjSetScalar, [x, kind, word, offset, v]) => {
            let fields = ctor_of(x)?.len();
            let at = scalar_at(fields, word.pos()?, offset.pos()?)?;
            let width = scalar_kind(kind)?.1;
            match x.parts_mut() {
                Some((_, _, data)) => write_scalar(data, at, width, v)?,
                None => write_scalar(&mut [], at, width, v)?,
            }
            Ok(take(x))
        }
        _ => Err(Trap::primArity),
    }
}
