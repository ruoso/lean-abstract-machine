//! Values, as in `LeanMachine/Value.lean`. Every reader checks what it is given.

use crate::big::{self, Big};

/// Compiled programs run each of Lean's threads on one of the system's, though only one at a time.
/// Values move between them, so their reference counts have to be atomic. The interpreter doesn't
/// need that, and is faster without.
#[cfg(not(feature = "threads"))]
pub use std::rc::{Rc, Weak};
#[cfg(feature = "threads")]
pub use std::sync::{Arc as Rc, Weak};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    U8,
    U16,
    U32,
    U64,
    Usize,
}

impl Ty {
    #[inline]
    pub fn bits(self) -> u32 {
        self.bytes() as u32 * 8
    }
    #[inline]
    pub fn bytes(self) -> usize {
        match self {
            Ty::U8 => 1,
            Ty::U16 => 2,
            Ty::U32 => 4,
            Ty::U64 | Ty::Usize => 8,
        }
    }
    #[inline]
    pub fn mask(self) -> u64 {
        match self {
            Ty::U8 => 0xff,
            Ty::U16 => 0xffff,
            Ty::U32 => 0xffff_ffff,
            Ty::U64 | Ty::Usize => u64::MAX,
        }
    }
}

/// The names are those of `CoreTrap`.
#[derive(Clone, PartialEq, Debug)]
#[allow(non_camel_case_types)]
pub enum Trap {
    unboundVar,
    unknownFn,
    arityMismatch,
    notNat,
    notInt,
    notUInt,
    notFloat,
    notCtor,
    notClosure,
    notRef,
    notPromise,
    notArray,
    notString,
    notBytes,
    notThunk,
    notCell,
    notChar,
    fieldOutOfRange,
    noAlternative,
    unreachable,
    danglingRef,
    unknownJoin,
    primArity,
    outOfRange,
    deadlock,
    missing(Rc<str>),
    /// Machine tasks, which no Lean code uses.
    unsupported,
    /// More than this implementation can represent.
    tooLarge,
}
pub type Res<T> = Result<T, Trap>;

/// The bytes of a constructor's unboxed fields.
#[derive(Clone)]
pub enum Scalars {
    Few(u8, [u8; 14]),
    Many(Box<Vec<u8>>),
}

impl Scalars {
    pub const NONE: Scalars = Scalars::Few(0, [0; 14]);
    #[inline]
    pub fn zeros(n: usize) -> Scalars {
        if n <= 14 {
            Scalars::Few(n as u8, [0; 14])
        } else {
            Scalars::Many(Box::new(vec![0; n]))
        }
    }
    pub fn of(b: &[u8]) -> Scalars {
        let mut s = Scalars::zeros(b.len());
        s.bytes_mut().copy_from_slice(b);
        s
    }
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        match self {
            Scalars::Few(n, b) => &b[..*n as usize],
            Scalars::Many(b) => b,
        }
    }
    #[inline]
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        match self {
            Scalars::Few(n, b) => &mut b[..*n as usize],
            Scalars::Many(b) => b,
        }
    }
}

/// What every constructor has besides its fields.
#[derive(Clone)]
pub struct Head {
    /// The allocation number, and the tag in the lowest 16 bits.
    info: u64,
    pub scalars: Scalars,
}

impl Head {
    #[inline]
    pub fn new(tag: u32, id: u64, scalars: Scalars) -> Head {
        debug_assert!(tag < 1 << 16 && id < 1 << 48);
        Head { info: id << 16 | tag as u64, scalars }
    }
    #[inline]
    pub fn tag(&self) -> u32 {
        self.info as u16 as u32
    }
    #[inline]
    pub fn id(&self) -> u64 {
        self.info >> 16
    }
    #[inline]
    pub fn set_tag(&mut self, tag: u32) {
        self.info = self.id() << 16 | tag as u64
    }
}

/// `F` is an array of the fields, or a vector if there are many.
#[derive(Clone)]
pub struct Obj<F> {
    pub head: Head,
    pub fields: F,
}

pub struct Clo {
    pub f: u32,
    pub args: Vec<Val>,
}

/// Every variant has at most one field, of 8 bytes. So Rust passes a value in two registers, and
/// not in memory, which matters a lot for compiled programs.
#[derive(Default)]
pub enum Val {
    #[default]
    Erased,
    Nat(u64),
    /// At least 2^64.
    BigNat(Rc<Big>),
    Int(i64),
    /// Whether it is negative, and the size, for a number outside the range of `Int`.
    BigInt(Rc<(bool, Big)>),
    /// Fixed-width numbers: see `num` and `as_num`.
    U8(u64),
    U16(u64),
    U32(u64),
    U64(u64),
    Usize(u64),
    Float(u64),
    Float32(u64),
    /// A constructor without fields, scalars or allocation number.
    Enum(u64),
    C0(Rc<Obj<[Val; 0]>>),
    C1(Rc<Obj<[Val; 1]>>),
    C2(Rc<Obj<[Val; 2]>>),
    C3(Rc<Obj<[Val; 3]>>),
    C4(Rc<Obj<[Val; 4]>>),
    C5(Rc<Obj<[Val; 5]>>),
    C6(Rc<Obj<[Val; 6]>>),
    C7(Rc<Obj<[Val; 7]>>),
    C8(Rc<Obj<[Val; 8]>>),
    CN(Rc<Obj<Vec<Val>>>),
    Clo(Rc<Clo>),
    Ref(u64),
    Cell(u64),
    Thunk(u64),
    Str(Rc<String>),
    Array(Rc<Vec<Val>>),
    Bytes(Rc<Vec<u8>>),
}

const _: () = assert!(std::mem::size_of::<Val>() == 16);

impl Clone for Val {
    /// The values that take no memory are first, as code that is compiled in many places.
    #[inline(always)]
    fn clone(&self) -> Val {
        match self {
            Val::Nat(n) => Val::Nat(*n),
            Val::Enum(t) => Val::Enum(*t),
            Val::U8(n) => Val::U8(*n),
            Val::U64(n) => Val::U64(*n),
            _ => self.share(),
        }
    }
}

impl Val {
    #[inline(never)]
    fn share(&self) -> Val {
        match self {
            Val::Erased => Val::Erased,
            Val::Nat(n) => Val::Nat(*n),
            Val::BigNat(x) => Val::BigNat(x.clone()),
            Val::Int(n) => Val::Int(*n),
            Val::BigInt(x) => Val::BigInt(x.clone()),
            Val::U8(n) => Val::U8(*n),
            Val::U16(n) => Val::U16(*n),
            Val::U32(n) => Val::U32(*n),
            Val::U64(n) => Val::U64(*n),
            Val::Usize(n) => Val::Usize(*n),
            Val::Float(x) => Val::Float(*x),
            Val::Float32(x) => Val::Float32(*x),
            Val::Enum(t) => Val::Enum(*t),
            Val::C0(x) => Val::C0(x.clone()),
            Val::C1(x) => Val::C1(x.clone()),
            Val::C2(x) => Val::C2(x.clone()),
            Val::C3(x) => Val::C3(x.clone()),
            Val::C4(x) => Val::C4(x.clone()),
            Val::C5(x) => Val::C5(x.clone()),
            Val::C6(x) => Val::C6(x.clone()),
            Val::C7(x) => Val::C7(x.clone()),
            Val::C8(x) => Val::C8(x.clone()),
            Val::CN(x) => Val::CN(x.clone()),
            Val::Clo(x) => Val::Clo(x.clone()),
            Val::Ref(i) => Val::Ref(*i),
            Val::Cell(i) => Val::Cell(*i),
            Val::Thunk(i) => Val::Thunk(*i),
            Val::Str(x) => Val::Str(x.clone()),
            Val::Array(x) => Val::Array(x.clone()),
            Val::Bytes(x) => Val::Bytes(x.clone()),
        }
    }
    /// Forget this value. The same as `drop`, which is a call even for a number.
    #[inline(always)]
    pub fn done(self) {
        #[inline(never)]
        fn free(v: Val) {
            drop(v)
        }
        if self.is_flat() {
            std::mem::forget(self)
        } else {
            free(self)
        }
    }
    /// Whether this is one of the common values that own no memory.
    #[inline(always)]
    pub fn is_flat(&self) -> bool {
        self.as_num().is_some() || matches!(self, Val::Nat(_) | Val::Enum(_) | Val::Erased)
    }
}

/// Run `$e` with `$o` the object, whatever its number of fields.
#[macro_export]
macro_rules! object {
    ($v:expr, $o:ident => $e:expr, $other:expr) => {
        match $v {
            Val::C0($o) => $e,
            Val::C1($o) => $e,
            Val::C2($o) => $e,
            Val::C3($o) => $e,
            Val::C4($o) => $e,
            Val::C5($o) => $e,
            Val::C6($o) => $e,
            Val::C7($o) => $e,
            Val::C8($o) => $e,
            Val::CN($o) => $e,
            _ => $other,
        }
    };
}

/// The tag of the object that stands for a promise.
pub const PROMISE: u32 = 1000;

impl Val {
    /// A constructor with `n` fields, given by position.
    #[inline(always)]
    pub fn ctor(head: Head, n: usize, mut f: impl FnMut(usize) -> Val) -> Val {
        macro_rules! make {
            ($c:ident) => {
                Val::$c(Rc::new(Obj { head, fields: std::array::from_fn(&mut f) }))
            };
        }
        match n {
            0 => make!(C0),
            1 => make!(C1),
            2 => make!(C2),
            3 => make!(C3),
            4 => make!(C4),
            5 => make!(C5),
            6 => make!(C6),
            7 => make!(C7),
            8 => make!(C8),
            _ => Val::CN(Rc::new(Obj { head, fields: (0..n).map(f).collect() })),
        }
    }
    /// Without an allocation number.
    pub fn plain(tag: u32, fields: Vec<Val>) -> Val {
        if fields.is_empty() {
            return Val::Enum(tag as u64);
        }
        let mut it = fields.into_iter();
        Val::ctor(Head::new(tag, 0, Scalars::NONE), it.len(), |_| it.next().unwrap_or_default())
    }
    pub const UNIT: Val = Val::Enum(0);

    /// A fixed-width number, which has to fit.
    #[inline(always)]
    pub fn num(ty: Ty, n: u64) -> Val {
        match ty {
            Ty::U8 => Val::U8(n),
            Ty::U16 => Val::U16(n),
            Ty::U32 => Val::U32(n),
            Ty::U64 => Val::U64(n),
            Ty::Usize => Val::Usize(n),
        }
    }
    #[inline(always)]
    pub fn as_num(&self) -> Option<(Ty, u64)> {
        Some(match self {
            Val::U8(n) => (Ty::U8, *n),
            Val::U16(n) => (Ty::U16, *n),
            Val::U32(n) => (Ty::U32, *n),
            Val::U64(n) => (Ty::U64, *n),
            Val::Usize(n) => (Ty::Usize, *n),
            _ => return None,
        })
    }

    #[inline]
    pub fn bool(b: bool) -> Val {
        Val::U8(b as u64)
    }
    #[inline]
    pub fn wrap(ty: Ty, n: u64) -> Val {
        Val::num(ty, n & ty.mask())
    }
    pub fn big_nat(n: Big) -> Val {
        match n[..] {
            [] => Val::Nat(0),
            [x] => Val::Nat(x),
            _ => Val::BigNat(Rc::new(n)),
        }
    }
    pub fn big_int(neg: bool, n: Big) -> Val {
        match n[..] {
            [] => Val::Int(0),
            [x] if !neg && x < 1 << 63 => Val::Int(x as i64),
            [x] if neg && x <= 1 << 63 => Val::Int((x as i64).wrapping_neg()),
            _ => Val::BigInt(Rc::new((neg, n))),
        }
    }
    pub fn int128(n: i128) -> Val {
        match i64::try_from(n) {
            Ok(n) => Val::Int(n),
            Err(_) => {
                let m = n.unsigned_abs();
                Val::big_int(n < 0, big::norm(vec![m as u64, (m >> 64) as u64]))
            }
        }
    }
    /// Like Lean, with a single value that is not a number.
    pub fn float(x: f64) -> Val {
        Val::Float(if x.is_nan() { 0x7ff8 << 48 } else { x.to_bits() })
    }
    pub fn float32(x: f32) -> Val {
        Val::Float32(if x.is_nan() { 0x7fc0 << 16 } else { x.to_bits() as u64 })
    }
    pub fn str(s: String) -> Val {
        Val::Str(Rc::new(s))
    }
    pub fn array(xs: Vec<Val>) -> Val {
        Val::Array(Rc::new(xs))
    }

    /// Fields, tag, scalars and allocation number, if this is a constructor.
    #[inline]
    pub fn parts(&self) -> Option<(&Head, &[Val])> {
        object!(self, o => Some((&o.head, &o.fields[..])), None)
    }
    /// The same, to write to. Copies the object first if something else refers to it.
    #[inline]
    pub fn parts_mut(&mut self) -> Option<(&mut Head, &mut [Val])> {
        object!(self, o => { let o = Rc::make_mut(o); Some((&mut o.head, &mut o.fields[..])) }, None)
    }

    /// A copy of field `i`.
    #[inline]
    pub fn field(&self, i: usize) -> Res<Val> {
        match self {
            Val::Enum(_) => Err(Trap::fieldOutOfRange),
            _ => self.parts().ok_or(Trap::notCtor)?.1.get(i).cloned().ok_or(Trap::fieldOutOfRange),
        }
    }
    #[inline]
    pub fn set_field(&mut self, i: usize, v: Val) -> Res<()> {
        let fs = match self {
            Val::Enum(_) => return Err(Trap::fieldOutOfRange),
            x => x.parts_mut().ok_or(Trap::notCtor)?.1,
        };
        *fs.get_mut(i).ok_or(Trap::fieldOutOfRange)? = v;
        Ok(())
    }
    /// An unboxed field: `width` bytes at `offset` after word `word`.
    #[inline]
    pub fn scalar(&self, word: usize, offset: usize, width: usize) -> Res<u64> {
        let (h, fs) = self.parts().ok_or(Trap::notCtor)?;
        read_bytes(h.scalars.bytes(), scalar_at(fs.len(), word, offset)?, width)
    }
    #[inline]
    pub fn set_scalar(&mut self, word: usize, offset: usize, width: usize, v: &Val) -> Res<()> {
        let (h, fs) = self.parts_mut().ok_or(Trap::notCtor)?;
        let at = scalar_at(fs.len(), word, offset)?;
        write_scalar(h.scalars.bytes_mut(), at, width, v)
    }
    #[inline]
    pub fn set_tag(&mut self, tag: u32) -> Res<()> {
        match self {
            Val::Enum(t) => *t = tag as u64,
            x => x.parts_mut().ok_or(Trap::notCtor)?.0.set_tag(tag),
        }
        Ok(())
    }
    /// An element of this array, or `d` if there is none.
    #[inline]
    pub fn get_or(&self, i: &Val, d: &Val) -> Res<Val> {
        let xs = self.as_array()?;
        Ok(xs.get(i.pos()?).unwrap_or(d).clone())
    }

    /// An object's address is eight times its allocation number, and that of a tagged word is
    /// odd. Anything else gets a new number each time, so it is never equal to anything.
    pub fn addr(&self, ids: &mut u64) -> u64 {
        match self {
            Val::Enum(t) => 2 * t + 1,
            Val::Nat(n) | Val::U8(n) | Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) if *n < 1 << 63 => {
                2 * n + 1
            }
            Val::Erased => 1,
            _ => match self.parts() {
                Some((h, _)) if h.id() != 0 => 8 * h.id(),
                // Without an allocation number, but with scalars and no fields.
                Some((h, [])) => 2 * h.tag() as u64 + 1,
                _ => {
                    *ids += 1;
                    8 * *ids
                }
            },
        }
    }

    /// A constructor made from a tag, an array of fields and a number of scalar bytes.
    pub fn make(tag: &Val, fields: &Val, scalars: &Val, ids: &mut u64) -> Res<Val> {
        let fs = fields.as_array()?;
        let n = scalars.small_nat()?.filter(|n| *n < 1 << 16).ok_or(Trap::tooLarge)?;
        let tag = tag.small_nat()?.filter(|t| *t < 1 << 16).ok_or(Trap::tooLarge)?;
        *ids += 1;
        let head = Head::new(tag as u32, *ids, Scalars::zeros(n as usize));
        Ok(Val::ctor(head, fs.len(), |i| fs[i].clone()))
    }

    /// The tag to branch on. A number too large to be one has no alternative.
    #[inline]
    pub fn branch(&self) -> Res<u64> {
        match self {
            Val::Enum(n) | Val::U8(n) | Val::Nat(n) => Ok(*n),
            Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) => Ok(*n),
            Val::BigNat(_) => Ok(u64::MAX),
            _ => object!(self, o => Ok(o.head.tag() as u64), Err(Trap::notCtor)),
        }
    }

    /// A natural number, if it fits: `None` is a larger one.
    #[inline]
    pub fn small_nat(&self) -> Res<Option<u64>> {
        match self {
            Val::Nat(n) => Ok(Some(*n)),
            Val::Enum(t) => Ok(Some(*t)),
            Val::Erased => Ok(Some(0)),
            Val::BigNat(_) => Ok(None),
            Val::C0(o) => Ok(Some(o.head.tag() as u64)),
            _ => Err(Trap::notNat),
        }
    }
    /// A position, where all that are too large are the same.
    #[inline]
    pub fn pos(&self) -> Res<usize> {
        Ok(self.small_nat()?.map_or(usize::MAX, |n| n as usize))
    }
    /// The digits of a natural number.
    pub fn nat_digits<'a>(&'a self, small: &'a mut [u64; 1]) -> Res<&'a [u64]> {
        match self {
            Val::BigNat(b) => Ok(b),
            _ => {
                small[0] = self.small_nat()?.ok_or(Trap::notNat)?;
                Ok(if small[0] == 0 { &[] } else { small })
            }
        }
    }
    /// The same number as an integer value.
    #[inline]
    pub fn int(&self) -> Res<Val> {
        match self {
            Val::Int(_) | Val::BigInt(_) => Ok(self.clone()),
            Val::Nat(n) if *n < 1 << 63 => Ok(Val::Int(*n as u32 as i32 as i64)),
            Val::Nat(n) => Ok(Val::big_int(false, vec![*n])),
            Val::BigNat(b) => Ok(Val::big_int(false, (**b).clone())),
            _ => Err(Trap::notInt),
        }
    }
    #[cold]
    fn boxed(&self, ty: Ty) -> Res<u64> {
        match self {
            Val::Nat(n) if *n & !ty.mask() == 0 => Ok(*n),
            Val::C0(o) if o.head.tag() == 0 && ty.bytes() == 8 && o.head.scalars.bytes().len() == 8 => {
                read_bytes(o.head.scalars.bytes(), 0, 8)
            }
            _ => Err(Trap::notUInt),
        }
    }
    #[inline]
    pub fn uint(&self, ty: Ty) -> Res<u64> {
        match self.as_num() {
            Some((t, n)) if t == ty => Ok(n),
            Some(_) => Err(Trap::notUInt),
            None => self.boxed(ty),
        }
    }
    pub fn f64(&self) -> Res<f64> {
        match self {
            Val::Float(b) => Ok(f64::from_bits(*b)),
            _ => Ok(f64::from_bits(self.boxed(Ty::U64)?)),
        }
    }
    pub fn f32(&self) -> Res<f32> {
        match self {
            Val::Float32(b) => Ok(f32::from_bits(*b as u32)),
            _ => Err(Trap::notFloat),
        }
    }
    /// An index, which is a natural number unless a type is given.
    #[inline]
    pub fn index(&self, ty: Option<Ty>) -> Res<usize> {
        match ty {
            None => self.pos(),
            Some(ty) => Ok(self.uint(ty)? as usize),
        }
    }
    pub fn char(&self) -> Res<char> {
        char::from_u32(self.uint(Ty::U32)? as u32).ok_or(Trap::notChar)
    }
    #[inline]
    pub fn as_str(&self) -> Res<&str> {
        match self {
            Val::Str(s) => Ok(s),
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn as_array(&self) -> Res<&Vec<Val>> {
        match self {
            Val::Array(xs) => Ok(xs),
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn as_bytes(&self) -> Res<&Vec<u8>> {
        match self {
            Val::Bytes(xs) => Ok(xs),
            _ => Err(Trap::notBytes),
        }
    }
    /// The same three to write to, copied first if something else refers to them.
    #[inline]
    pub fn str_mut(&mut self) -> Res<&mut String> {
        match self {
            Val::Str(s) => Ok(Rc::make_mut(s)),
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn array_mut(&mut self) -> Res<&mut Vec<Val>> {
        match self {
            Val::Array(xs) => Ok(Rc::make_mut(xs)),
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn bytes_mut(&mut self) -> Res<&mut Vec<u8>> {
        match self {
            Val::Bytes(xs) => Ok(Rc::make_mut(xs)),
            _ => Err(Trap::notBytes),
        }
    }
    /// The elements of a Lean list.
    pub fn list(&self) -> Res<Vec<Val>> {
        let mut out = vec![];
        let mut v = self;
        loop {
            match v {
                Val::Enum(0) | Val::Nat(0) => return Ok(out),
                Val::C0(o) if o.head.tag() == 0 => return Ok(out),
                Val::C2(o) if o.head.tag() == 1 => {
                    out.push(o.fields[0].clone());
                    v = &o.fields[1];
                }
                _ => return Err(Trap::notCtor),
            }
        }
    }
    pub fn of_list(xs: &[Val]) -> Val {
        xs.iter().rev().fold(Val::Enum(0), |l, x| Val::plain(1, vec![x.clone(), l]))
    }
}

/// Little endian.
#[inline]
pub fn read_bytes(b: &[u8], at: usize, n: usize) -> Res<u64> {
    let b = at.checked_add(n).and_then(|end| b.get(at..end)).ok_or(Trap::fieldOutOfRange)?;
    match b {
        [x] => Ok(*x as u64),
        _ => match <[u8; 8]>::try_from(b) {
            Ok(b) => Ok(u64::from_le_bytes(b)),
            Err(_) => Ok(b.iter().rev().fold(0, |r, x| r << 8 | *x as u64)),
        },
    }
}

fn write_bytes(b: &mut [u8], at: usize, n: usize, v: u64) -> Res<()> {
    let b = at.checked_add(n).and_then(|end| b.get_mut(at..end)).ok_or(Trap::fieldOutOfRange)?;
    b.copy_from_slice(&v.to_le_bytes()[..n]);
    Ok(())
}

#[inline]
pub fn scalar_at(fields: usize, word: usize, offset: usize) -> Res<usize> {
    if fields <= word {
        Ok((word - fields).saturating_mul(8).saturating_add(offset))
    } else {
        Err(Trap::fieldOutOfRange)
    }
}

/// Write a scalar field that is `width` bytes wide.
pub fn write_scalar(b: &mut [u8], at: usize, width: usize, v: &Val) -> Res<()> {
    let fits = |ok: bool, e: Trap| if ok { Ok(()) } else { Err(e) };
    let n = match v {
        Val::U8(n) | Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) => {
            fits(v.as_num().is_some_and(|(ty, _)| ty.bytes() == width), Trap::notUInt)?;
            *n
        }
        Val::Float(n) => {
            fits(width == 8, Trap::notFloat)?;
            *n
        }
        Val::Float32(n) => {
            fits(width == 4, Trap::notFloat)?;
            *n
        }
        Val::Nat(n) => {
            fits(width >= 8 || *n >> (8 * width) == 0, Trap::notUInt)?;
            *n
        }
        Val::C0(o) if o.head.tag() == 0 && width == 8 && o.head.scalars.bytes().len() == 8 => {
            read_bytes(o.head.scalars.bytes(), 0, 8)?
        }
        _ => return Err(Trap::notUInt),
    };
    write_bytes(b, at, width, n)
}
