//! Values, as in `LeanMachine/Value.lean`. Every reader checks what it is given.

use crate::big::{self, Big};
use std::rc::Rc;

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

#[derive(Clone, Default)]
pub enum Val {
    #[default]
    Erased,
    Nat(u64),
    /// At least 2^64.
    BigNat(Rc<Big>),
    Int(i64),
    /// Whether it is negative, and the size, for a number outside the range of `Int`.
    BigInt(Rc<(bool, Big)>),
    UInt(Ty, u64),
    Float(u64),
    Float32(u32),
    /// A constructor without fields, scalars or allocation number.
    Enum(u32),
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
    Ref(u32),
    Cell(u32),
    Thunk(u32),
    Str(Rc<String>),
    Array(Rc<Vec<Val>>),
    Bytes(Rc<Vec<u8>>),
}

const _: () = assert!(std::mem::size_of::<Val>() == 16);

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
            return Val::Enum(tag);
        }
        let mut it = fields.into_iter();
        Val::ctor(Head::new(tag, 0, Scalars::NONE), it.len(), |_| it.next().unwrap_or_default())
    }
    pub const UNIT: Val = Val::Enum(0);

    #[inline]
    pub fn bool(b: bool) -> Val {
        Val::UInt(Ty::U8, b as u64)
    }
    #[inline]
    pub fn wrap(ty: Ty, n: u64) -> Val {
        Val::UInt(ty, n & ty.mask())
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
        Val::Float32(if x.is_nan() { 0x7fc0 << 16 } else { x.to_bits() })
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

    /// The tag to branch on. A number too large to be one has no alternative.
    #[inline]
    pub fn branch(&self) -> Res<u64> {
        match self {
            Val::Enum(t) => Ok(*t as u64),
            Val::UInt(_, n) | Val::Nat(n) => Ok(*n),
            Val::BigNat(_) => Ok(u64::MAX),
            _ => object!(self, o => Ok(o.head.tag() as u64), Err(Trap::notCtor)),
        }
    }

    /// A natural number, if it fits: `None` is a larger one.
    #[inline]
    pub fn small_nat(&self) -> Res<Option<u64>> {
        match self {
            Val::Nat(n) => Ok(Some(*n)),
            Val::Enum(t) => Ok(Some(*t as u64)),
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
        match self {
            Val::UInt(t, n) => {
                if *t == ty {
                    Ok(*n)
                } else {
                    Err(Trap::notUInt)
                }
            }
            _ => self.boxed(ty),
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
            Val::Float32(b) => Ok(f32::from_bits(*b)),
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
        Val::UInt(ty, n) => {
            fits(ty.bytes() == width, Trap::notUInt)?;
            *n
        }
        Val::Float(n) => {
            fits(width == 8, Trap::notFloat)?;
            *n
        }
        Val::Float32(n) => {
            fits(width == 4, Trap::notFloat)?;
            *n as u64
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
