//! Values, as in `LeanMachine/Value.lean`. Every reader checks what it is given.

use crate::big::{self, Big};
use crate::olean::{Kind, Region};

/// Compiled programs run Lean's threads at the same time, and they share values. So the reference
/// counts have to be atomic, and what can change has a lock: see `threads.rs`. The interpreter
/// runs one thread at a time. It is faster without all that, and keeps what can change in tables.
#[cfg(not(feature = "threads"))]
mod kinds {
    pub use std::rc::Rc;
    pub type Ref = u64;
    pub type Cell = u64;
    pub type Thunk = u64;
}
#[cfg(feature = "threads")]
mod kinds {
    pub use std::sync::Arc as Rc;
    pub type Ref = Rc<crate::threads::Slot>;
    pub type Cell = Rc<crate::threads::Cell>;
    pub type Thunk = Rc<crate::threads::Lazy>;
}
pub use kinds::Rc;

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
    /// The scalars of a new constructor: `n` bytes, with numbers of the given widths written at the
    /// given byte offsets.
    #[inline(always)]
    pub fn with<const N: usize>(n: usize, writes: [(usize, usize, u64); N]) -> Res<Scalars> {
        let mut s = Scalars::zeros(n);
        for (at, width, v) in writes {
            write_bytes(s.bytes_mut(), at, width, v)?;
        }
        Ok(s)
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

/// What a new constructor has besides its fields: see `Val::ctor`. The object keeps the tag and
/// the allocation number in its header (`Info`), and the scalars after its fields.
#[derive(Clone)]
pub struct Head {
    pub info: Info,
    pub scalars: Scalars,
}

impl Head {
    #[inline]
    pub fn new(tag: u32, id: u64, scalars: Scalars) -> Head {
        Head { info: Info::new(tag, id), scalars }
    }
    #[inline]
    pub fn tag(&self) -> u32 {
        self.info.tag()
    }
    #[inline]
    pub fn id(&self) -> u64 {
        self.info.id()
    }
}

pub use obj::Info;
/// An object of a constructor: its fields and scalars are in the same allocation as its header.
pub type Object = obj::Obj<Val>;

#[derive(Default)]
pub struct Clo {
    pub f: u32,
    pub args: Args,
}

const FEW: usize = 4;

/// What a closure holds. Most hold few values, which then need no memory of their own.
#[derive(Default)]
pub struct Args {
    n: u32,
    few: [Val; FEW],
    /// All of them, if there are more.
    more: Vec<Val>,
}

impl Args {
    /// `f` is called once for each position, in order.
    #[inline(always)]
    pub fn set(&mut self, n: usize, mut f: impl FnMut(usize) -> Val) {
        self.n = n as u32;
        if n <= FEW {
            self.few.iter_mut().take(n).enumerate().for_each(|(i, x)| *x = f(i));
        } else {
            self.more = (0..n).map(f).collect();
        }
    }
    #[inline(always)]
    pub fn slice_mut(&mut self) -> &mut [Val] {
        if self.n as usize <= FEW { &mut self.few[..self.n as usize] } else { &mut self.more }
    }
}

impl std::ops::Deref for Args {
    type Target = [Val];
    #[inline(always)]
    fn deref(&self) -> &[Val] {
        if self.n as usize <= FEW { &self.few[..self.n as usize] } else { &self.more }
    }
}

impl From<Vec<Val>> for Args {
    fn from(mut v: Vec<Val>) -> Args {
        let mut args = Args::default();
        args.set(v.len(), |i| std::mem::take(&mut v[i]));
        args
    }
}

/// The kinds of values that are immediate: in the word itself (`obj::Word::imm`). Those that do
/// not fit are boxed (`Wide`), with the same kind.
mod imm {
    pub const ERASED: u32 = 0;
    pub const ENUM: u32 = 1;
    pub const U8: u32 = 2;
    pub const U16: u32 = 3;
    pub const U32: u32 = 4;
    pub const U64: u32 = 5;
    pub const USIZE: u32 = 6;
    pub const INT: u32 = 7;
    pub const FLOAT: u32 = 8;
    pub const FLOAT32: u32 = 9;
    #[allow(dead_code)]
    pub const REF: u32 = 10;
    #[allow(dead_code)]
    pub const CELL: u32 = 11;
    #[allow(dead_code)]
    pub const THUNK: u32 = 12;
    #[allow(dead_code)]
    pub const HELD: u32 = 13;
    /// An object of a file: the number of its region (`olean::region`), and its place.
    pub const MAPPED: u32 = 14;
    /// Only boxed: a natural number of 2^63 or more that fits in 64 bits.
    pub const NAT: u32 = 15;
    /// The largest number in an immediate value, plus one.
    pub const LIMIT: u64 = 1 << 57;
}

/// What a boxed value is, other than a number: its tag (`obj::Word::boxed`).
mod tag {
    pub const ARRAY: u8 = 0;
    pub const STR: u8 = 1;
    pub const CLO: u8 = 2;
    pub const BYTES: u8 = 3;
    pub const BIG_NAT: u8 = 4;
    pub const BIG_INT: u8 = 5;
    #[cfg(feature = "threads")]
    pub const REF: u8 = 6;
    #[cfg(feature = "threads")]
    pub const CELL: u8 = 7;
    #[cfg(feature = "threads")]
    pub const THUNK: u8 = 8;
    #[cfg(feature = "threads")]
    pub const GUARD: u8 = 9;
}

/// A value: one word, as in Lean's runtime (`obj::Word`). Natural numbers below 2^63, and other
/// numbers that fit in 57 bits, are in the word; anything else is in an object that it refers to,
/// whose fields are values too. It is read with `v`, and made with the functions below that are
/// named after what it is (`Val::Nat`, `Val::Str` ...).
#[repr(transparent)]
pub struct Val(obj::Word<Val>);

const _: () = assert!(std::mem::size_of::<Val>() == 8 && std::mem::size_of::<Option<Val>>() == 8);

#[cfg(not(feature = "threads"))]
pub type RefV<'a> = u64;
#[cfg(feature = "threads")]
pub type RefV<'a> = &'a kinds::Ref;
#[cfg(not(feature = "threads"))]
pub type CellV<'a> = u64;
#[cfg(feature = "threads")]
pub type CellV<'a> = &'a kinds::Cell;
#[cfg(not(feature = "threads"))]
pub type ThunkV<'a> = u64;
#[cfg(feature = "threads")]
pub type ThunkV<'a> = &'a kinds::Thunk;

/// What a value is: `Val::v`.
#[derive(Clone, Copy)]
pub enum V<'a> {
    /// The number means nothing.
    Erased(u64),
    Nat(u64),
    /// A constructor without fields, scalars or allocation number.
    Enum(u64),
    /// Fixed-width numbers: see `Val::num` and `Val::as_num`.
    U8(u64),
    U16(u64),
    U32(u64),
    U64(u64),
    Usize(u64),
    Int(i64),
    Float(u64),
    Float32(u64),
    /// What a closure of a compiled program returns instead of an object that is only needed to say
    /// what its fields are. They are in `Rt::held`, and this is the allocation number.
    #[cfg(feature = "threads")]
    Held(u64),
    Ref(RefV<'a>),
    Cell(CellV<'a>),
    Thunk(ThunkV<'a>),
    /// Part of a promise.
    #[cfg(feature = "threads")]
    Guard(&'a Rc<crate::threads::Guard>),
    /// At least 2^64.
    BigNat(&'a Big),
    /// Whether it is negative, and the size, for a number outside the range of `Int`.
    BigInt(&'a (bool, Big)),
    Clo(&'a Clo),
    Str(&'a String),
    Array(&'a Vec<Val>),
    Bytes(&'a Vec<u8>),
    /// An object of a file, where it is: the file and the place of the object in it. It is never a
    /// number. See `olean.rs`.
    Mapped(&'static Region, u32),
    /// A constructor with fields, scalars or an allocation number.
    C(&'a Object),
}

impl Default for Val {
    #[inline(always)]
    fn default() -> Val {
        Val::ERASED
    }
}

impl Clone for Val {
    #[inline(always)]
    fn clone(&self) -> Val {
        Val(self.0.clone())
    }
}

#[allow(non_snake_case)]
impl Val {
    #[inline(always)]
    fn imm(kind: u32, n: u64) -> Val {
        match obj::Word::imm(kind, n) {
            Some(w) => Val(w),
            None => Val::wide(kind, n),
        }
    }
    #[inline(never)]
    fn wide(kind: u32, n: u64) -> Val {
        Val(obj::Word::wide(kind as u8, n))
    }
    #[inline(always)]
    fn heap<T: obj::Payload>(tag: u8, x: T) -> Val {
        Val(obj::Word::boxed(tag, x))
    }
    pub fn Erased(n: u64) -> Val {
        Val::imm(imm::ERASED, n)
    }
    #[inline(always)]
    pub fn Nat(n: u64) -> Val {
        match obj::Word::nat(n) {
            Some(w) => Val(w),
            None => Val::wide(imm::NAT, n),
        }
    }
    /// Tags are below 2^32, so this is always in the word.
    #[inline(always)]
    pub const fn Enum(n: u64) -> Val {
        Val(obj::Word::imm_const(imm::ENUM, n))
    }
    #[inline(always)]
    pub fn U8(n: u64) -> Val {
        Val::imm(imm::U8, n)
    }
    #[inline(always)]
    pub fn U16(n: u64) -> Val {
        Val::imm(imm::U16, n)
    }
    #[inline(always)]
    pub fn U32(n: u64) -> Val {
        Val::imm(imm::U32, n)
    }
    #[inline(always)]
    pub fn U64(n: u64) -> Val {
        Val::imm(imm::U64, n)
    }
    #[inline(always)]
    pub fn Usize(n: u64) -> Val {
        Val::imm(imm::USIZE, n)
    }
    /// In 57 bits if it fits, as two's complement.
    #[inline(always)]
    pub fn Int(n: i64) -> Val {
        if (-(imm::LIMIT as i64 / 2)..imm::LIMIT as i64 / 2).contains(&n) {
            Val::imm(imm::INT, n as u64 & (imm::LIMIT - 1))
        } else {
            Val::wide(imm::INT, n as u64)
        }
    }
    #[inline(always)]
    pub fn Float(bits: u64) -> Val {
        Val::imm(imm::FLOAT, bits)
    }
    #[inline(always)]
    pub fn Float32(bits: u64) -> Val {
        Val::imm(imm::FLOAT32, bits)
    }
    #[cfg(feature = "threads")]
    #[inline(always)]
    pub fn Held(n: u64) -> Val {
        Val::imm(imm::HELD, n)
    }
    #[cfg(not(feature = "threads"))]
    pub fn Ref(i: kinds::Ref) -> Val {
        Val::imm(imm::REF, i)
    }
    #[cfg(not(feature = "threads"))]
    pub fn Cell(i: kinds::Cell) -> Val {
        Val::imm(imm::CELL, i)
    }
    #[cfg(not(feature = "threads"))]
    pub fn Thunk(i: kinds::Thunk) -> Val {
        Val::imm(imm::THUNK, i)
    }
    #[cfg(feature = "threads")]
    pub fn Ref(r: kinds::Ref) -> Val {
        Val::heap(tag::REF, r)
    }
    #[cfg(feature = "threads")]
    pub fn Cell(r: kinds::Cell) -> Val {
        Val::heap(tag::CELL, r)
    }
    #[cfg(feature = "threads")]
    pub fn Thunk(r: kinds::Thunk) -> Val {
        Val::heap(tag::THUNK, r)
    }
    #[cfg(feature = "threads")]
    pub fn Guard(g: Rc<crate::threads::Guard>) -> Val {
        Val::heap(tag::GUARD, g)
    }
    pub fn BigNat(n: Big) -> Val {
        Val::heap(tag::BIG_NAT, n)
    }
    pub fn BigInt(n: (bool, Big)) -> Val {
        Val::heap(tag::BIG_INT, n)
    }
    pub fn Clo(c: Clo) -> Val {
        Val::heap(tag::CLO, c)
    }
    pub fn Str(s: String) -> Val {
        Val::heap(tag::STR, s)
    }
    pub fn Array(xs: Vec<Val>) -> Val {
        Val::heap(tag::ARRAY, xs)
    }
    pub fn Bytes(b: Vec<u8>) -> Val {
        Val::heap(tag::BYTES, b)
    }
    #[inline(always)]
    pub fn Mapped(r: &'static Region, at: u32) -> Val {
        Val::imm(imm::MAPPED, (r.index() as u64) << 32 | at as u64)
    }
    #[inline(always)]
    pub fn C(o: Object) -> Val {
        Val(obj::Word::from_obj(o))
    }

    /// What it is.
    #[inline(always)]
    pub fn v(&self) -> V<'_> {
        match self.0.is() {
            obj::Is::Nat(n) => V::Nat(n),
            obj::Is::Imm(k, n) => imm_v(k, n),
            obj::Is::Obj(o) => V::C(o),
            obj::Is::Wide(k, n) => wide_v(k as u32, n),
            obj::Is::Boxed(t) => self.boxed_v(t),
        }
    }
    #[inline(never)]
    fn boxed_v(&self, t: u8) -> V<'_> {
        let w = &self.0;
        let v = match t {
            tag::ARRAY => w.downcast::<Vec<Val>>().map(V::Array),
            tag::STR => w.downcast::<String>().map(V::Str),
            tag::CLO => w.downcast::<Clo>().map(V::Clo),
            tag::BYTES => w.downcast::<Vec<u8>>().map(V::Bytes),
            tag::BIG_NAT => w.downcast::<Big>().map(V::BigNat),
            tag::BIG_INT => w.downcast::<(bool, Big)>().map(V::BigInt),
            #[cfg(feature = "threads")]
            tag::REF => w.downcast::<kinds::Ref>().map(V::Ref),
            #[cfg(feature = "threads")]
            tag::CELL => w.downcast::<kinds::Cell>().map(V::Cell),
            #[cfg(feature = "threads")]
            tag::THUNK => w.downcast::<kinds::Thunk>().map(V::Thunk),
            #[cfg(feature = "threads")]
            tag::GUARD => w.downcast::<Rc<crate::threads::Guard>>().map(V::Guard),
            _ => None,
        };
        v.unwrap_or_else(|| unreachable!("a boxed value of the wrong type"))
    }
    /// A natural number below 2^63, which is in the word.
    #[inline(always)]
    pub fn as_nat(&self) -> Option<u64> {
        let w = self.0.bits();
        (w & 1 == 1).then_some(w >> 1)
    }
    /// A constructor without fields, which is in the word.
    #[inline(always)]
    pub fn as_enum(&self) -> Option<u64> {
        let w = self.0.bits();
        (w & 0x7f == (imm::ENUM as u64) << 2 | 2).then_some(w >> 7)
    }
    /// The closure it is.
    #[inline(always)]
    pub fn as_clo(&self) -> Option<&Clo> {
        self.0.downcast::<Clo>()
    }
    /// Whether it is boxed as a `T`.
    #[inline(always)]
    pub fn v_is<T: obj::Payload>(&self) -> bool {
        self.0.downcast::<T>().is_some()
    }
    /// The object of a constructor.
    #[inline(always)]
    pub fn as_obj(&self) -> Option<&Object> {
        self.0.as_obj()
    }
    #[inline(always)]
    pub fn as_obj_mut(&mut self) -> Option<&mut Object> {
        self.0.as_obj_mut()
    }
    /// What it is boxed as, to change, if nothing else refers to it.
    #[inline(always)]
    pub fn get_mut<T: obj::Payload>(&mut self) -> Option<&mut T> {
        self.0.downcast_mut::<T>()
    }
    /// The same, copied first if something else refers to it.
    #[inline(always)]
    pub fn make_mut<T: obj::Payload + Clone>(&mut self) -> Option<&mut T> {
        self.0.make_mut::<T>()
    }
    /// What it is boxed as, if nothing else refers to it.
    #[inline(always)]
    pub fn try_unwrap<T: obj::Payload>(self) -> Result<T, Val> {
        self.0.try_unwrap::<T>().map_err(Val)
    }
    /// The same as `clone`, but always a call. It is for functions with very many copies, which take
    /// long to compile otherwise: see `manyCopies` in `ToRust.lean`.
    #[inline(never)]
    pub fn dup(&self) -> Val {
        self.clone()
    }
    /// Whether two values are the same object, or the same immediate value.
    #[inline(always)]
    pub fn same(&self, other: &Val) -> bool {
        obj::Word::ptr_eq(&self.0, &other.0)
    }
    /// Where its object is, to tell objects apart while they are alive, or its bits.
    #[inline(always)]
    pub fn bits(&self) -> u64 {
        self.0.bits()
    }
}

/// The kind of immediate value of a fixed-width number.
#[inline(always)]
const fn num_kind(ty: Ty) -> u32 {
    match ty {
        Ty::U8 => imm::U8,
        Ty::U16 => imm::U16,
        Ty::U32 => imm::U32,
        Ty::U64 => imm::U64,
        Ty::Usize => imm::USIZE,
    }
}

#[inline(always)]
fn wide_v(k: u32, n: u64) -> V<'static> {
    match k {
        imm::NAT => V::Nat(n),
        imm::INT => V::Int(n as i64),
        _ => imm_v(k, n),
    }
}

#[inline(always)]
fn imm_v(k: u32, n: u64) -> V<'static> {
    match k {
        imm::ENUM => V::Enum(n),
        imm::U8 => V::U8(n),
        imm::U16 => V::U16(n),
        imm::U32 => V::U32(n),
        imm::U64 => V::U64(n),
        imm::USIZE => V::Usize(n),
        // Sign-extended from 57 bits.
        imm::INT => V::Int(((n << 7) as i64) >> 7),
        imm::FLOAT => V::Float(n),
        imm::FLOAT32 => V::Float32(n),
        #[cfg(not(feature = "threads"))]
        imm::REF => V::Ref(n),
        #[cfg(not(feature = "threads"))]
        imm::CELL => V::Cell(n),
        #[cfg(not(feature = "threads"))]
        imm::THUNK => V::Thunk(n),
        #[cfg(feature = "threads")]
        imm::HELD => V::Held(n),
        imm::MAPPED => V::Mapped(crate::olean::region((n >> 32) as u32), n as u32),
        _ => V::Erased(n),
    }
}

impl Val {
    /// Forget this value: the same as `drop`, without a call for one that has no object.
    #[inline(always)]
    pub fn done(self) {
        drop(self)
    }
    /// Whether this value owns no memory.
    #[inline(always)]
    pub fn is_flat(&self) -> bool {
        !self.0.is_ptr()
    }
}

/// Run `$e` with `$o` the object of a constructor.
#[macro_export]
macro_rules! object {
    ($v:expr, $o:ident => $e:expr, $other:expr) => {
        match $v.as_obj() {
            Some($o) => $e,
            None => $other,
        }
    };
}

/// The tag of the object that stands for a promise.
pub const PROMISE: u32 = 1000;

impl Val {
    /// A constructor with `n` fields, given by position.
    #[inline(always)]
    pub fn ctor(head: Head, n: usize, f: impl FnMut(usize) -> Val) -> Val {
        let data = head.scalars.bytes();
        let mut o = Object::new(head.info, n, data.len(), f);
        if !data.is_empty() {
            if let Some((_, _, s)) = o.get_mut() {
                s.copy_from_slice(data);
            }
        }
        Val::C(o)
    }
    /// Without an allocation number.
    pub fn plain(tag: u32, fields: Vec<Val>) -> Val {
        if fields.is_empty() {
            return Val::Enum(tag as u64);
        }
        let mut it = fields.into_iter();
        Val::ctor(Head::new(tag, 0, Scalars::NONE), it.len(), |_| it.next().unwrap_or_default())
    }
    pub const UNIT: Val = Val(obj::Word::imm_const(imm::ENUM, 0));
    pub const ERASED: Val = Val(obj::Word::imm_const(imm::ERASED, 0));

    /// A fixed-width number, which has to fit.
    #[inline(always)]
    pub fn num(ty: Ty, n: u64) -> Val {
        Val::imm(num_kind(ty), n)
    }
    #[inline(always)]
    pub fn as_num(&self) -> Option<(Ty, u64)> {
        Some(match self.v() {
            V::U8(n) => (Ty::U8, n),
            V::U16(n) => (Ty::U16, n),
            V::U32(n) => (Ty::U32, n),
            V::U64(n) => (Ty::U64, n),
            V::Usize(n) => (Ty::Usize, n),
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
            _ => Val::BigNat(n),
        }
    }
    pub fn big_int(neg: bool, n: Big) -> Val {
        match n[..] {
            [] => Val::Int(0),
            [x] if !neg && x < 1 << 63 => Val::Int(x as i64),
            [x] if neg && x <= 1 << 63 => Val::Int((x as i64).wrapping_neg()),
            _ => Val::BigInt((neg, n)),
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
        Val::Str(s)
    }
    pub fn array(xs: Vec<Val>) -> Val {
        Val::Array(xs)
    }

    /// The value as an object of its own: an object of a file is copied, but not what it refers to.
    /// For code that looks at few values, and would otherwise need a case for those of files.
    #[inline]
    pub fn view(&self) -> Tmp<'_> {
        match self.v() {
            V::Mapped(r, at) => Tmp::V(r.copy(at)),
            _ => Tmp::R(self),
        }
    }
    /// An object of a file is copied first, to write to it.
    #[inline(never)]
    fn unmap(&mut self) -> bool {
        if let V::Mapped(r, at) = self.v() {
            *self = r.copy(at);
            return true;
        }
        false
    }

    /// The tag and allocation number of a constructor that is an object of its own.
    #[inline(always)]
    fn head(&self) -> Option<Info> {
        object!(self, o => Some(o.info()), None)
    }
    /// Its tag, allocation number, fields and scalars.
    #[inline]
    fn parts(&self) -> Option<(Info, &[Val], &[u8])> {
        object!(self, o => Some((o.info(), o.fields(), o.scalars())), None)
    }
    /// A constructor, wherever it is.
    #[inline]
    pub fn as_ctor(&self) -> Option<Ctor<'_>> {
        match self.parts() {
            Some((h, fs, data)) => Some(Ctor { tag: h.tag(), id: h.id(), data, fs: Fs::R(fs) }),
            // Mostly a constructor without fields: there is nothing to call for.
            None if self.is_flat() => self.mapped_ctor(),
            None => None,
        }
    }
    #[inline(never)]
    fn mapped_ctor(&self) -> Option<Ctor<'static>> {
        let V::Mapped(r, at) = self.v() else { return None };
        Ctor::mapped(r, at)
    }
    /// The same, to write to. Copies the object first if something else refers to it.
    #[inline]
    pub fn parts_mut(&mut self) -> Option<(&mut Info, &mut [Val], &mut [u8])> {
        if self.as_obj().is_some() {
            return self.as_obj_mut().map(|o| o.make_mut());
        }
        self.mapped_parts_mut()
    }
    #[inline(never)]
    fn mapped_parts_mut(&mut self) -> Option<(&mut Info, &mut [Val], &mut [u8])> {
        if !self.unmap() {
            return None;
        }
        self.parts_mut()
    }

    /// Field `i`, which is in this value, or stands for itself.
    #[inline(always)]
    pub fn field_ref(&self, i: usize) -> Res<B<'_>> {
        let here = match self.as_obj() {
            Some(o) => o.fields().get(i).map(B::R),
            None => None,
        };
        match here.or_else(|| self.field_of_many(i)) {
            Some(v) => Ok(v),
            None => Err(self.no_field()),
        }
    }
    #[inline(never)]
    fn field_of_many(&self, i: usize) -> Option<B<'_>> {
        match self.v() {
            V::Mapped(r, at) => mapped_field(r, at, i),
            _ => None,
        }
    }
    #[cold]
    pub(crate) fn no_field(&self) -> Trap {
        if matches!(self.v(), V::Enum(_)) || self.as_ctor().is_some() { Trap::fieldOutOfRange } else { Trap::notCtor }
    }
    /// How many references there are to what this one refers to, at least if there is only one. The
    /// count is at the same place in all of them, so this needs no jump table.
    #[cfg(feature = "threads")]
    #[inline(always)]
    pub(crate) fn count(&self) -> usize {
        self.0.count()
    }
    /// The object of a constructor.
    #[inline(always)]
    pub fn into_obj(self) -> Result<Object, Val> {
        self.0.into_obj().map_err(Val)
    }
    #[cfg(feature = "threads")]
    #[inline(always)]
    pub(crate) fn object(self) -> Result<Object, Val> {
        self.0.into_obj().map_err(Val)
    }
    /// Move the given fields out of this constructor, or copy them if something else refers to it.
    #[cfg(feature = "threads")]
    #[inline(never)]
    pub(crate) fn take_fields(&mut self, fields: &[usize], out: &mut [Val]) -> bool {
        if let Some(fs) = self.as_obj_mut().and_then(|o| o.get_mut().map(|(_, fs, _)| fs)) {
            return fields.iter().zip(out).all(|(i, v)| fs.get_mut(*i).map(|f| std::mem::swap(v, f)).is_some());
        }
        let Some(c) = self.as_ctor() else { return false };
        fields.iter().zip(out).all(|(i, v)| c.get(*i).map(|f| *v = f.val()).is_some())
    }
    /// A copy of field `i`.
    #[inline(always)]
    pub fn field(&self, i: usize) -> Res<Val> {
        Ok(self.field_ref(i)?.val())
    }
    #[inline]
    pub fn set_field(&mut self, i: usize, v: Val) -> Res<()> {
        if let V::Enum(_) = self.v() {
            return Err(Trap::fieldOutOfRange);
        }
        let fs = self.parts_mut().ok_or(Trap::notCtor)?.1;
        std::mem::replace(fs.get_mut(i).ok_or(Trap::fieldOutOfRange)?, v).done();
        Ok(())
    }
    /// An unboxed field: `width` bytes at `offset` after word `word`.
    #[inline(always)]
    pub fn scalar(&self, word: usize, offset: usize, width: usize) -> Res<u64> {
        // Nearly always the fields are all words before it, so `word` says which variant this is.
        match self.as_obj() {
            Some(o) if o.len() == word => read_bytes(o.scalars(), offset, width),
            _ => self.other_scalar(word, offset, width),
        }
    }
    #[inline(never)]
    fn other_scalar(&self, word: usize, offset: usize, width: usize) -> Res<u64> {
        let c = self.as_ctor().ok_or(Trap::notCtor)?;
        read_bytes(c.data, scalar_at(c.len(), word, offset)?, width)
    }
    #[inline(always)]
    pub fn set_scalar(&mut self, word: usize, offset: usize, width: usize, v: &Val) -> Res<()> {
        let (_, fs, data) = self.parts_mut().ok_or(Trap::notCtor)?;
        let at = scalar_at(fs.len(), word, offset)?;
        write_scalar(data, at, width, v)
    }
    #[inline]
    pub fn set_tag(&mut self, tag: u32) -> Res<()> {
        match self.v() {
            V::Enum(_) => *self = Val::Enum(tag as u64),
            _ => self.parts_mut().ok_or(Trap::notCtor)?.0.set_tag(tag),
        }
        Ok(())
    }
    /// An element of this array, or `d` if there is none.
    #[inline]
    pub fn at_or<'a>(&'a self, i: B<'_>, d: B<'a>) -> Res<B<'a>> {
        let xs = self.as_array()?;
        Ok(xs.get(i.pos()?).unwrap_or(d))
    }
    #[inline]
    pub fn get_or(&self, i: B<'_>, d: B<'_>) -> Res<Val> {
        self.at_or(i, d).map(B::val)
    }
    /// An element of this array.
    #[inline]
    pub fn at(&self, i: B<'_>) -> Res<B<'_>> {
        self.as_array()?.get(i.pos()?).ok_or(Trap::outOfRange)
    }
    #[inline]
    pub fn at_num(&self, i: u64) -> Res<B<'_>> {
        self.as_array()?.get(i as usize).ok_or(Trap::outOfRange)
    }

    /// An object's address is eight times its allocation number, and that of a tagged word is
    /// odd. Anything else gets a new number each time, so it is never equal to anything.
    #[inline(always)]
    pub fn addr(&self, ids: &mut u64) -> u64 {
        match self.head() {
            Some(h) if h.id() != 0 => 8 * h.id(),
            _ => self.other_addr(ids),
        }
    }
    #[inline(never)]
    fn other_addr(&self, ids: &mut u64) -> u64 {
        match self.v() {
            V::Enum(t) => 2 * t + 1,
            V::Nat(n) | V::U8(n) | V::U16(n) | V::U32(n) | V::U64(n) | V::Usize(n) if n < 1 << 63 => 2 * n + 1,
            V::Erased(_) => 1,
            _ => match self.as_ctor() {
                Some(c) if c.id != 0 => 8 * c.id,
                // Without an allocation number, but with scalars and no fields.
                Some(c) if c.len() == 0 => 2 * c.tag as u64 + 1,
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
        Ok(Val::ctor(head, fs.len(), |i| fs.get(i).map_or(Val::ERASED, B::val)))
    }

    /// The tag to branch on. A number too large to be one has no alternative.
    #[inline]
    pub fn branch(&self) -> Res<u64> {
        if let Some(o) = self.as_obj() {
            return Ok(o.info().tag() as u64);
        }
        // A natural number, or an immediate constructor or fixed-width number.
        let w = self.0.bits();
        if w & 1 == 1 {
            return Ok(w >> 1);
        }
        if w & 3 == 2 && (imm::ENUM as u64..=imm::USIZE as u64).contains(&(w >> 2 & 31)) {
            return Ok(w >> 7);
        }
        self.other_branch().ok_or(Trap::notCtor)
    }
    #[inline(never)]
    fn other_branch(&self) -> Option<u64> {
        match self.v() {
            V::U8(n) | V::Nat(n) | V::U16(n) | V::U32(n) | V::U64(n) | V::Usize(n) => Some(n),
            V::BigNat(_) => Some(u64::MAX),
            V::Mapped(..) => self.as_ctor().map(|c| c.tag as u64),
            _ => None,
        }
    }

    /// A natural number, if it fits: `None` is a larger one.
    #[inline]
    pub fn small_nat(&self) -> Res<Option<u64>> {
        if let Some(n) = self.as_nat() {
            return Ok(Some(n));
        }
        match self.v() {
            V::Nat(n) => Ok(Some(n)),
            V::Enum(t) => Ok(Some(t)),
            V::Erased(_) => Ok(Some(0)),
            V::BigNat(_) => Ok(None),
            V::C(o) if o.is_empty() => Ok(Some(o.info().tag() as u64)),
            V::Mapped(..) => match self.as_ctor() {
                Some(c) if c.len() == 0 => Ok(Some(c.tag as u64)),
                _ => Err(Trap::notNat),
            },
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
        match self.v() {
            V::BigNat(b) => Ok(b),
            _ => {
                small[0] = self.small_nat()?.ok_or(Trap::notNat)?;
                Ok(if small[0] == 0 { &[] } else { small })
            }
        }
    }
    /// The same number as an integer value.
    #[inline]
    pub fn int(&self) -> Res<Val> {
        match self.v() {
            V::Int(_) | V::BigInt(_) => Ok(self.clone()),
            V::Nat(n) if n < 1 << 63 => Ok(Val::Int(n as u32 as i32 as i64)),
            V::Nat(n) => Ok(Val::big_int(false, vec![n])),
            V::BigNat(b) => Ok(Val::big_int(false, b.clone())),
            _ => Err(Trap::notInt),
        }
    }
    #[cold]
    fn boxed(&self, ty: Ty) -> Res<u64> {
        match self.v() {
            V::Nat(n) if n & !ty.mask() == 0 => Ok(n),
            _ => match self.as_ctor() {
                Some(c) if c.tag == 0 && c.len() == 0 && ty.bytes() == 8 && c.data.len() == 8 => read_bytes(c.data, 0, 8),
                _ => Err(Trap::notUInt),
            },
        }
    }
    /// Mostly the number is in the word.
    #[inline(always)]
    pub fn uint(&self, ty: Ty) -> Res<u64> {
        let w = self.0.bits();
        if w & 0x7f == (num_kind(ty) as u64) << 2 | 2 {
            return Ok(w >> 7);
        }
        self.uint_other(ty)
    }
    #[inline(never)]
    fn uint_other(&self, ty: Ty) -> Res<u64> {
        match self.as_num() {
            Some((t, n)) if t == ty => Ok(n),
            Some(_) => Err(Trap::notUInt),
            None => self.boxed(ty),
        }
    }
    pub fn f64(&self) -> Res<f64> {
        match self.v() {
            V::Float(b) => Ok(f64::from_bits(b)),
            _ => Ok(f64::from_bits(self.boxed(Ty::U64)?)),
        }
    }
    pub fn f32(&self) -> Res<f32> {
        match self.v() {
            V::Float32(b) => Ok(f32::from_bits(b as u32)),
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
        if let Some(s) = self.0.downcast::<String>() {
            return Ok(s);
        }
        match self.v() {
            V::Mapped(r, at) => match r.kind_of(at) {
                Kind::Str(b) => Ok(r.str(b)),
                _ => Err(Trap::notString),
            },
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn as_array(&self) -> Res<Arr<'_>> {
        if let Some(xs) = self.0.downcast::<Vec<Val>>() {
            return Ok(Arr::R(xs));
        }
        match self.v() {
            V::Mapped(r, at) => match r.kind_of(at) {
                Kind::Array(n) => Ok(Arr::M(r, at, n)),
                _ => Err(Trap::notArray),
            },
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn as_bytes(&self) -> Res<&[u8]> {
        if let Some(xs) = self.0.downcast::<Vec<u8>>() {
            return Ok(xs);
        }
        match self.v() {
            V::Mapped(r, at) => match r.kind_of(at) {
                Kind::Bytes(b) => Ok(b),
                _ => Err(Trap::notBytes),
            },
            _ => Err(Trap::notBytes),
        }
    }
    /// The same three to write to, copied first if something else refers to them.
    #[inline]
    pub fn str_mut(&mut self) -> Res<&mut String> {
        if self.v_is::<String>() {
            return self.make_mut::<String>().ok_or(Trap::notString);
        }
        if self.unmap() {
            // The copy is not in the file.
            return self.str_mut();
        }
        Err(Trap::notString)
    }
    #[inline]
    pub fn array_mut(&mut self) -> Res<&mut Vec<Val>> {
        if self.v_is::<Vec<Val>>() {
            return self.make_mut::<Vec<Val>>().ok_or(Trap::notArray);
        }
        if self.unmap() {
            // The copy is not in the file.
            return self.array_mut();
        }
        Err(Trap::notArray)
    }
    #[inline]
    pub fn bytes_mut(&mut self) -> Res<&mut Vec<u8>> {
        if self.v_is::<Vec<u8>>() {
            return self.make_mut::<Vec<u8>>().ok_or(Trap::notBytes);
        }
        if self.unmap() {
            // The copy is not in the file.
            return self.bytes_mut();
        }
        Err(Trap::notBytes)
    }
    /// The elements of a Lean list.
    pub fn list(&self) -> Res<Vec<Val>> {
        let mut out = vec![];
        let mut v = B::R(self);
        loop {
            if matches!(v, B::N(0)) || matches!(v, B::R(x) if matches!(x.v(), V::Enum(0) | V::Nat(0))) {
                return Ok(out);
            }
            match v.as_ctor() {
                Some(c) if c.tag == 0 && c.len() == 0 => return Ok(out),
                Some(c) if c.tag == 1 && c.len() == 2 => {
                    out.push(c.field(0).val());
                    v = c.field(1);
                }
                _ => return Err(Trap::notCtor),
            }
        }
    }
    pub fn of_list(xs: &[Val]) -> Val {
        xs.iter().rev().fold(Val::Enum(0), |l, x| Val::plain(1, vec![x.clone(), l]))
    }
}

/// A value that something else holds, for as long as `'a`: a reference to it, or what stands for
/// it if it is in a file, or a number of a file. It is copied as a reference is. Compiled programs
/// pass borrowed values like this, so that the objects of files are used where they are.
#[derive(Clone, Copy)]
pub enum B<'a> {
    R(&'a Val),
    /// An object of a file, which may be a large number.
    M(&'static Region, u32),
    /// A natural number, as a file has one in a field.
    N(u64),
}

/// A value to read, which may have been made for the purpose.
pub enum Tmp<'a> {
    R(&'a Val),
    V(Val),
}

impl std::ops::Deref for Tmp<'_> {
    type Target = Val;
    #[inline(always)]
    fn deref(&self) -> &Val {
        match self {
            Tmp::R(v) => v,
            Tmp::V(v) => v,
        }
    }
}

/// Field `i` of the object of a file at `at`, if it is a constructor with as many.
#[inline]
fn mapped_field(r: &'static Region, at: u32, i: usize) -> Option<B<'static>> {
    match r.kind(at) {
        Kind::Ctor { n, .. } if i < n => Some(r.get(at, 8 + 8 * i)),
        _ => None,
    }
}

// Compiled programs use these everywhere. Only the case of a reference is in place: the others are
// calls, so that the code for objects of files is not copied into every function.
impl<'a> B<'a> {
    /// A natural number below 2^63, if it is one without a call.
    #[inline(always)]
    pub fn as_nat(self) -> Option<u64> {
        match self {
            B::R(v) => v.as_nat(),
            B::N(n) => Some(n),
            B::M(..) => None,
        }
    }
    /// The value, to read.
    #[inline(always)]
    pub fn v(self) -> Tmp<'a> {
        match self {
            B::R(v) => Tmp::R(v),
            _ => Tmp::V(self.made()),
        }
    }
    /// A copy of the value.
    #[inline(always)]
    pub fn val(self) -> Val {
        match self {
            B::R(v) => v.clone(),
            _ => self.made(),
        }
    }
    #[inline(never)]
    fn made(self) -> Val {
        match self {
            B::R(v) => v.clone(),
            B::N(n) => Val::Nat(n),
            B::M(r, at) => r.value(at),
        }
    }
    #[inline(always)]
    pub fn field_ref(self, i: usize) -> Res<B<'a>> {
        match self {
            B::R(v) => v.field_ref(i),
            _ => self.other_field_ref(i),
        }
    }
    #[inline(never)]
    fn other_field_ref(self, i: usize) -> Res<B<'a>> {
        match self {
            B::R(v) => v.field_ref(i),
            B::M(r, at) => mapped_field(r, at, i).ok_or_else(|| self.v().no_field()),
            B::N(_) => Err(Trap::notCtor),
        }
    }
    #[inline(always)]
    pub fn field(self, i: usize) -> Res<Val> {
        Ok(self.field_ref(i)?.val())
    }
    #[inline(always)]
    pub fn scalar(self, word: usize, offset: usize, width: usize) -> Res<u64> {
        match self {
            B::R(v) => v.scalar(word, offset, width),
            _ => self.other_scalar(word, offset, width),
        }
    }
    #[inline(never)]
    fn other_scalar(self, word: usize, offset: usize, width: usize) -> Res<u64> {
        if let B::M(r, at) = self {
            if let Kind::Ctor { n, data, .. } = r.kind(at) {
                return read_bytes(data, scalar_at(n, word, offset)?, width);
            }
        }
        self.v().scalar(word, offset, width)
    }
    #[inline(always)]
    pub fn branch(self) -> Res<u64> {
        match self {
            B::R(v) => v.branch(),
            _ => self.other_branch(),
        }
    }
    #[inline(never)]
    fn other_branch(self) -> Res<u64> {
        match self {
            B::M(r, at) => match r.kind(at) {
                Kind::Ctor { tag, .. } => Ok(tag as u64),
                _ => self.v().branch(),
            },
            B::N(n) => Ok(n),
            B::R(v) => v.branch(),
        }
    }
    #[inline(always)]
    pub fn uint(self, ty: Ty) -> Res<u64> {
        match self {
            B::R(v) => v.uint(ty),
            _ => self.other_uint(ty),
        }
    }
    #[inline(never)]
    fn other_uint(self, ty: Ty) -> Res<u64> {
        // A boxed number of 64 bits: a constructor with its 8 bytes and nothing else.
        if let B::M(r, at) = self {
            if let Kind::Ctor { tag: 0, n: 0, data } = r.kind(at) {
                if ty.bytes() == 8 && data.len() == 8 {
                    return read_bytes(data, 0, 8);
                }
            }
        }
        self.v().uint(ty)
    }
    #[inline(always)]
    pub fn small_nat(self) -> Res<Option<u64>> {
        match self {
            B::R(v) => v.small_nat(),
            B::N(n) => Ok(Some(n)),
            B::M(..) => self.other_small_nat(),
        }
    }
    #[inline(never)]
    fn other_small_nat(self) -> Res<Option<u64>> {
        if let B::M(r, at) = self {
            if let Kind::Ctor { tag, n: 0, .. } = r.kind(at) {
                return Ok(Some(tag as u64));
            }
        }
        self.v().small_nat()
    }
    #[inline(always)]
    pub fn pos(self) -> Res<usize> {
        Ok(self.small_nat()?.map_or(usize::MAX, |n| n as usize))
    }
    /// The constructor, read once for the code that reads several of its fields and scalars:
    /// `field_in`, `scalar_in` and `branch_in` then need not read it again. `None` if it is not
    /// one, and then they ask the value itself, which says what is wrong.
    #[inline(always)]
    pub fn header(self) -> Option<Ctor<'a>> {
        match self {
            B::R(v) => v.as_ctor(),
            _ => self.other_header(),
        }
    }
    #[inline(never)]
    fn other_header(self) -> Option<Ctor<'a>> {
        self.as_ctor()
    }
    #[inline(always)]
    pub fn field_in(c: &Option<Ctor<'a>>, x: B<'a>, i: usize) -> Res<B<'a>> {
        match c {
            Some(Ctor { fs: Fs::R(fs), .. }) if i < fs.len() => Ok(B::R(&fs[i])),
            Some(Ctor { fs: Fs::M(r, at, n), .. }) if i < *n => Ok(ctor_field(r, *at, i)),
            _ => x.slow_field(i),
        }
    }
    #[inline(never)]
    fn slow_field(self, i: usize) -> Res<B<'a>> {
        self.field_ref(i)
    }
    #[inline(always)]
    pub fn scalar_in(c: &Option<Ctor<'a>>, x: B<'a>, word: usize, offset: usize, width: usize) -> Res<u64> {
        if let Some(c) = c {
            if let Ok(at) = scalar_at(c.len(), word, offset) {
                if let Ok(v) = read_bytes(c.data, at, width) {
                    return Ok(v);
                }
            }
        }
        x.slow_scalar(word, offset, width)
    }
    #[inline(never)]
    fn slow_scalar(self, word: usize, offset: usize, width: usize) -> Res<u64> {
        self.scalar(word, offset, width)
    }
    #[inline(always)]
    pub fn branch_in(c: &Option<Ctor<'a>>, x: B<'a>) -> Res<u64> {
        match c {
            Some(c) => Ok(c.tag as u64),
            None => match x {
                _ => x.branch(),
            },
        }
    }
    /// A constructor, but not one without fields or scalars that is a number.
    #[inline]
    pub fn as_ctor(self) -> Option<Ctor<'a>> {
        match self {
            B::R(v) => v.as_ctor(),
            B::M(r, at) => Ctor::mapped(r, at),
            B::N(_) => None,
        }
    }
    /// The bytes of a string.
    #[inline]
    pub fn str_bytes(self) -> Option<&'a [u8]> {
        match self {
            B::R(x) => match x.v() {
                V::Str(s) => Some(s.as_bytes()),
                V::Mapped(r, at) => B::M(r, at).str_bytes(),
                _ => None,
            },
            B::M(r, at) => match r.kind(at) {
                Kind::Str(b) => Some(b),
                _ => None,
            },
            _ => None,
        }
    }
    #[inline]
    pub fn as_array(self) -> Res<Arr<'a>> {
        match self {
            B::R(v) => v.as_array(),
            _ => self.other_array(),
        }
    }
    #[inline(never)]
    fn other_array(self) -> Res<Arr<'a>> {
        match self {
            B::M(r, at) => match r.kind(at) {
                Kind::Array(n) => Ok(Arr::M(r, at, n)),
                _ => Err(Trap::notArray),
            },
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn at_or(self, i: B<'_>, d: B<'a>) -> Res<B<'a>> {
        Ok(self.as_array()?.get(i.pos()?).unwrap_or(d))
    }
    #[inline]
    pub fn get_or(self, i: B<'_>, d: B<'_>) -> Res<Val> {
        Ok(self.as_array()?.get(i.pos()?).unwrap_or(d).val())
    }
    #[inline]
    pub fn at(self, i: B<'_>) -> Res<B<'a>> {
        self.as_array()?.get(i.pos()?).ok_or(Trap::outOfRange)
    }
    #[inline]
    pub fn at_num(self, i: u64) -> Res<B<'a>> {
        self.as_array()?.get(i as usize).ok_or(Trap::outOfRange)
    }
}

impl<'a> From<&'a Val> for B<'a> {
    #[inline(always)]
    fn from(v: &'a Val) -> B<'a> {
        B::R(v)
    }
}

/// A constructor, as an object of its own or of a file.
#[derive(Clone, Copy)]
pub struct Ctor<'a> {
    pub tag: u32,
    /// The allocation number, or 0.
    pub id: u64,
    /// The scalars.
    pub data: &'a [u8],
    fs: Fs<'a>,
}

#[derive(Clone, Copy)]
enum Fs<'a> {
    R(&'a [Val]),
    /// Where the object is, and how many fields it has.
    M(&'static Region, u32, usize),
}

impl<'a> Ctor<'a> {
    #[inline]
    fn mapped(r: &'static Region, at: u32) -> Option<Ctor<'a>> {
        match r.kind(at) {
            Kind::Ctor { tag, n, data } => Some(Ctor { tag, id: r.id(at), data, fs: Fs::M(r, at, n) }),
            _ => None,
        }
    }
    /// One without fields or scalars, which is a number.
    pub fn number(tag: u32) -> Ctor<'static> {
        Ctor { tag, id: 0, data: &[], fs: Fs::R(&[]) }
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        match self.fs {
            Fs::R(fs) => fs.len(),
            Fs::M(_, _, n) => n,
        }
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<B<'a>> {
        match self.fs {
            Fs::R(fs) => fs.get(i).map(B::R),
            Fs::M(r, at, n) => (i < n).then(|| r.get(at, 8 + 8 * i)),
        }
    }
    /// Field `i`, which is there.
    #[inline(always)]
    pub fn field(&self, i: usize) -> B<'a> {
        self.get(i).unwrap_or(B::N(0))
    }
    /// All fields, if there are `N`.
    #[inline(always)]
    pub fn fields<const N: usize>(&self) -> Option<[B<'a>; N]> {
        match self.fs {
            Fs::R(fs) => Some(<&[Val; N]>::try_from(fs).ok()?.each_ref().map(B::R)),
            Fs::M(r, at, n) if n == N => {
                let mut out = [B::N(0); N];
                for (i, f) in out.iter_mut().enumerate() {
                    *f = r.get(at, 8 + 8 * i);
                }
                Some(out)
            }
            Fs::M(..) => None,
        }
    }
}

#[inline(never)]
fn ctor_field(r: &'static Region, at: u32, i: usize) -> B<'static> {
    r.get(at, 8 + 8 * i)
}

#[inline(never)]
fn element(r: &'static Region, at: u32, i: usize) -> B<'static> {
    r.get(at, 24 + 8 * i)
}

/// An array, as an object of its own or of a file.
#[derive(Clone, Copy)]
pub enum Arr<'a> {
    R(&'a [Val]),
    /// Where it is, and its length.
    M(&'static Region, u32, usize),
}

impl<'a> Arr<'a> {
    #[inline(always)]
    pub fn len(&self) -> usize {
        match self {
            Arr::R(xs) => xs.len(),
            Arr::M(_, _, n) => *n,
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<B<'a>> {
        match *self {
            Arr::R(xs) => xs.get(i).map(B::R),
            Arr::M(r, at, n) => (i < n).then(|| element(r, at, i)),
        }
    }
    pub fn iter(self) -> impl Iterator<Item = B<'a>> {
        (0..self.len()).map(move |i| self.get(i).unwrap_or(B::N(0)))
    }
    pub fn to_vec(self) -> Vec<Val> {
        self.iter().map(B::val).collect()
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
    let n = match v.v() {
        V::U8(n) | V::U16(n) | V::U32(n) | V::U64(n) | V::Usize(n) => {
            fits(v.as_num().is_some_and(|(ty, _)| ty.bytes() == width), Trap::notUInt)?;
            n
        }
        V::Float(n) => {
            fits(width == 8, Trap::notFloat)?;
            n
        }
        V::Float32(n) => {
            fits(width == 4, Trap::notFloat)?;
            n
        }
        V::Nat(n) => {
            fits(width >= 8 || n >> (8 * width) == 0, Trap::notUInt)?;
            n
        }
        _ => match v.as_ctor() {
            Some(c) if c.tag == 0 && c.len() == 0 && width == 8 && c.data.len() == 8 => read_bytes(c.data, 0, 8)?,
            _ => return Err(Trap::notUInt),
        },
    };
    write_bytes(b, at, width, n)
}
