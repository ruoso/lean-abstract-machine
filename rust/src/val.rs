//! Values, as in `LeanMachine/Value.lean`. Every reader checks what it is given.

use crate::big::{self, Big};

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

/// `F` is an array of the fields, or a vector if there are many. With this layout, the head and the
/// first fields are at the same place whatever `F` is, so reading them needs no jump table.
#[derive(Clone)]
#[repr(C)]
pub struct Obj<F: ?Sized> {
    pub head: Head,
    pub fields: F,
}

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

/// Every variant has at most one field, of 8 bytes. So Rust passes a value in two registers, and
/// not in memory, which matters a lot for compiled programs.
///
/// The order matters too. Those that own no memory are first, and then constructors are together,
/// so that one comparison tells them apart.
pub enum Val {
    /// The number means nothing. It is here so that all values can be copied in the same way.
    Erased(u64),
    Nat(u64),
    /// A constructor without fields, scalars or allocation number.
    Enum(u64),
    /// Fixed-width numbers: see `num` and `as_num`.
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
    Ref(kinds::Ref),
    Cell(kinds::Cell),
    Thunk(kinds::Thunk),
    /// Part of a promise.
    #[cfg(feature = "threads")]
    Guard(Rc<crate::threads::Guard>),
    /// At least 2^64.
    BigNat(Rc<Big>),
    /// Whether it is negative, and the size, for a number outside the range of `Int`.
    BigInt(Rc<(bool, Big)>),
    Clo(Rc<Clo>),
    Str(Rc<String>),
    Array(Rc<Vec<Val>>),
    Bytes(Rc<Vec<u8>>),
    /// An object of a file that the program had not looked at yet: see `olean.rs`. Everything that
    /// reads a value makes it first.
    Lazy(Rc<crate::olean::Lazy>),
    CN(Rc<Obj<Vec<Val>>>),
    C0(Rc<Obj<[Val; 0]>>),
    C1(Rc<Obj<[Val; 1]>>),
    C2(Rc<Obj<[Val; 2]>>),
    C3(Rc<Obj<[Val; 3]>>),
    C4(Rc<Obj<[Val; 4]>>),
    C5(Rc<Obj<[Val; 5]>>),
    C6(Rc<Obj<[Val; 6]>>),
    C7(Rc<Obj<[Val; 7]>>),
    C8(Rc<Obj<[Val; 8]>>),
}

const _: () = assert!(std::mem::size_of::<Val>() == 16);

// Rust makes a jump table of a `match` with more than two outcomes. Each is in another place of the
// program every time, so the processor often guesses wrong where it goes. The functions here that
// compiled programs use everywhere therefore test for the common cases, one at a time.
impl Default for Val {
    #[inline(always)]
    fn default() -> Val {
        Val::ERASED
    }
}

impl Clone for Val {
    #[inline(always)]
    fn clone(&self) -> Val {
        // After this test, all variants that are left do the same. Without it, this is a jump table.
        if self.is_flat() {
            self.copy()
        } else {
            self.share()
        }
    }
}

impl Val {
    /// The same as `clone`, but always a call. It is for functions with very many copies, which take
    /// long to compile otherwise: see `manyCopies` in `ToRust.lean`.
    #[inline(never)]
    pub fn dup(&self) -> Val {
        self.clone()
    }
    /// A copy of a value that owns memory. This is a function of its own because the compiler
    /// otherwise makes one jump table of both cases. There is still one here, but for all values
    /// that come here it goes to the same place.
    #[inline(never)]
    fn share(&self) -> Val {
        self.copy()
    }
    #[inline(always)]
    fn copy(&self) -> Val {
        match self {
            Val::Erased(n) => Val::Erased(*n),
            Val::Nat(x) => Val::Nat(*x),
            Val::Enum(x) => Val::Enum(*x),
            Val::U8(x) => Val::U8(*x),
            Val::U16(x) => Val::U16(*x),
            Val::U32(x) => Val::U32(*x),
            Val::U64(x) => Val::U64(*x),
            Val::Usize(x) => Val::Usize(*x),
            Val::Int(x) => Val::Int(*x),
            Val::Float(x) => Val::Float(*x),
            Val::Float32(x) => Val::Float32(*x),
            #[cfg(feature = "threads")]
            Val::Held(x) => Val::Held(*x),
            Val::Ref(x) => Val::Ref(x.clone()),
            Val::Cell(x) => Val::Cell(x.clone()),
            Val::Thunk(x) => Val::Thunk(x.clone()),
            #[cfg(feature = "threads")]
            Val::Guard(x) => Val::Guard(x.clone()),
            Val::BigNat(x) => Val::BigNat(x.clone()),
            Val::BigInt(x) => Val::BigInt(x.clone()),
            Val::Clo(x) => Val::Clo(x.clone()),
            Val::Str(x) => Val::Str(x.clone()),
            Val::Array(x) => Val::Array(x.clone()),
            Val::Bytes(x) => Val::Bytes(x.clone()),
            Val::Lazy(x) => Val::Lazy(x.clone()),
            Val::CN(x) => Val::CN(x.clone()),
            Val::C0(x) => Val::C0(x.clone()),
            Val::C1(x) => Val::C1(x.clone()),
            Val::C2(x) => Val::C2(x.clone()),
            Val::C3(x) => Val::C3(x.clone()),
            Val::C4(x) => Val::C4(x.clone()),
            Val::C5(x) => Val::C5(x.clone()),
            Val::C6(x) => Val::C6(x.clone()),
            Val::C7(x) => Val::C7(x.clone()),
            Val::C8(x) => Val::C8(x.clone()),
        }
    }
}

impl Val {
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
    /// Whether this value owns no memory.
    #[inline(always)]
    pub fn is_flat(&self) -> bool {
        use Val::*;
        #[cfg(feature = "threads")]
        if matches!(self, Held(_)) {
            return true;
        }
        matches!(
            self,
            Erased(_) | Nat(_) | Enum(_) | U8(_) | U16(_) | U32(_) | U64(_) | Usize(_) | Int(_) | Float(_) | Float32(_)
        ) || cfg!(not(feature = "threads")) && matches!(self, Ref(_) | Cell(_) | Thunk(_))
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
    pub const ERASED: Val = Val::Erased(0);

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

    /// The value itself, made first if it is an object of a file that nothing has looked at.
    #[inline(always)]
    pub fn view(&self) -> &Val {
        match self {
            Val::Lazy(l) => l.get(),
            v => v,
        }
    }
    #[inline(always)]
    pub fn is_lazy(&self) -> bool {
        matches!(self, Val::Lazy(_))
    }
    /// A value that is not lazy, to write to.
    #[inline(never)]
    fn unlazy(&mut self) {
        if let Val::Lazy(l) = self {
            let v = l.get().clone();
            *self = v
        }
    }

    /// What every constructor has.
    #[inline(always)]
    fn head(&self) -> Option<&Head> {
        object!(self, o => Some(&o.head), None)
    }
    /// Fields, tag, scalars and allocation number, if this is a constructor.
    #[inline]
    pub fn parts(&self) -> Option<(&Head, &[Val])> {
        object!(self, o => Some((&o.head, &o.fields[..])), self.lazy_parts())
    }
    #[inline(never)]
    fn lazy_parts(&self) -> Option<(&Head, &[Val])> {
        if let Val::Lazy(l) = self { l.get().parts() } else { None }
    }
    /// The same, to write to. Copies the object first if something else refers to it.
    #[inline]
    pub fn parts_mut(&mut self) -> Option<(&mut Head, &mut [Val])> {
        object!(self, o => { let o = Rc::make_mut(o); Some((&mut o.head, &mut o.fields[..])) }, self.lazy_parts_mut())
    }
    #[inline(never)]
    fn lazy_parts_mut(&mut self) -> Option<(&mut Head, &mut [Val])> {
        if !self.is_lazy() {
            return None;
        }
        self.unlazy();
        self.parts_mut()
    }

    /// Field `i`.
    #[inline(always)]
    pub fn field_ref(&self, i: usize) -> Res<&Val> {
        macro_rules! get {
            ($($c:ident),*) => {
                match self {
                    $(Val::$c(o) if i < o.fields.len() => Some(&o.fields[i]),)*
                    _ => None,
                }
            };
        }
        match get!(C1, C2, C3, C4, C5, C6, C7, C8).or_else(|| self.field_of_many(i)) {
            Some(v) => Ok(v),
            None => Err(self.no_field()),
        }
    }
    #[inline(never)]
    fn field_of_many(&self, i: usize) -> Option<&Val> {
        match self {
            Val::CN(o) => o.fields.get(i),
            Val::Lazy(l) => l.get().field_ref(i).ok(),
            _ => None,
        }
    }
    #[cold]
    pub(crate) fn no_field(&self) -> Trap {
        if let Val::Lazy(l) = self {
            return l.get().no_field();
        }
        if matches!(self, Val::Enum(_)) || self.head().is_some() { Trap::fieldOutOfRange } else { Trap::notCtor }
    }
    /// How many references there are to what this one refers to, at least if there is only one. The
    /// count is at the same place in all of them, so this needs no jump table.
    #[cfg(feature = "threads")]
    #[inline(always)]
    pub(crate) fn count(&self) -> usize {
        macro_rules! count {
            ($($c:ident),*) => {
                match self {
                    $(Val::$c(x) => Rc::strong_count(x),)*
                    _ => 0,
                }
            };
        }
        count!(Ref, Cell, Thunk, Guard, BigNat, BigInt, Clo, Str, Array, Bytes, Lazy, CN, C0, C1, C2, C3, C4, C5, C6, C7, C8)
    }
    /// The object, whatever its number of fields, unless it has more than eight. This takes no jump
    /// table either.
    #[cfg(feature = "threads")]
    #[inline(always)]
    pub(crate) fn object(self) -> Result<Rc<Obj<[Val]>>, Val> {
        Ok(match self {
            Val::C0(o) => o,
            Val::C1(o) => o,
            Val::C2(o) => o,
            Val::C3(o) => o,
            Val::C4(o) => o,
            Val::C5(o) => o,
            Val::C6(o) => o,
            Val::C7(o) => o,
            Val::C8(o) => o,
            v => return Err(v),
        })
    }
    /// Move the given fields out of this constructor, or copy them if something else refers to it.
    #[cfg(feature = "threads")]
    #[inline(never)]
    pub(crate) fn take_fields(&mut self, fields: &[usize], out: &mut [Val]) -> bool {
        if let Some(fs) = object!(self, o => Rc::get_mut(o).map(|o| &mut o.fields[..]), None) {
            return fields.iter().zip(out).all(|(i, v)| fs.get_mut(*i).map(|f| std::mem::swap(v, f)).is_some());
        }
        let Some((_, fs)) = self.parts() else { return false };
        fields.iter().zip(out).all(|(i, v)| fs.get(*i).map(|f| *v = f.clone()).is_some())
    }
    /// A copy of field `i`.
    #[inline(always)]
    pub fn field(&self, i: usize) -> Res<Val> {
        Ok(self.field_ref(i)?.clone())
    }
    #[inline]
    pub fn set_field(&mut self, i: usize, v: Val) -> Res<()> {
        let fs = match self {
            Val::Enum(_) => return Err(Trap::fieldOutOfRange),
            x => x.parts_mut().ok_or(Trap::notCtor)?.1,
        };
        std::mem::replace(fs.get_mut(i).ok_or(Trap::fieldOutOfRange)?, v).done();
        Ok(())
    }
    /// An unboxed field: `width` bytes at `offset` after word `word`.
    #[inline(always)]
    pub fn scalar(&self, word: usize, offset: usize, width: usize) -> Res<u64> {
        // Nearly always the fields are all words before it, so `word` says which variant this is.
        macro_rules! get {
            ($($c:ident),*) => {
                match self {
                    $(Val::$c(o) if o.fields.len() == word => read_bytes(o.head.scalars.bytes(), offset, width),)*
                    _ => self.other_scalar(word, offset, width),
                }
            };
        }
        get!(C0, C1, C2, C3, C4, C5, C6, C7, C8)
    }
    #[inline(never)]
    fn other_scalar(&self, word: usize, offset: usize, width: usize) -> Res<u64> {
        let (h, fs) = self.parts().ok_or(Trap::notCtor)?;
        read_bytes(h.scalars.bytes(), scalar_at(fs.len(), word, offset)?, width)
    }
    #[inline(always)]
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
    pub fn at_or<'a>(&'a self, i: &Val, d: &'a Val) -> Res<&'a Val> {
        let xs = self.as_array()?;
        Ok(xs.get(i.pos()?).unwrap_or(d))
    }
    #[inline]
    pub fn get_or(&self, i: &Val, d: &Val) -> Res<Val> {
        self.at_or(i, d).cloned()
    }
    /// An element of this array.
    #[inline]
    pub fn at(&self, i: &Val) -> Res<&Val> {
        let xs = self.as_array()?;
        xs.get(i.pos()?).ok_or(Trap::outOfRange)
    }
    #[inline]
    pub fn at_num(&self, i: u64) -> Res<&Val> {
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
        match self {
            Val::Enum(t) => 2 * t + 1,
            Val::Nat(n) | Val::U8(n) | Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) if *n < 1 << 63 => {
                2 * n + 1
            }
            Val::Erased(_) => 1,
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
        match self.head() {
            Some(h) => Ok(h.tag() as u64),
            None => match self {
                Val::Enum(n) => Ok(*n),
                _ => self.other_branch().ok_or(Trap::notCtor),
            },
        }
    }
    #[inline(never)]
    fn other_branch(&self) -> Option<u64> {
        match self {
            Val::U8(n) | Val::Nat(n) | Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) => Some(*n),
            Val::BigNat(_) => Some(u64::MAX),
            Val::Lazy(l) => l.get().branch().ok(),
            _ => None,
        }
    }

    /// A natural number, if it fits: `None` is a larger one.
    #[inline]
    pub fn small_nat(&self) -> Res<Option<u64>> {
        match self {
            Val::Nat(n) => Ok(Some(*n)),
            Val::Enum(t) => Ok(Some(*t)),
            Val::Erased(_) => Ok(Some(0)),
            Val::BigNat(_) => Ok(None),
            Val::C0(o) => Ok(Some(o.head.tag() as u64)),
            Val::Lazy(l) => l.get().small_nat(),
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
            Val::Lazy(l) => l.get().nat_digits(small),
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
            Val::Lazy(l) => l.get().int(),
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
            Val::Lazy(l) => l.get().boxed(ty),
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
            Val::Lazy(l) => l.get().as_str(),
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn as_array(&self) -> Res<&Vec<Val>> {
        match self {
            Val::Array(xs) => Ok(xs),
            Val::Lazy(l) => l.get().as_array(),
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn as_bytes(&self) -> Res<&Vec<u8>> {
        match self {
            Val::Bytes(xs) => Ok(xs),
            Val::Lazy(l) => l.get().as_bytes(),
            _ => Err(Trap::notBytes),
        }
    }
    /// The same three to write to, copied first if something else refers to them.
    #[inline]
    pub fn str_mut(&mut self) -> Res<&mut String> {
        match self {
            Val::Str(s) => Ok(Rc::make_mut(s)),
            Val::Lazy(_) => {
                self.unlazy();
                self.str_mut()
            }
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn array_mut(&mut self) -> Res<&mut Vec<Val>> {
        match self {
            Val::Array(xs) => Ok(Rc::make_mut(xs)),
            Val::Lazy(_) => {
                self.unlazy();
                self.array_mut()
            }
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn bytes_mut(&mut self) -> Res<&mut Vec<u8>> {
        match self {
            Val::Bytes(xs) => Ok(Rc::make_mut(xs)),
            Val::Lazy(_) => {
                self.unlazy();
                self.bytes_mut()
            }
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
                    out.push(o.fields[0].view().clone());
                    v = &o.fields[1];
                }
                Val::Lazy(l) => v = l.get(),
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
        Val::Lazy(l) => return write_scalar(b, at, width, l.get()),
        _ => return Err(Trap::notUInt),
    };
    write_bytes(b, at, width, n)
}
