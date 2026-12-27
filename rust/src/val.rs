//! Values, as in `LeanMachine/Value.lean`. Every reader checks what it is given.

use crate::big::{self, Big};
use crate::olean::{Kind, Region};

/// Objects are counted by `lean-machine-rc`: by their own thread only, until another thread can
/// reach them (`Val::share`), or not at all once they stay until the end (`Val::freeze`).
/// Compiled programs run Lean's threads at the same time, so what can change has a lock: see
/// `threads.rs`. The interpreter runs one thread at a time. It is faster without that, and keeps
/// what can change in tables.
#[cfg(not(feature = "threads"))]
mod kinds {
    pub use rc::Rc;
    pub type Ref = u64;
    pub type Cell = u64;
    pub type Thunk = u64;
}
#[cfg(feature = "threads")]
mod kinds {
    pub use rc::Rc;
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
    missing(std::sync::Arc<str>),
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
    /// An object of a file, where it is: the file and the place of the object in it. It is never a
    /// number. See `olean.rs`.
    Mapped(&'static Region, u32),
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
    /// A call: compiled programs copy values in hundreds of thousands of places, and the copy of
    /// each variant takes code of its own (Rust does not see that most of them do the same), about
    /// 400 bytes each time if it is written out there.
    #[inline(always)]
    fn clone(&self) -> Val {
        if self.is_flat() {
            self.copy_flat()
        } else {
            self.copy_object()
        }
    }
}

#[derive(Clone, Copy)]
enum Mark {
    Share,
    Freeze,
    Send,
}

/// How what `rc` refers to is to be marked, if it has to be: it was counted by this thread only.
/// What is sent, but has other references, is shared instead, and so is what it refers to.
#[inline]
fn marked<T>(rc: &Rc<T>, m: Mark) -> Option<Mark> {
    let changed = match m {
        Mark::Share => Rc::share(rc),
        Mark::Freeze => Rc::freeze(rc),
        Mark::Send => match Rc::send(rc) {
            rc::Sent::Moved => true,
            rc::Sent::Not => false,
            rc::Sent::Counted => return Rc::share(rc).then_some(Mark::Share),
        },
    };
    changed.then_some(m)
}

impl Val {
    /// Let other threads count what this value refers to, before another thread can reach it.
    /// What is already shared or immortal is not looked at again, nor what it refers to, which is
    /// already shared or immortal too.
    pub fn share(&self) {
        self.mark(Mark::Share)
    }
    /// The same, so that nothing counts it any more: it stays until the end. For what every thread
    /// may read for as long as the program runs, such as its constants. What is shared stays so.
    pub fn freeze(&self) {
        self.mark(Mark::Freeze)
    }
    /// Give the value to one other thread, which is the only one to use it: this thread keeps no
    /// reference to it. What this reference alone reaches is counted by that thread then, and what
    /// else is reached is shared.
    pub fn send(self) -> Val {
        self.mark(Mark::Send);
        self
    }
    fn mark(&self, m: Mark) {
        // Not recursive, as lists can be very long.
        let mut todo: Vec<(&Val, Mark)> = vec![(self, m)];
        while let Some((v, m)) = todo.pop() {
            macro_rules! fields {
                ($o:expr) => {
                    if let Some(m) = marked($o, m) {
                        todo.extend($o.fields.iter().map(|x| (x, m)))
                    }
                };
            }
            match v {
                Val::C0(o) => {
                    marked(o, m);
                }
                Val::C1(o) => fields!(o),
                Val::C2(o) => fields!(o),
                Val::C3(o) => fields!(o),
                Val::C4(o) => fields!(o),
                Val::C5(o) => fields!(o),
                Val::C6(o) => fields!(o),
                Val::C7(o) => fields!(o),
                Val::C8(o) => fields!(o),
                Val::CN(o) => fields!(o),
                Val::Array(xs) => {
                    if let Some(m) = marked(xs, m) {
                        todo.extend(xs.iter().map(|x| (x, m)))
                    }
                }
                Val::Clo(c) => {
                    if let Some(m) = marked(c, m) {
                        todo.extend(c.args.iter().map(|x| (x, m)))
                    }
                }
                Val::BigNat(x) => {
                    marked(x, m);
                }
                Val::BigInt(x) => {
                    marked(x, m);
                }
                Val::Str(x) => {
                    marked(x, m);
                }
                Val::Bytes(x) => {
                    marked(x, m);
                }
                // What can change is marked as it is now, and what is put into it later is
                // shared then: see `Rt::set_ref` and `Rt::force`.
                #[cfg(feature = "threads")]
                Val::Ref(r) => {
                    // What other threads can replace is left as it is, as Lean's runtime does:
                    // they may free it.
                    let local = Rc::is_local(r);
                    if let Some(m) = marked(r, m) {
                        if local {
                            if let Some(x) = &*crate::threads::lock(&r.0) {
                                x.mark(m)
                            }
                        }
                    }
                }
                #[cfg(feature = "threads")]
                Val::Thunk(t) => {
                    let local = Rc::is_local(t);
                    if let Some(m) = marked(t, m) {
                        // A value never changes once it is there.
                        if let Some(x) = t.value.get() {
                            x.mark(m)
                        }
                        if local {
                            crate::threads::lock(&t.f).mark(m)
                        }
                    }
                }
                // Cells are shared from the start, and so is what they hold. Their values never
                // change once they are there, and are frozen with them.
                #[cfg(feature = "threads")]
                Val::Cell(c) => {
                    if let Some(m) = marked(c, m) {
                        if let Some(x) = c.value.get() {
                            x.mark(m)
                        }
                    }
                }
                #[cfg(feature = "threads")]
                Val::Guard(g) => {
                    marked(g, m);
                }
                Val::Erased(_)
                | Val::Nat(_)
                | Val::Enum(_)
                | Val::U8(_)
                | Val::U16(_)
                | Val::U32(_)
                | Val::U64(_)
                | Val::Usize(_)
                | Val::Int(_)
                | Val::Float(_)
                | Val::Float32(_)
                | Val::Mapped(..) => {}
                #[cfg(feature = "threads")]
                Val::Held(_) => {}
                #[cfg(not(feature = "threads"))]
                Val::Ref(_) | Val::Cell(_) | Val::Thunk(_) => {}
            }
        }
    }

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
    fn copy_object(&self) -> Val {
        self.copy()
    }
    #[inline(never)]
    fn copy_flat(&self) -> Val {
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
            Val::Mapped(r, at) => Val::Mapped(r, *at),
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
            Erased(_) | Nat(_) | Enum(_) | U8(_) | U16(_) | U32(_) | U64(_) | Usize(_) | Int(_) | Float(_) | Float32(_) | Mapped(..)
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

    /// The value as an object of its own: an object of a file is copied, but not what it refers to.
    /// For code that looks at few values, and would otherwise need a case for those of files.
    #[inline]
    pub fn view(&self) -> Tmp<'_> {
        match self {
            Val::Mapped(r, at) => Tmp::V(r.copy(*at)),
            v => Tmp::R(v),
        }
    }
    /// An object of a file is copied first, to write to it.
    #[inline(never)]
    fn unmap(&mut self) -> bool {
        if let Val::Mapped(r, at) = self {
            *self = r.copy(*at);
            return true;
        }
        false
    }

    /// What every constructor has.
    #[inline(always)]
    fn head(&self) -> Option<&Head> {
        object!(self, o => Some(&o.head), None)
    }
    /// Fields, tag, scalars and allocation number of a constructor that is an object of its own.
    #[inline]
    pub(crate) fn parts(&self) -> Option<(&Head, &[Val])> {
        object!(self, o => Some((&o.head, &o.fields[..])), None)
    }
    /// A constructor, wherever it is.
    #[inline]
    pub fn as_ctor(&self) -> Option<Ctor<'_>> {
        match self.parts() {
            Some((h, fs)) => Some(Ctor { tag: h.tag(), id: h.id(), data: h.scalars.bytes(), fs: Fs::R(fs) }),
            None => self.mapped_ctor(),
        }
    }
    #[inline(never)]
    fn mapped_ctor(&self) -> Option<Ctor<'static>> {
        let Val::Mapped(r, at) = self else { return None };
        Ctor::mapped(r, *at)
    }
    /// The same, to write to. Copies the object first if something else refers to it.
    #[inline]
    pub fn parts_mut(&mut self) -> Option<(&mut Head, &mut [Val])> {
        object!(self, o => { let o = Rc::make_mut(o); Some((&mut o.head, &mut o.fields[..])) }, self.mapped_parts_mut())
    }
    #[inline(never)]
    fn mapped_parts_mut(&mut self) -> Option<(&mut Head, &mut [Val])> {
        if !self.unmap() {
            return None;
        }
        self.parts_mut()
    }

    /// Field `i`, which is in this value, or stands for itself.
    #[inline(always)]
    pub fn field_ref(&self, i: usize) -> Res<B<'_>> {
        macro_rules! get {
            ($($c:ident),*) => {
                match self {
                    $(Val::$c(o) if i < o.fields.len() => Some(B::R(&o.fields[i])),)*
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
    fn field_of_many(&self, i: usize) -> Option<B<'_>> {
        match self {
            Val::CN(o) => o.fields.get(i).map(B::R),
            Val::Mapped(r, at) => mapped_field(r, *at, i),
            _ => None,
        }
    }
    #[cold]
    pub(crate) fn no_field(&self) -> Trap {
        if matches!(self, Val::Enum(_)) || self.as_ctor().is_some() { Trap::fieldOutOfRange } else { Trap::notCtor }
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
        count!(Ref, Cell, Thunk, Guard, BigNat, BigInt, Clo, Str, Array, Bytes, CN, C0, C1, C2, C3, C4, C5, C6, C7, C8)
    }
    /// Move the given fields out of this constructor, or copy them if something else refers to it.
    #[cfg(feature = "threads")]
    #[inline(never)]
    pub(crate) fn take_fields(&mut self, fields: &[usize], out: &mut [Val]) -> bool {
        if let Some(fs) = object!(self, o => Rc::get_mut(o).map(|o| &mut o.fields[..]), None) {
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
        let c = self.as_ctor().ok_or(Trap::notCtor)?;
        read_bytes(c.data, scalar_at(c.len(), word, offset)?, width)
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
        match self {
            Val::Enum(t) => 2 * t + 1,
            Val::Nat(n) | Val::U8(n) | Val::U16(n) | Val::U32(n) | Val::U64(n) | Val::Usize(n) if *n < 1 << 63 => {
                2 * n + 1
            }
            Val::Erased(_) => 1,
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
            Val::Mapped(..) => self.as_ctor().map(|c| c.tag as u64),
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
            Val::Mapped(..) => match self.as_ctor() {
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
            _ => match self.as_ctor() {
                Some(c) if c.tag == 0 && c.len() == 0 && ty.bytes() == 8 && c.data.len() == 8 => read_bytes(c.data, 0, 8),
                _ => Err(Trap::notUInt),
            },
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
            Val::Mapped(r, at) => match r.kind_of(*at) {
                Kind::Str(b) => Ok(r.str(b)),
                _ => Err(Trap::notString),
            },
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn as_array(&self) -> Res<Arr<'_>> {
        match self {
            Val::Array(xs) => Ok(Arr::R(xs)),
            Val::Mapped(r, at) => match r.kind_of(*at) {
                Kind::Array(n) => Ok(Arr::M(r, *at, n)),
                _ => Err(Trap::notArray),
            },
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn as_bytes(&self) -> Res<&[u8]> {
        match self {
            Val::Bytes(xs) => Ok(xs),
            Val::Mapped(r, at) => match r.kind_of(*at) {
                Kind::Bytes(b) => Ok(b),
                _ => Err(Trap::notBytes),
            },
            _ => Err(Trap::notBytes),
        }
    }
    /// The same three to write to, copied first if something else refers to them.
    #[inline]
    pub fn str_mut(&mut self) -> Res<&mut String> {
        match self {
            Val::Str(s) => Ok(Rc::make_mut(s)),
            Val::Mapped(..) => {
                // The copy is not in the file.
                self.unmap();
                self.str_mut()
            }
            _ => Err(Trap::notString),
        }
    }
    #[inline]
    pub fn array_mut(&mut self) -> Res<&mut Vec<Val>> {
        match self {
            Val::Array(xs) => Ok(Rc::make_mut(xs)),
            Val::Mapped(..) => {
                // The copy is not in the file.
                self.unmap();
                self.array_mut()
            }
            _ => Err(Trap::notArray),
        }
    }
    #[inline]
    pub fn bytes_mut(&mut self) -> Res<&mut Vec<u8>> {
        match self {
            Val::Bytes(xs) => Ok(Rc::make_mut(xs)),
            Val::Mapped(..) => {
                // The copy is not in the file.
                self.unmap();
                self.bytes_mut()
            }
            _ => Err(Trap::notBytes),
        }
    }
    /// The elements of a Lean list.
    pub fn list(&self) -> Res<Vec<Val>> {
        let mut out = vec![];
        let mut v = B::R(self);
        loop {
            if matches!(v, B::N(0) | B::R(Val::Enum(0) | Val::Nat(0))) {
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
            None => x.branch(),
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
            B::R(Val::Str(s)) => Some(s.as_bytes()),
            B::R(Val::Mapped(r, at)) => B::M(r, *at).str_bytes(),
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
        _ => match v.as_ctor() {
            Some(c) if c.tag == 0 && c.len() == 0 && width == 8 && c.data.len() == 8 => read_bytes(c.data, 0, 8)?,
            _ => return Err(Trap::notUInt),
        },
    };
    write_bytes(b, at, width, n)
}
