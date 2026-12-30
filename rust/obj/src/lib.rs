//! The objects of constructors: the only unsafe code for values, as `lean-machine-map` is for
//! files and `lean-machine-sandbox` for the system.
//!
//! An object is one allocation: a header of 8 bytes, as in Lean's runtime, with the reference count,
//! the tag and the number of fields and of bytes of scalars; then the fields; then the scalars. Its
//! allocation number is in a word that the allocator keeps for it elsewhere (`alloc::number`), as
//! it is seldom read, so that the objects that are read most take less room in the caches. A value
//! that refers to it is one pointer, and reading a field is reading at a place that the header
//! does not change, as in Lean's runtime. With `std::rc::Rc`, objects of different numbers of
//! fields are of different types, and every use of one goes through a jump table over them.
//!
//! What it gives out is safe to use: fields and scalars can be read while the object is shared,
//! and changed only through `&mut` when this is the only reference (`get_mut`), or after copying it
//! (`make_mut`), as with `Rc`.

use std::alloc::{handle_alloc_error, Layout};
use std::marker::PhantomData;
use std::ptr::NonNull;

#[cfg(not(feature = "atomic"))]
type Count = std::cell::Cell<u32>;
#[cfg(feature = "atomic")]
type Count = std::sync::atomic::AtomicU32;

/// The allocation number, and the tag in the lowest 16 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct Info(u64);

impl Info {
    #[inline(always)]
    pub fn new(tag: u32, id: u64) -> Info {
        debug_assert!(tag <= MAX_TAG as u32 && id < 1 << 48);
        Info(id << 16 | tag as u64)
    }
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.0 as u16 as u32
    }
    #[inline(always)]
    pub fn id(self) -> u64 {
        self.0 >> 16
    }
    #[inline(always)]
    pub fn set_tag(&mut self, tag: u32) {
        *self = Info::new(tag, self.id())
    }
}

/// The tag of `info`, which must be one of a constructor.
#[inline(always)]
fn tag_of(info: Info) -> u8 {
    match u8::try_from(info.tag()) {
        Ok(t) if t <= MAX_TAG => t,
        _ => panic!("the tag of a constructor is at most {MAX_TAG}"),
    }
}

/// The tag and the allocation number of an object, to change: see `Obj::get_mut`.
pub struct InfoMut<'a> {
    tag: &'a mut u8,
    id: &'a mut u64,
}

impl InfoMut<'_> {
    #[inline(always)]
    pub fn get(&self) -> Info {
        Info::new(*self.tag as u32, *self.id)
    }
    #[inline(always)]
    pub fn set(&mut self, info: Info) {
        *self.tag = tag_of(info);
        *self.id = info.id();
    }
    #[inline(always)]
    pub fn set_tag(&mut self, tag: u32) {
        let id = *self.id;
        self.set(Info::new(tag, id))
    }
}

/// What every object starts with: see `Word`. The kind of a constructor is its tag.
#[repr(C)]
struct Prefix {
    count: Count,
    kind: u8,
}

/// The largest tag of a constructor, as in Lean's runtime, where the next is that of a promise.
pub const MAX_TAG: u8 = 244;
const BOXED: u8 = 254;
const WIDE: u8 = 253;

#[inline(always)]
fn is_ctor(kind: u8) -> bool {
    kind <= MAX_TAG
}

#[repr(C)]
struct Header {
    count: Count,
    tag: u8,
    fields: u8,
    scalars: u16,
}

/// A reference to an object with fields of type `F`.
#[repr(transparent)]
pub struct Obj<F> {
    ptr: NonNull<Header>,
    _fields: PhantomData<F>,
}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for Obj<F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for Obj<F> {}

/// Where the fields and the scalars are, after the header.
#[inline(always)]
fn layout<F>(fields: usize, scalars: usize) -> (Layout, usize, usize) {
    let head = Layout::new::<Header>();
    let fs = Layout::array::<F>(fields).unwrap_or_else(|_| too_large());
    let (l, at_fields) = head.extend(fs).unwrap_or_else(|_| too_large());
    let (l, at_scalars) = l.extend(Layout::array::<u8>(scalars).unwrap_or_else(|_| too_large())).unwrap_or_else(|_| too_large());
    (l.pad_to_align(), at_fields, at_scalars)
}

#[cold]
fn too_large() -> ! {
    panic!("an object too large to allocate")
}

/// An object borrowed from a reference to it, for `'a`: what can be read of it, by value.
pub struct ObjRef<'a, F> {
    ptr: NonNull<Header>,
    _fields: PhantomData<&'a Obj<F>>,
}

impl<F> Clone for ObjRef<'_, F> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for ObjRef<'_, F> {}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for ObjRef<'_, F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for ObjRef<'_, F> {}

impl<'a, F> ObjRef<'a, F> {
    #[inline(always)]
    fn header(self) -> &'a Header {
        // SAFETY: the object lives while the reference it was borrowed from does, for `'a`.
        unsafe { self.ptr.as_ref() }
    }
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.header().tag as u32
    }
    /// The allocation number.
    #[inline(always)]
    pub fn id(self) -> u64 {
        // SAFETY: the object came from `alloc::object` in the size of its layout, and lives for
        // `'a`; its number was written when it was made.
        unsafe { alloc::number(self.ptr.as_ptr() as *mut u8, self.size()).read() }
    }
    /// The tag and the allocation number.
    #[inline(always)]
    pub fn info(self) -> Info {
        Info::new(self.tag(), self.id())
    }
    /// The size of its allocation.
    #[inline(always)]
    fn size(self) -> usize {
        let h = self.header();
        layout::<F>(h.fields as usize, h.scalars as usize).0.size()
    }
    #[inline(always)]
    pub fn len(self) -> usize {
        self.header().fields as usize
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    fn places(self) -> (*mut F, *mut u8, usize, usize) {
        let h = self.header();
        let (n, m) = (h.fields as usize, h.scalars as usize);
        let (_, at_fields, at_scalars) = layout::<F>(n, m);
        let p = self.ptr.as_ptr() as *mut u8;
        // SAFETY: both are within the allocation, which `layout` gave for these numbers.
        unsafe { (p.add(at_fields) as *mut F, p.add(at_scalars), n, m) }
    }
    #[inline(always)]
    pub fn fields(self) -> &'a [F] {
        let (fs, _, n, _) = self.places();
        // SAFETY: `n` fields were written by `new`, and can only change through a `&mut Obj`,
        // which there is not while this is borrowed.
        unsafe { std::slice::from_raw_parts(fs, n) }
    }
    #[inline(always)]
    pub fn scalars(self) -> &'a [u8] {
        let (_, s, _, m) = self.places();
        // SAFETY: as for the fields.
        unsafe { std::slice::from_raw_parts(s, m) }
    }
    #[inline(always)]
    pub fn count(self) -> usize {
        count_get(&self.header().count)
    }
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.ptr.as_ptr() as usize
    }
}

impl<F> Obj<F> {
    /// An object of `fields` fields, `f(i)` for each in order, and `scalars` bytes of scalars, all 0.
    #[inline]
    pub fn new(info: Info, fields: usize, scalars: usize, mut f: impl FnMut(usize) -> F) -> Obj<F> {
        let (n, m) = (u8::try_from(fields).unwrap_or_else(|_| too_large()), u16::try_from(scalars).unwrap_or_else(|_| too_large()));
        let (l, at_fields, at_scalars) = layout::<F>(fields, scalars);
        // SAFETY: the layout is not empty, as it has the header. Every part is written before the
        // object is given out: the header, its number, each field, and the scalars. If `f` panics,
        // the allocation and the fields written so far are leaked, which is safe.
        unsafe {
            let p = Self::alloc(l, info);
            let h = p as *mut Header;
            h.write(Header { count: Count::new(1), tag: tag_of(info), fields: n, scalars: m });
            let fs = p.add(at_fields) as *mut F;
            for i in 0..fields {
                fs.add(i).write(f(i));
            }
            p.add(at_scalars).write_bytes(0, scalars);
            Obj { ptr: NonNull::new_unchecked(h), _fields: PhantomData }
        }
    }
    /// An object with these fields and these scalars: the same as `new`, in fewer steps.
    #[inline]
    pub fn from_array<const N: usize>(info: Info, fields: [F; N], scalars: &[u8]) -> Obj<F> {
        let (n, m) = (u8::try_from(N).unwrap_or_else(|_| too_large()), u16::try_from(scalars.len()).unwrap_or_else(|_| too_large()));
        let (l, at_fields, at_scalars) = layout::<F>(N, scalars.len());
        // SAFETY: as in `new`. The fields are in order after the header, so they are an array of
        // `N`, which is aligned as `F` is; the scalars are `scalars.len()` bytes at `at_scalars`.
        unsafe {
            let p = Self::alloc(l, info);
            let h = p as *mut Header;
            h.write(Header { count: Count::new(1), tag: tag_of(info), fields: n, scalars: m });
            (p.add(at_fields) as *mut [F; N]).write(fields);
            std::ptr::copy_nonoverlapping(scalars.as_ptr(), p.add(at_scalars), scalars.len());
            Obj { ptr: NonNull::new_unchecked(h), _fields: PhantomData }
        }
    }
    /// Memory for an object of layout `l`, with its number written.
    ///
    /// # Safety
    ///
    /// The header, fields and scalars are written before the object is used.
    #[inline(always)]
    unsafe fn alloc(l: Layout, info: Info) -> *mut u8 {
        let p = alloc::object(l.size());
        if p.is_null() {
            handle_alloc_error(l)
        }
        // SAFETY: `p` came from `alloc::object` in this size, and is not freed.
        unsafe { alloc::number(p, l.size()).write(info.id()) };
        p
    }
    #[inline(always)]
    fn header(&self) -> &Header {
        // SAFETY: the header lives as long as a reference to the object.
        unsafe { self.ptr.as_ref() }
    }
    /// The object, borrowed for as long as this reference.
    #[inline(always)]
    pub fn borrow(&self) -> ObjRef<'_, F> {
        ObjRef { ptr: self.ptr, _fields: PhantomData }
    }
    #[inline(always)]
    pub fn info(&self) -> Info {
        self.borrow().info()
    }
    #[inline(always)]
    pub fn tag(&self) -> u32 {
        self.borrow().tag()
    }
    #[inline(always)]
    pub fn id(&self) -> u64 {
        self.borrow().id()
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.borrow().len()
    }
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    fn places(&self) -> (*mut F, *mut u8, usize, usize) {
        self.borrow().places()
    }
    #[inline(always)]
    pub fn fields(&self) -> &[F] {
        self.borrow().fields()
    }
    #[inline(always)]
    pub fn scalars(&self) -> &[u8] {
        self.borrow().scalars()
    }
    /// How many references there are to the object.
    #[inline(always)]
    pub fn count(&self) -> usize {
        self.borrow().count()
    }
    /// Where the object is in memory: the same for all references to it while one is left.
    #[inline(always)]
    pub fn addr(&self) -> usize {
        self.ptr.as_ptr() as usize
    }
    #[inline(always)]
    pub fn ptr_eq(a: &Obj<F>, b: &Obj<F>) -> bool {
        a.ptr == b.ptr
    }
    /// Info, fields and scalars to change, if this is the only reference to the object.
    #[inline(always)]
    pub fn get_mut(&mut self) -> Option<(InfoMut<'_>, &mut [F], &mut [u8])> {
        if self.count() != 1 {
            return None;
        }
        let (fs, s, n, m) = self.places();
        let size = self.borrow().size();
        // SAFETY: nothing else refers to the object, and `&mut self` keeps it so while these live.
        // The parts do not overlap: the tag, the number (kept apart, `alloc::number`), the fields
        // and the scalars.
        unsafe {
            let p = self.ptr.as_ptr();
            let info = InfoMut { tag: &mut (*p).tag, id: &mut *alloc::number(p as *mut u8, size) };
            Some((info, std::slice::from_raw_parts_mut(fs, n), std::slice::from_raw_parts_mut(s, m)))
        }
    }
}

impl<F: Clone> Obj<F> {
    /// The same as `get_mut`, but copies the object first if something else refers to it. The copy
    /// has the same allocation number, as with `Rc::make_mut`.
    #[inline]
    pub fn make_mut(&mut self) -> (InfoMut<'_>, &mut [F], &mut [u8]) {
        if self.count() != 1 {
            *self = self.copy();
        }
        match self.get_mut() {
            Some(parts) => parts,
            None => unreachable!(),
        }
    }
    #[inline(never)]
    fn copy(&self) -> Obj<F> {
        let (fs, s) = (self.fields(), self.scalars());
        let mut c = Obj::new(self.info(), fs.len(), s.len(), |i| fs[i].clone());
        if let Some((_, _, cs)) = c.get_mut() {
            cs.copy_from_slice(s);
        }
        c
    }
}

impl<F> Clone for Obj<F> {
    #[inline(always)]
    fn clone(&self) -> Obj<F> {
        #[cfg(not(feature = "atomic"))]
        {
            let c = &self.header().count;
            let n = c.get().wrapping_add(1);
            if n == 0 {
                std::process::abort()
            }
            c.set(n);
        }
        #[cfg(feature = "atomic")]
        if self.header().count.fetch_add(1, std::sync::atomic::Ordering::Relaxed) > i32::MAX as u32 {
            std::process::abort()
        }
        Obj { ptr: self.ptr, _fields: PhantomData }
    }
}

impl<F> Drop for Obj<F> {
    #[inline]
    fn drop(&mut self) {
        #[cfg(not(feature = "atomic"))]
        {
            let c = &self.header().count;
            let n = c.get() - 1;
            c.set(n);
            if n != 0 {
                return;
            }
        }
        #[cfg(feature = "atomic")]
        {
            use std::sync::atomic::{fence, Ordering};
            if self.header().count.fetch_sub(1, Ordering::Release) != 1 {
                return;
            }
            fence(Ordering::Acquire);
        }
        self.free()
    }
}

impl<F> Obj<F> {
    #[inline(never)]
    fn free(&mut self) {
        let (fs, _, n, m) = self.places();
        let (l, _, _) = layout::<F>(n, m);
        // SAFETY: this was the last reference, so nothing reads the object again. Each field is
        // dropped once, and then the allocation is given back in the size it was made with.
        unsafe {
            std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(fs, n));
            alloc::free_object(self.ptr.as_ptr() as *mut u8, l.size());
        }
    }
}

/// What the payload of a boxed object has to be: shared between threads with `atomic`.
#[cfg(feature = "atomic")]
pub trait Payload: Send + Sync + 'static {}
#[cfg(feature = "atomic")]
impl<T: Send + Sync + 'static> Payload for T {}
#[cfg(not(feature = "atomic"))]
pub trait Payload: 'static {}
#[cfg(not(feature = "atomic"))]
impl<T: 'static> Payload for T {}

/// What a boxed object's header points to: what its payload is, and how to free it.
struct VTable {
    id: std::any::TypeId,
    free: unsafe fn(NonNull<Prefix>),
}

#[repr(C)]
struct BoxHeader {
    count: Count,
    kind: u8,
    /// Says what it is, to whoever made it: see `Word::boxed`.
    tag: u8,
    vt: &'static VTable,
}

/// A number of 64 bits, which does not fit in a word, with its kind.
#[repr(C)]
struct WideObj {
    count: Count,
    kind: u8,
    sub: u8,
    n: u64,
}

/// Numbers of 64 bits are made and freed in loops: those freed are kept for the next, rather than
/// given back each time.
mod pool {
    use super::WideObj;
    use std::cell::RefCell;
    use std::ptr::NonNull;

    const KEEP: usize = 1 << 12;

    pub(super) struct Pool(Vec<NonNull<WideObj>>);

    impl Drop for Pool {
        fn drop(&mut self) {
            for p in self.0.drain(..) {
                // SAFETY: the pool holds only objects made by `Box` that nothing refers to.
                drop(unsafe { Box::from_raw(p.as_ptr()) });
            }
        }
    }

    thread_local! {
        pub(super) static POOL: RefCell<Pool> = const { RefCell::new(Pool(Vec::new())) };
    }

    #[inline(always)]
    pub(super) fn take() -> Option<NonNull<WideObj>> {
        POOL.try_with(|p| p.try_borrow_mut().ok()?.0.pop()).ok().flatten()
    }

    /// Keep `p`, which nothing refers to; or give it back if there are enough.
    #[inline(always)]
    pub(super) fn give(p: NonNull<WideObj>) {
        let kept = POOL
            .try_with(|pool| match pool.try_borrow_mut() {
                Ok(mut pool) if pool.0.len() < KEEP => {
                    pool.0.push(p);
                    true
                }
                _ => false,
            })
            .unwrap_or(false);
        if !kept {
            // SAFETY: as in `drop`.
            drop(unsafe { Box::from_raw(p.as_ptr()) });
        }
    }
}

#[repr(C)]
struct BoxObj<T> {
    head: BoxHeader,
    value: T,
}

struct Table<T>(PhantomData<T>);

impl<T: Payload> Table<T> {
    const VT: VTable = VTable { id: std::any::TypeId::of::<T>(), free: free_boxed::<T> };
}

/// SAFETY: `p` is a boxed object of `T` that nothing refers to any more.
unsafe fn free_boxed<T>(p: NonNull<Prefix>) {
    drop(Box::from_raw(p.as_ptr() as *mut BoxObj<T>));
}

#[inline(always)]
fn count_inc(c: &Count) {
    #[cfg(not(feature = "atomic"))]
    {
        let n = c.get().wrapping_add(1);
        if n == 0 {
            std::process::abort()
        }
        c.set(n);
    }
    #[cfg(feature = "atomic")]
    if c.fetch_add(1, std::sync::atomic::Ordering::Relaxed) > i32::MAX as u32 {
        std::process::abort()
    }
}

/// Whether this was the last reference.
#[inline(always)]
fn count_dec(c: &Count) -> bool {
    #[cfg(not(feature = "atomic"))]
    {
        let n = c.get() - 1;
        c.set(n);
        n == 0
    }
    #[cfg(feature = "atomic")]
    {
        use std::sync::atomic::{fence, Ordering};
        if c.fetch_sub(1, Ordering::Release) != 1 {
            return false;
        }
        fence(Ordering::Acquire);
        true
    }
}

#[inline(always)]
fn count_get(c: &Count) -> usize {
    #[cfg(not(feature = "atomic"))]
    return c.get() as usize;
    #[cfg(feature = "atomic")]
    return c.load(std::sync::atomic::Ordering::Acquire) as usize;
}

/// A value in one word, never 0, as in Lean's runtime. In the lowest bits:
///
/// - `1`: a natural number below 2^63, in the other bits;
/// - `10`: a number of 57 bits, and above `10` 5 bits that say what it is (`imm`);
/// - `00`: a reference to an object, which is a constructor (`Obj<F>`) or another value boxed
///   (`boxed`), with fields of type `F`.
///
/// Numbers are kept as pointers without provenance, so that a word that refers to an object and
/// one that is a number are the same type.
#[repr(transparent)]
pub struct Word<F> {
    ptr: NonNull<Prefix>,
    _fields: PhantomData<F>,
}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for Word<F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for Word<F> {}

/// A word borrowed from a `Word` for `'a`, or an immediate one: a copy that is not counted, so it
/// can be passed by value, in a register, and read as the word is.
#[repr(transparent)]
pub struct Ref<'a, F> {
    ptr: NonNull<Prefix>,
    _fields: PhantomData<&'a Word<F>>,
}

impl<F> Clone for Ref<'_, F> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for Ref<'_, F> {}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for Ref<'_, F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for Ref<'_, F> {}

impl<'a, F> Ref<'a, F> {
    #[inline(always)]
    const fn of_bits(w: u64) -> Ref<'static, F> {
        match std::num::NonZeroUsize::new(w as usize) {
            Some(n) => Ref { ptr: NonNull::without_provenance(n), _fields: PhantomData },
            None => panic!("a word is never 0"),
        }
    }
    /// A natural number below 2^63, which needs nothing to borrow from.
    #[inline(always)]
    pub fn nat(n: u64) -> Option<Ref<'static, F>> {
        (n < 1 << 63).then(|| Ref::of_bits(n << 1 | 1))
    }
    /// An immediate value: see `Word::imm`.
    #[inline(always)]
    pub fn imm(kind: u32, n: u64) -> Option<Ref<'static, F>> {
        (kind < 32 && n < 1 << 57).then(|| Ref::of_bits(n << 7 | (kind as u64) << 2 | 0b10))
    }
    #[inline(always)]
    pub fn bits(self) -> u64 {
        self.ptr.as_ptr() as usize as u64
    }
    #[inline(always)]
    pub fn is_ptr(self) -> bool {
        self.bits() & 3 == 0
    }
    #[inline(always)]
    fn kind(self) -> Option<u8> {
        // SAFETY: a word whose lowest bits are 00 refers to an object, which lives while the word it
        // was borrowed from does, for `'a`.
        self.is_ptr().then(|| unsafe { self.ptr.as_ref().kind })
    }
    #[inline(always)]
    pub fn is(self) -> Is<'a, F> {
        let w = self.bits();
        if w & 1 == 1 {
            Is::Nat(w >> 1)
        } else if w & 2 == 2 {
            Is::Imm((w >> 2) as u32 & 31, w >> 7)
        } else {
            // SAFETY: as for `kind`. Each kind of object starts with the same `Prefix`.
            unsafe {
                match self.ptr.as_ref().kind {
                    k if is_ctor(k) => Is::Obj(ObjRef { ptr: self.ptr.cast::<Header>(), _fields: PhantomData }),
                    WIDE => {
                        let o = self.ptr.cast::<WideObj>().as_ref();
                        Is::Wide(o.sub, o.n)
                    }
                    _ => Is::Boxed(self.ptr.cast::<BoxHeader>().as_ref().tag),
                }
            }
        }
    }
    /// The constructor it refers to.
    #[inline(always)]
    pub fn as_obj(self) -> Option<ObjRef<'a, F>> {
        self.kind().is_some_and(is_ctor).then(|| ObjRef { ptr: self.ptr.cast::<Header>(), _fields: PhantomData })
    }
    #[inline(always)]
    fn boxed_of<T: Payload>(self) -> Option<NonNull<BoxObj<T>>> {
        if self.kind() != Some(BOXED) {
            return None;
        }
        let p = self.ptr.cast::<BoxObj<T>>();
        // SAFETY: a boxed object starts with a `BoxHeader`, whatever its payload.
        let vt = unsafe { p.cast::<BoxHeader>().as_ref().vt };
        (vt.id == std::any::TypeId::of::<T>()).then_some(p)
    }
    /// The boxed value, if it is of type `T`.
    #[inline(always)]
    pub fn downcast<T: Payload>(self) -> Option<&'a T> {
        // SAFETY: the type was checked, and the object lives for `'a`.
        self.boxed_of::<T>().map(|p| unsafe { &(*p.as_ptr()).value })
    }
    /// How many references there are to its object, or 0.
    #[inline(always)]
    pub fn count(self) -> usize {
        // SAFETY: as for `kind`.
        if self.is_ptr() { count_get(unsafe { &self.ptr.as_ref().count }) } else { 0 }
    }
    /// A reference of its own to the same: counted.
    #[inline(always)]
    pub fn to_owned(self) -> Word<F> {
        if self.is_ptr() {
            // SAFETY: as for `kind`.
            count_inc(unsafe { &self.ptr.as_ref().count });
        }
        Word { ptr: self.ptr, _fields: PhantomData }
    }
    #[inline(always)]
    pub fn ptr_eq(a: Ref<'_, F>, b: Ref<'_, F>) -> bool {
        a.ptr == b.ptr
    }
}

/// What a word is.
pub enum Is<'a, F> {
    Nat(u64),
    /// The kind and the number of an immediate value.
    Imm(u32, u64),
    Obj(ObjRef<'a, F>),
    /// A number of 64 bits, with the kind it was made with (`Word::wide`).
    Wide(u8, u64),
    /// Another boxed value, with the tag it was made with: see `Word::downcast`.
    Boxed(u8),
}

impl<F> Word<F> {
    #[inline(always)]
    const fn of_bits(w: u64) -> Word<F> {
        match std::num::NonZeroUsize::new(w as usize) {
            Some(n) => Word { ptr: NonNull::without_provenance(n), _fields: PhantomData },
            None => panic!("a word is never 0"),
        }
    }
    /// The same as `imm`, for constants.
    pub const fn imm_const(kind: u32, n: u64) -> Word<F> {
        assert!(kind < 32 && n < 1 << 57);
        Word::of_bits(n << 7 | (kind as u64) << 2 | 0b10)
    }
    /// A natural number below 2^63.
    #[inline(always)]
    pub fn nat(n: u64) -> Option<Word<F>> {
        (n < 1 << 63).then(|| Word::of_bits(n << 1 | 1))
    }
    /// An immediate value: a kind below 32, and a number below 2^57.
    #[inline(always)]
    pub fn imm(kind: u32, n: u64) -> Option<Word<F>> {
        (kind < 32 && n < 1 << 57).then(|| Word::of_bits(n << 7 | (kind as u64) << 2 | 0b10))
    }
    /// The word, borrowed for as long as this reference: what can be read of it, by value.
    #[inline(always)]
    pub fn borrow(&self) -> Ref<'_, F> {
        Ref { ptr: self.ptr, _fields: PhantomData }
    }
    /// The bits of the word: for an object, where it is.
    #[inline(always)]
    pub fn bits(&self) -> u64 {
        self.borrow().bits()
    }
    #[inline(always)]
    pub fn is_ptr(&self) -> bool {
        self.borrow().is_ptr()
    }
    #[inline(always)]
    fn kind(&self) -> Option<u8> {
        self.borrow().kind()
    }
    /// What it is.
    #[inline(always)]
    pub fn is(&self) -> Is<'_, F> {
        self.borrow().is()
    }
    #[inline(always)]
    pub fn as_obj(&self) -> Option<&Obj<F>> {
        // SAFETY: a constructor's word is the same pointer as its `Obj`, and both are transparent.
        self.kind().is_some_and(is_ctor).then(|| unsafe { &*(self as *const Word<F> as *const Obj<F>) })
    }
    #[inline(always)]
    pub fn as_obj_mut(&mut self) -> Option<&mut Obj<F>> {
        // SAFETY: as for `as_obj`. `Obj` only ever puts another constructor in its place.
        self.kind().is_some_and(is_ctor).then(|| unsafe { &mut *(self as *mut Word<F> as *mut Obj<F>) })
    }
    #[inline(always)]
    pub fn from_obj(o: Obj<F>) -> Word<F> {
        let ptr = o.ptr.cast::<Prefix>();
        std::mem::forget(o);
        Word { ptr, _fields: PhantomData }
    }
    #[inline(always)]
    pub fn into_obj(self) -> Result<Obj<F>, Word<F>> {
        if !self.kind().is_some_and(is_ctor) {
            return Err(self);
        }
        let ptr = self.ptr.cast::<Header>();
        std::mem::forget(self);
        Ok(Obj { ptr, _fields: PhantomData })
    }
    /// A value of another type, in an object of its own.
    #[inline]
    pub fn boxed<T: Payload>(tag: u8, value: T) -> Word<F> {
        let b = Box::new(BoxObj { head: BoxHeader { count: Count::new(1), kind: BOXED, tag, vt: &Table::<T>::VT }, value });
        // SAFETY: `Box::into_raw` is never null.
        let ptr = unsafe { NonNull::new_unchecked(Box::into_raw(b)) }.cast::<Prefix>();
        Word { ptr, _fields: PhantomData }
    }
    /// A number of 64 bits, with a kind.
    #[inline]
    pub fn wide(sub: u8, n: u64) -> Word<F> {
        let p = match pool::take() {
            Some(p) => {
                // SAFETY: an object of the pool is one that nothing refers to.
                unsafe { p.as_ptr().write(WideObj { count: Count::new(1), kind: WIDE, sub, n }) };
                p
            }
            // SAFETY: `Box::into_raw` is never null.
            None => unsafe { NonNull::new_unchecked(Box::into_raw(Box::new(WideObj { count: Count::new(1), kind: WIDE, sub, n }))) },
        };
        Word { ptr: p.cast::<Prefix>(), _fields: PhantomData }
    }
    #[inline(always)]
    fn boxed_of<T: Payload>(&self) -> Option<NonNull<BoxObj<T>>> {
        self.borrow().boxed_of::<T>()
    }
    /// The boxed value, if it is of type `T`.
    #[inline(always)]
    pub fn downcast<T: Payload>(&self) -> Option<&T> {
        self.borrow().downcast::<T>()
    }
    /// The same, to change, if this is the only reference.
    #[inline(always)]
    pub fn downcast_mut<T: Payload>(&mut self) -> Option<&mut T> {
        let p = self.boxed_of::<T>()?;
        // SAFETY: nothing else refers to the object, and `&mut self` keeps it so.
        (self.count() == 1).then(|| unsafe { &mut (*p.as_ptr()).value })
    }
    /// The same, copied first if something else refers to it.
    #[inline]
    pub fn make_mut<T: Payload + Clone>(&mut self) -> Option<&mut T> {
        let v = self.downcast::<T>()?;
        if self.count() != 1 {
            // SAFETY: the type was checked, so this is a boxed object.
            let tag = unsafe { self.ptr.cast::<BoxHeader>().as_ref().tag };
            *self = Word::boxed(tag, v.clone());
        }
        self.downcast_mut::<T>()
    }
    /// The boxed value itself, if this is the only reference.
    #[inline]
    pub fn try_unwrap<T: Payload>(self) -> Result<T, Word<F>> {
        let Some(p) = self.boxed_of::<T>() else { return Err(self) };
        if self.count() != 1 {
            return Err(self);
        }
        std::mem::forget(self);
        // SAFETY: this was the only reference, of an object made by `Word::boxed` with this type.
        Ok(unsafe { Box::from_raw(p.as_ptr()) }.value)
    }
    /// How many references there are to its object, or 0.
    #[inline(always)]
    pub fn count(&self) -> usize {
        self.borrow().count()
    }
    #[inline(always)]
    pub fn ptr_eq(a: &Word<F>, b: &Word<F>) -> bool {
        a.ptr == b.ptr
    }
}

impl<F> Clone for Word<F> {
    #[inline(always)]
    fn clone(&self) -> Word<F> {
        if self.is_ptr() {
            // SAFETY: as for `kind`.
            count_inc(unsafe { &self.ptr.as_ref().count });
        }
        Word { ptr: self.ptr, _fields: PhantomData }
    }
}

impl<F> Drop for Word<F> {
    #[inline(always)]
    fn drop(&mut self) {
        // SAFETY: as for `kind`.
        if self.is_ptr() && count_dec(unsafe { &self.ptr.as_ref().count }) {
            self.free()
        }
    }
}

impl<F> Word<F> {
    #[inline(never)]
    fn free(&mut self) {
        // SAFETY: this was the last reference. A constructor is freed as its `Obj` is; another
        // object by the function of its type.
        unsafe {
            let kind = self.ptr.as_ref().kind;
            if is_ctor(kind) {
                let mut o: Obj<F> = Obj { ptr: self.ptr.cast::<Header>(), _fields: PhantomData };
                o.free();
                std::mem::forget(o);
            } else if kind == WIDE {
                pool::give(self.ptr.cast::<WideObj>());
            } else {
                let vt = self.ptr.cast::<BoxHeader>().as_ref().vt;
                (vt.free)(self.ptr)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    #[test]
    fn fields_and_scalars() {
        let o = Obj::new(Info::new(3, 77), 3, 5, |i| i * 10);
        assert_eq!(o.fields(), &[0, 10, 20]);
        assert_eq!(o.scalars(), &[0; 5]);
        assert_eq!((o.info().tag(), o.info().id()), (3, 77));
        assert_eq!(o.len(), 3);
    }

    #[test]
    fn from_an_array() {
        let o = Obj::from_array(Info::new(5, 9), [Rc::new(1), Rc::new(2)], &[1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!((*o.fields()[0], *o.fields()[1]), (1, 2));
        assert_eq!(o.scalars(), &[1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!((o.info().tag(), o.info().id(), o.len()), (5, 9, 2));
        let f = o.fields()[1].clone();
        drop(o);
        assert_eq!(Rc::strong_count(&f), 1);
        let e: Obj<u64> = Obj::from_array(Info::new(0, 0), [], &[]);
        assert!(e.is_empty() && e.scalars().is_empty());
    }

    #[test]
    fn sharing_and_changing() {
        let mut a = Obj::new(Info::new(1, 5), 2, 3, |i| Rc::new(i));
        {
            let (mut info, fs, s) = a.get_mut().unwrap();
            info.set_tag(4);
            fs[1] = Rc::new(9);
            s[2] = 7;
        }
        let mut b = a.clone();
        assert_eq!(a.count(), 2);
        assert!(a.get_mut().is_none());
        let (_, fs, s) = b.make_mut();
        fs[0] = Rc::new(8);
        s[0] = 1;
        assert_eq!((a.count(), b.count()), (1, 1));
        assert_eq!((*a.fields()[0], *a.fields()[1], a.scalars()), (0, 9, &[0, 0, 7][..]));
        assert_eq!((*b.fields()[0], *b.fields()[1], b.scalars()), (8, 9, &[1, 0, 7][..]));
        assert_eq!((b.info().tag(), b.info().id()), (4, 5));
        // The field that both have is shared, and freed once.
        assert_eq!(Rc::strong_count(&a.fields()[1]), 2);
        drop(a);
        assert_eq!(Rc::strong_count(&b.fields()[1]), 1);
    }

    #[test]
    fn empty_and_large() {
        let o: Obj<u64> = Obj::new(Info::new(0, 0), 0, 0, |_| 0);
        assert!(o.is_empty() && o.scalars().is_empty());
        let o = Obj::new(Info::new(0, 1), 255, 100, |i| vec![i]);
        assert_eq!(o.fields()[254], vec![254]);
        assert_eq!(o.scalars().len(), 100);
    }

    #[test]
    fn freed_once() {
        let x = Rc::new(());
        let o = Obj::new(Info::new(0, 0), 4, 0, |_| x.clone());
        let p = o.clone();
        assert_eq!(Rc::strong_count(&x), 5);
        drop(o);
        assert_eq!(Rc::strong_count(&x), 5);
        drop(p);
        assert_eq!(Rc::strong_count(&x), 1);
    }

    #[test]
    fn words() {
        type W = Word<u64>;
        let n = W::nat(5).unwrap();
        assert!(matches!(n.is(), Is::Nat(5)));
        assert!(W::nat(1 << 63).is_none());
        let i = W::imm(7, (1 << 57) - 1).unwrap();
        assert!(matches!(i.is(), Is::Imm(7, x) if x == (1 << 57) - 1));
        assert!(W::imm(32, 0).is_none() && W::imm(0, 1 << 57).is_none());
        let o = W::from_obj(Obj::new(Info::new(2, 9), 2, 1, |i| i as u64 + 40));
        let p = o.clone();
        match p.is() {
            Is::Obj(x) => assert_eq!((x.fields(), x.info().tag(), x.count()), (&[40u64, 41][..], 2, 2)),
            _ => panic!(),
        }
        drop(o);
        let mut q = p.clone();
        q.as_obj_mut().unwrap().make_mut().1[0] = 7;
        assert_eq!((p.as_obj().unwrap().fields()[0], q.as_obj().unwrap().fields()[0]), (40, 7));
        assert!(q.into_obj().is_ok());
    }

    #[test]
    fn boxed() {
        type W = Word<u64>;
        let x = std::sync::Arc::new(3);
        let mut b = W::boxed(3, vec![x.clone(), x.clone()]);
        assert!(matches!(b.is(), Is::Boxed(3)));
        assert!(b.downcast::<String>().is_none());
        assert_eq!(b.downcast::<Vec<std::sync::Arc<i32>>>().unwrap().len(), 2);
        let c = b.clone();
        assert!(b.downcast_mut::<Vec<std::sync::Arc<i32>>>().is_none());
        b.make_mut::<Vec<std::sync::Arc<i32>>>().unwrap().push(x.clone());
        assert_eq!(std::sync::Arc::strong_count(&x), 6);
        assert_eq!(c.downcast::<Vec<std::sync::Arc<i32>>>().unwrap().len(), 2);
        let Err(c) = c.try_unwrap::<String>() else { panic!() };
        let Ok(v) = c.try_unwrap::<Vec<std::sync::Arc<i32>>>() else { panic!() };
        assert_eq!(v.len(), 2);
        drop(v);
        drop(b);
        assert_eq!(std::sync::Arc::strong_count(&x), 1);
    }

    #[test]
    fn wide() {
        type W = Word<u64>;
        let ws: Vec<W> = (0..10).map(|i| W::wide(i as u8, u64::MAX - i)).collect();
        let more = ws.clone();
        drop(ws);
        for (i, w) in more.iter().enumerate() {
            assert!(matches!(w.is(), Is::Wide(k, n) if k as usize == i && n == u64::MAX - i as u64));
            assert!(w.downcast::<u64>().is_none() && w.as_obj().is_none());
        }
        drop(more);
        let again = W::wide(7, 1);
        assert!(matches!(again.is(), Is::Wide(7, 1)));
        let t = std::thread::spawn(|| {
            let w = W::wide(1, 2);
            matches!(w.is(), Is::Wide(1, 2))
        });
        assert!(t.join().unwrap());
    }

    #[test]
    fn refs() {
        type W = Word<u64>;
        let o = W::from_obj(Obj::new(Info::new(4, 1), 2, 3, |i| i as u64 + 5));
        let r = o.borrow();
        let fs = match r.is() {
            Is::Obj(x) => x.fields(),
            _ => panic!(),
        };
        assert_eq!(fs, &[5, 6]);
        assert_eq!(r.as_obj().unwrap().scalars(), &[0, 0, 0]);
        let owned = r.to_owned();
        assert_eq!((o.count(), r.count()), (2, 2));
        drop(owned);
        assert_eq!(o.count(), 1);
        let b = W::boxed(1, String::from("x"));
        assert_eq!(b.borrow().downcast::<String>().map(|s| s.as_str()), Some("x"));
        let n = Ref::<u64>::nat(9).unwrap();
        assert!(matches!(n.is(), Is::Nat(9)) && n.count() == 0);
        let w = n.to_owned();
        assert!(matches!(w.is(), Is::Nat(9)));
        assert!(matches!(Ref::<u64>::imm(3, 4).unwrap().is(), Is::Imm(3, 4)));
    }
}
