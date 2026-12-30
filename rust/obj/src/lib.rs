//! The objects of constructors: the only unsafe code for values, as `lean-machine-map` is for
//! files and `lean-machine-sandbox` for the system.
//!
//! An object is one allocation: a header of 8 bytes, as in Lean's runtime, with the reference count,
//! the tag and the number of fields and of bytes of scalars; then the fields; then the scalars. A value
//! that refers to it is one pointer, and reading a field is reading at a place that the header
//! does not change, as in Lean's runtime. With `std::rc::Rc`, objects of different numbers of
//! fields are of different types, and every use of one goes through a jump table over them.
//!
//! What it gives out is safe to use: fields and scalars can be read while the object is shared,
//! and changed only through `&mut` when this is the only reference (`get_mut`), or after copying it
//! (`make_mut`), as with `Rc`.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::marker::PhantomData;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

#[cfg(not(feature = "atomic"))]
type Count = std::cell::Cell<u32>;
#[cfg(feature = "atomic")]
type Count = std::sync::atomic::AtomicU32;

/// What an object is besides its fields and scalars: its tag.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct Info(u32);

impl Info {
    #[inline(always)]
    pub fn new(tag: u32) -> Info {
        debug_assert!(tag <= MAX_TAG as u32);
        Info(tag)
    }
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.0
    }
    #[inline(always)]
    pub fn set_tag(&mut self, tag: u32) {
        *self = Info::new(tag)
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

/// The tag of an object, to change: see `Obj::get_mut`.
pub struct InfoMut<'a> {
    tag: &'a mut u8,
}

impl InfoMut<'_> {
    #[inline(always)]
    pub fn get(&self) -> Info {
        Info::new(*self.tag as u32)
    }
    #[inline(always)]
    pub fn set(&mut self, info: Info) {
        *self.tag = tag_of(info);
    }
    #[inline(always)]
    pub fn set_tag(&mut self, tag: u32) {
        self.set(Info::new(tag))
    }
}

/// What every object starts with, as in Lean's runtime: the reference count, a size, a byte that
/// says more and the kind, which for a constructor is its tag. For a constructor the size is that
/// of the whole object and the byte its number of fields. A count of 0 is an object that is never
/// freed: one of a file (`Span`).
#[repr(C)]
struct Header {
    count: Count,
    size: u16,
    other: u8,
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

/// The header of a constructor of `fields` fields and `scalars` bytes of scalars, counted once.
#[inline(always)]
fn ctor_header<F>(info: Info, fields: usize, scalars: usize) -> Header {
    let n = u8::try_from(fields).unwrap_or_else(|_| too_large());
    let (_, _, at_scalars) = layout::<F>(fields, scalars);
    let size = u16::try_from(at_scalars + scalars).unwrap_or_else(|_| too_large());
    Header { count: Count::new(1), size, other: n, kind: tag_of(info) }
}

/// The numbers of fields and of bytes of scalars of the constructor with header `h`.
#[inline(always)]
fn ctor_counts<F>(h: &Header) -> (usize, usize) {
    let n = h.other as usize;
    let (_, _, at_scalars) = layout::<F>(n, 0);
    (n, (h.size as usize).saturating_sub(at_scalars))
}

/// The largest number of bytes of scalars that a constructor of `fields` fields can have: its size
/// has to fit in 16 bits, as in Lean's runtime.
pub fn max_scalars<F>(fields: usize) -> usize {
    let (_, _, at_scalars) = layout::<F>(fields.min(255), 0);
    (u16::MAX as usize).saturating_sub(at_scalars)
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
        self.header().kind as u32
    }
    #[inline(always)]
    pub fn info(self) -> Info {
        Info::new(self.tag())
    }
    #[inline(always)]
    pub fn len(self) -> usize {
        self.header().other as usize
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    fn places(self) -> (*mut F, *mut u8, usize, usize) {
        let (n, m) = ctor_counts::<F>(self.header());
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
        let head = ctor_header::<F>(info, fields, scalars);
        let (l, at_fields, at_scalars) = layout::<F>(fields, scalars);
        // SAFETY: the layout is not empty, as it has the header. Every part is written before the
        // object is given out: the header, each field, and the scalars. If `f` panics, the
        // allocation and the fields written so far are leaked, which is safe.
        unsafe {
            let p = Self::alloc(l);
            let h = p as *mut Header;
            h.write(head);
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
        let head = ctor_header::<F>(info, N, scalars.len());
        let (l, at_fields, at_scalars) = layout::<F>(N, scalars.len());
        // SAFETY: as in `new`. The fields are in order after the header, so they are an array of
        // `N`, which is aligned as `F` is; the scalars are `scalars.len()` bytes at `at_scalars`.
        unsafe {
            let p = Self::alloc(l);
            let h = p as *mut Header;
            h.write(head);
            (p.add(at_fields) as *mut [F; N]).write(fields);
            std::ptr::copy_nonoverlapping(scalars.as_ptr(), p.add(at_scalars), scalars.len());
            Obj { ptr: NonNull::new_unchecked(h), _fields: PhantomData }
        }
    }
    /// Memory for an object of layout `l`.
    ///
    /// # Safety
    ///
    /// The header, fields and scalars are written before the object is used.
    #[inline(always)]
    unsafe fn alloc(l: Layout) -> *mut u8 {
        // SAFETY: the layout is not empty, as it has the header.
        let p = unsafe { alloc(l) };
        if p.is_null() {
            handle_alloc_error(l)
        }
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
        // SAFETY: nothing else refers to the object, and `&mut self` keeps it so while these live.
        // The parts do not overlap: the tag, the fields and the scalars.
        unsafe {
            let p = self.ptr.as_ptr();
            let info = InfoMut { tag: &mut (*p).kind };
            Some((info, std::slice::from_raw_parts_mut(fs, n), std::slice::from_raw_parts_mut(s, m)))
        }
    }
}

impl<F: Clone> Obj<F> {
    /// The same as `get_mut`, but copies the object first if something else refers to it, as with
    /// `Rc::make_mut`.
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
            dealloc(self.ptr.as_ptr() as *mut u8, l);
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
    free: unsafe fn(NonNull<Header>),
}

/// Its header's other byte says what it is, to whoever made it: see `Word::boxed`.
#[repr(C)]
struct BoxHeader {
    head: Header,
    vt: &'static VTable,
}

/// A number of 64 bits, which does not fit in a word. Its header's other byte is its kind.
#[repr(C)]
struct WideObj {
    head: Header,
    n: u64,
}

/// The header of an object that is not a constructor.
#[inline(always)]
const fn other_header(kind: u8, other: u8) -> Header {
    Header { count: Count::new(1), size: 0, other, kind }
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
unsafe fn free_boxed<T>(p: NonNull<Header>) {
    drop(Box::from_raw(p.as_ptr() as *mut BoxObj<T>));
}

/// One more reference, unless the object is never freed: its count is 0.
#[inline(always)]
fn count_inc(c: &Count) {
    #[cfg(not(feature = "atomic"))]
    {
        let n = c.get();
        if n == 0 {
            return;
        }
        if n == u32::MAX {
            std::process::abort()
        }
        c.set(n + 1);
    }
    #[cfg(feature = "atomic")]
    {
        use std::sync::atomic::Ordering;
        // Whether it is 0 never changes.
        if c.load(Ordering::Relaxed) != 0 && c.fetch_add(1, Ordering::Relaxed) > i32::MAX as u32 {
            std::process::abort()
        }
    }
}

/// One reference less: whether it was the last. An object that is never freed has a count of 0.
#[inline(always)]
fn count_dec(c: &Count) -> bool {
    #[cfg(not(feature = "atomic"))]
    {
        let n = c.get();
        if n == 0 {
            return false;
        }
        c.set(n - 1);
        n == 1
    }
    #[cfg(feature = "atomic")]
    {
        use std::sync::atomic::{fence, Ordering};
        if c.load(Ordering::Relaxed) == 0 || c.fetch_sub(1, Ordering::Release) != 1 {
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
    ptr: NonNull<Header>,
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
    ptr: NonNull<Header>,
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
    const fn of_bits(w: u64) -> Ref<'a, F> {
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
    /// Whether it is a constructor in memory of its own, not of a file: one with a count.
    #[inline(always)]
    fn is_obj(self) -> bool {
        // SAFETY: as for `kind`.
        self.is_ptr() && unsafe { is_ctor(self.ptr.as_ref().kind) && count_get(&self.ptr.as_ref().count) != 0 }
    }
    #[inline(always)]
    pub fn is(self) -> Is<'a, F> {
        let w = self.bits();
        if w & 1 == 1 {
            Is::Nat(w >> 1)
        } else if w & 2 == 2 {
            Is::Imm((w >> 2) as u32 & 31, w >> 7)
        } else {
            // SAFETY: as for `kind`. Each kind of object starts with the same `Header`.
            unsafe {
                let h = self.ptr.as_ref();
                match h.kind {
                    k if is_ctor(k) && count_get(&h.count) != 0 => Is::Obj(ObjRef { ptr: self.ptr.cast::<Header>(), _fields: PhantomData }),
                    WIDE => {
                        let o = self.ptr.cast::<WideObj>().as_ref();
                        Is::Wide(o.head.other, o.n)
                    }
                    BOXED => Is::Boxed(self.ptr.cast::<BoxHeader>().as_ref().head.other),
                    // Only an object of a file is anything else.
                    _ => Is::File(FileRef { ptr: self.ptr, _fields: PhantomData }),
                }
            }
        }
    }
    /// The object of a file that it refers to, if it is not a constructor in memory of its own.
    #[inline(always)]
    pub fn as_file(self) -> Option<FileRef<'a, F>> {
        if !self.is_ptr() {
            return None;
        }
        // SAFETY: as for `kind`.
        let h = unsafe { self.ptr.as_ref() };
        let file = match h.kind {
            k if is_ctor(k) => count_get(&h.count) == 0,
            WIDE | BOXED => false,
            _ => true,
        };
        file.then_some(FileRef { ptr: self.ptr, _fields: PhantomData })
    }
    /// The constructor it refers to, in memory of its own or of a file.
    #[inline(always)]
    pub fn as_ctor(self) -> Option<CtorRef<'a, F>> {
        self.kind().is_some_and(is_ctor).then(|| CtorRef { ptr: self.ptr, _fields: PhantomData })
    }
    /// The constructor it refers to.
    #[inline(always)]
    pub fn as_obj(self) -> Option<ObjRef<'a, F>> {
        self.is_obj().then(|| ObjRef { ptr: self.ptr.cast::<Header>(), _fields: PhantomData })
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
    /// An object of a file.
    File(FileRef<'a, F>),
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
    /// What it is.
    #[inline(always)]
    pub fn is(&self) -> Is<'_, F> {
        self.borrow().is()
    }
    #[inline(always)]
    pub fn as_obj(&self) -> Option<&Obj<F>> {
        // SAFETY: a constructor's word is the same pointer as its `Obj`, and both are transparent.
        self.borrow().is_obj().then(|| unsafe { &*(self as *const Word<F> as *const Obj<F>) })
    }
    #[inline(always)]
    pub fn as_obj_mut(&mut self) -> Option<&mut Obj<F>> {
        // SAFETY: as for `as_obj`. `Obj` only ever puts another constructor in its place.
        self.borrow().is_obj().then(|| unsafe { &mut *(self as *mut Word<F> as *mut Obj<F>) })
    }
    #[inline(always)]
    pub fn from_obj(o: Obj<F>) -> Word<F> {
        let ptr = o.ptr.cast::<Header>();
        std::mem::forget(o);
        Word { ptr, _fields: PhantomData }
    }
    #[inline(always)]
    pub fn into_obj(self) -> Result<Obj<F>, Word<F>> {
        if !self.borrow().is_obj() {
            return Err(self);
        }
        let ptr = self.ptr.cast::<Header>();
        std::mem::forget(self);
        Ok(Obj { ptr, _fields: PhantomData })
    }
    /// A value of another type, in an object of its own.
    #[inline]
    pub fn boxed<T: Payload>(tag: u8, value: T) -> Word<F> {
        let b = Box::new(BoxObj { head: BoxHeader { head: other_header(BOXED, tag), vt: &Table::<T>::VT }, value });
        // SAFETY: `Box::into_raw` is never null.
        let ptr = unsafe { NonNull::new_unchecked(Box::into_raw(b)) }.cast::<Header>();
        Word { ptr, _fields: PhantomData }
    }
    /// A number of 64 bits, with a kind.
    #[inline]
    pub fn wide(sub: u8, n: u64) -> Word<F> {
        let p = match pool::take() {
            Some(p) => {
                // SAFETY: an object of the pool is one that nothing refers to.
                unsafe { p.as_ptr().write(WideObj { head: other_header(WIDE, sub), n }) };
                p
            }
            // SAFETY: `Box::into_raw` is never null.
            None => unsafe { NonNull::new_unchecked(Box::into_raw(Box::new(WideObj { head: other_header(WIDE, sub), n }))) },
        };
        Word { ptr: p.cast::<Header>(), _fields: PhantomData }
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
            let tag = unsafe { self.ptr.cast::<BoxHeader>().as_ref().head.other };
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

/// The largest tag of a constructor in a file, as Lean's runtime writes them.
const FILE_MAX_TAG: u8 = 243;
/// Kinds of objects that only files have, as Lean's runtime writes them.
const FILE_ARRAY: u8 = 246;
const FILE_BYTES: u8 = 248;
const FILE_STR: u8 = 249;
const FILE_BIG: u8 = 250;

/// Memory with objects as Lean's runtime writes them in files (`.olean`), which are used where they
/// are. It stays as it is until the program ends.
///
/// An object of a span is checked when a value is first made to refer to it: by `Span::reach`, or
/// by reading a field of another (`CtorRef::field`, `FileRef::get`). It has to be a constructor,
/// an array, a byte array or a string, with a count of 0, all of it before the object that refers
/// to it, in the same span. Then the value is an ordinary pointer: its tag, fields and scalars are
/// where those of a constructor in memory of its own are, and are read the same way. Its count says
/// that it is never freed or changed. What its fields refer to is checked when they are read, so a
/// damaged file stops the program at the first bad object it reaches, and nothing is read before.
///
/// A span starts at a multiple of 64 KiB, so that a table of which span each 64 KiB of memory is in
/// gives the span of an object, to check what it refers to.
#[derive(Clone, Copy)]
pub struct Span {
    ptr: NonNull<u8>,
    len: usize,
}

// A span is never written, and stays until the program ends.
unsafe impl Send for Span {}
unsafe impl Sync for Span {}

const CHUNK_BITS: usize = 16;
const LEAF_BITS: usize = 9;
/// Addresses are below 2^47.
const TOP_BITS: usize = 47 - CHUNK_BITS - LEAF_BITS;
type Leaf = [AtomicPtr<u8>; 1 << LEAF_BITS];
/// The start of the span that each 64 KiB of memory is in, or null.
static SPANS: [AtomicPtr<Leaf>; 1 << TOP_BITS] = [const { AtomicPtr::new(std::ptr::null_mut()) }; 1 << TOP_BITS];

/// The start of the span that the memory at `addr` is in.
#[inline(always)]
fn span_of(addr: usize) -> Option<NonNull<u8>> {
    let leaf = SPANS.get(addr >> (CHUNK_BITS + LEAF_BITS))?.load(Ordering::Acquire);
    if leaf.is_null() {
        return None;
    }
    // SAFETY: a leaf is made once, and never freed.
    let p = unsafe { &*leaf }[(addr >> CHUNK_BITS) & ((1 << LEAF_BITS) - 1)].load(Ordering::Acquire);
    NonNull::new(p)
}

impl Span {
    /// Where a span has to start.
    pub const ALIGN: usize = 1 << CHUNK_BITS;

    /// These bytes, kept until the program ends. That they are borrowed for good, and only here,
    /// is what says that nothing else writes to them or gives them back.
    pub fn new(bytes: &'static mut [u8]) -> Result<Span, &'static str> {
        let (ptr, len) = (bytes.as_mut_ptr(), bytes.len());
        let start = ptr as usize;
        if start % Self::ALIGN != 0 {
            return Err("memory for objects of files has to start at a multiple of 64 KiB");
        }
        if len > 0 {
            let last = start.checked_add(len - 1).filter(|l| l >> (CHUNK_BITS + LEAF_BITS + TOP_BITS) == 0);
            let Some(last) = last else { return Err("memory for objects of files is too high") };
            for c in (start >> CHUNK_BITS)..=(last >> CHUNK_BITS) {
                let top = &SPANS[c >> LEAF_BITS];
                let mut leaf = top.load(Ordering::Acquire);
                if leaf.is_null() {
                    // Spans are far apart, so most leaves have one: they are small, and the top is
                    // large, but only the pages of it that are written to take memory.
                    let l = Layout::new::<Leaf>();
                    // SAFETY: the layout is not empty. A null `AtomicPtr` is all zeros.
                    let new = unsafe { std::alloc::alloc_zeroed(l) } as *mut Leaf;
                    if new.is_null() {
                        handle_alloc_error(l)
                    }
                    leaf = match top.compare_exchange(std::ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire) {
                        Ok(_) => new,
                        Err(other) => {
                            // SAFETY: made just now, and not given to anything else.
                            drop(unsafe { Box::from_raw(new) });
                            other
                        }
                    };
                }
                // SAFETY: as in `span_of`. No other span has this memory: it is borrowed for good.
                let leaf = unsafe { &*leaf };
                leaf[c & ((1 << LEAF_BITS) - 1)].store(ptr, Ordering::Release);
            }
        }
        // `as_mut_ptr` of a slice is never null.
        Ok(Span { ptr: NonNull::new(ptr).unwrap_or(NonNull::dangling()), len })
    }

    /// The bytes.
    #[inline]
    pub fn bytes(self) -> &'static [u8] {
        // SAFETY: they stay, and nothing writes to them (`new`).
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }

    /// Where it is in memory.
    #[inline]
    pub fn addr(self) -> usize {
        self.ptr.as_ptr() as usize
    }

    /// The value that word `w` stands for, as Lean writes it: a number, or an object of this span
    /// that ends at or before `below` bytes from its start. `None` if it is neither.
    pub fn reach<F: 'static>(self, w: u64, below: usize) -> Option<Reach<'static, F>> {
        // SAFETY: the span is memory that stays, and nothing writes to it.
        unsafe { reach(self.ptr, w, self.addr() + below.min(self.len)) }
    }
}

/// What a word of a file stands for.
pub enum Reach<'a, F> {
    /// A number, or an object that is a value: see `Span`.
    Word(Ref<'a, F>),
    /// A number too large for a word, as Lean writes it (with GMP): the whole object.
    Big(&'static [u8]),
}

/// The value of word `w`, if it is a number or an object between `base` and `below`, whole.
///
/// # Safety
///
/// The memory from `base` to `below` stays, nothing writes to it, and pointers to it can be made
/// from `base`.
#[inline(always)]
unsafe fn reach<'a, F>(base: NonNull<u8>, w: u64, below: usize) -> Option<Reach<'a, F>> {
    const { assert!(std::mem::size_of::<F>() == 8 && std::mem::align_of::<F>() <= 8) };
    if w & 1 == 1 {
        return Some(Reach::Word(Ref::of_bits(w)));
    }
    // SAFETY: as for this function.
    if let Some(p) = unsafe { reach_obj(base, w, below) } {
        return Some(Reach::Word(Ref { ptr: p, _fields: PhantomData }));
    }
    // A large number, or nothing.
    let a = w as usize;
    let (p, room) = (base.as_ptr().with_addr(a), below.checked_sub(a)?);
    if a % 8 != 0 || a < base.as_ptr() as usize || room < 16 {
        return None;
    }
    // SAFETY: the 16 bytes at `p` are between `base` and `below`, and aligned.
    let (h, n) = unsafe { (&*(p as *const Header), (p.add(8) as *const u64).read()) };
    if count_get(&h.count) != 0 || h.kind != FILE_BIG {
        return None;
    }
    // The sign is that of the number of 64-bit digits.
    let digits = ((n >> 32) as i32).unsigned_abs() as usize;
    let len = digits.checked_mul(8)?.checked_add(24)?;
    // SAFETY: the same for all of it.
    (len <= room).then(|| Reach::Big(unsafe { std::slice::from_raw_parts(p, len) }))
}

/// The object that `w`, a word that is not a number, refers to, if it is a value between `base`
/// and `below`, whole: a constructor, an array, a byte array or a string.
///
/// # Safety
///
/// As for `reach`.
#[inline(always)]
unsafe fn reach_obj(base: NonNull<u8>, w: u64, below: usize) -> Option<NonNull<Header>> {
    let a = w as usize;
    let lo = base.as_ptr() as usize;
    if a % 8 != 0 || a < lo || a >= below || below - a < 8 {
        return None;
    }
    let room = below - a;
    let p = base.as_ptr().with_addr(a);
    // SAFETY: the 8 bytes at `p` are between `base` and `below`, and aligned.
    let h = unsafe { &*(p as *const Header) };
    if count_get(&h.count) != 0 {
        return None;
    }
    let n = h.other as usize;
    let ok = if h.kind <= FILE_MAX_TAG {
        h.size as usize >= 8 + 8 * n && h.size as usize <= room
    } else {
        // SAFETY: the same for each word that `room` has room for.
        let word = |off: usize| (off + 8 <= room).then(|| unsafe { (p.add(off) as *const u64).read() });
        let fits = |at: usize, n: u64, each: usize| room >= at && n <= ((room - at) / each) as u64;
        match h.kind {
            FILE_ARRAY => word(8).is_some_and(|len| fits(24, len, 8)),
            FILE_BYTES => n == 1 && word(8).is_some_and(|len| fits(24, len, 1)),
            FILE_STR => word(8).is_some_and(|len| len >= 1 && fits(32, len, 1)),
            _ => false,
        }
    };
    ok.then(|| NonNull::new(p as *mut Header)).flatten()
}

/// Whether objects of files are trusted: see `trust_files`.
static TRUSTED: AtomicBool = AtomicBool::new(false);

/// From now on, what a field or an element of an object of a file refers to is not checked
/// (`Span`): it is taken to be an object of the same files, as Lean's runtime takes it. Only the
/// root of each file is still checked. Reading files is then faster.
///
/// # Safety
///
/// Every file that is read, now or later, is as Lean writes them: each word of an object that is
/// not a number refers to an object of a span that was made from the files of the same module.
/// A damaged file is then undefined behaviour, and not an error.
pub unsafe fn trust_files() {
    TRUSTED.store(true, Ordering::Relaxed)
}

/// A field of a constructor, or an element of an array.
pub enum Field<'a, F> {
    /// Of an object in memory of its own.
    Heap(&'a F),
    /// Of a file: see `Reach`.
    Word(Ref<'a, F>),
    Big(&'static [u8]),
    /// A word of a file that is not a value: the file is damaged.
    Bad,
}

/// What an object of a file is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileKind {
    Ctor,
    Array,
    Bytes,
    Str,
}

/// An object of a file, borrowed as `Ref` is. It was checked when it was reached (`Span`).
pub struct FileRef<'a, F> {
    ptr: NonNull<Header>,
    _fields: PhantomData<&'a Word<F>>,
}

impl<F> Clone for FileRef<'_, F> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for FileRef<'_, F> {}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for FileRef<'_, F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for FileRef<'_, F> {}

impl<'a, F> FileRef<'a, F> {
    #[inline(always)]
    fn header(self) -> &'a Header {
        // SAFETY: an object of a file stays until the program ends.
        unsafe { self.ptr.as_ref() }
    }
    #[inline(always)]
    pub fn kind(self) -> FileKind {
        match self.header().kind {
            0..=FILE_MAX_TAG => FileKind::Ctor,
            FILE_ARRAY => FileKind::Array,
            FILE_BYTES => FileKind::Bytes,
            _ => FileKind::Str,
        }
    }
    /// Where it is in memory.
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.ptr.as_ptr() as usize
    }
    /// The tag of a constructor.
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.header().kind as u32
    }
    /// The word at `off`, which the object has: see `reach`.
    #[inline(always)]
    fn word(self, off: usize) -> u64 {
        // SAFETY: the object was checked to have it.
        unsafe { (self.ptr.as_ptr() as *const u8).add(off).cast::<u64>().read() }
    }
    /// The value of the word at `off`, which is a field or an element.
    #[inline(always)]
    fn get(self, off: usize) -> Field<'a, F> {
        let w = self.word(off);
        if w & 1 == 1 {
            return Field::Word(Ref::of_bits(w));
        }
        if TRUSTED.load(Ordering::Relaxed) {
            let p = self.ptr.as_ptr().with_addr(w as usize);
            // SAFETY: the files are trusted (`trust_files`): what a field of one refers to is an
            // object of the same files, which stay until the program ends.
            if let Some(p) = NonNull::new(p).filter(|p| unsafe { p.as_ref().kind } != FILE_BIG) {
                return Field::Word(Ref { ptr: p, _fields: PhantomData });
            }
        }
        match self.reach(w) {
            Some(p) => Field::Word(Ref { ptr: p, _fields: PhantomData }),
            None => self.other(w),
        }
    }
    /// What `w` refers to, if it is an object that is a value; see `other`.
    #[inline(never)]
    fn reach(self, w: u64) -> Option<NonNull<Header>> {
        let at = self.addr();
        // SAFETY: the span stays and is not written to, and the object is in it.
        span_of(at).and_then(|base| unsafe { reach_obj(base, w, at) })
    }
    /// What else `w` refers to: a large number, or nothing.
    #[cold]
    #[inline(never)]
    fn other(self, w: u64) -> Field<'a, F> {
        let at = self.addr();
        // SAFETY: as for `reach`.
        match span_of(at).and_then(|base| unsafe { reach(base, w, at) }) {
            Some(Reach::Word(r)) => Field::Word(r),
            Some(Reach::Big(b)) => Field::Big(b),
            None => Field::Bad,
        }
    }
    /// How many fields, elements or bytes it has.
    #[inline(always)]
    pub fn len(self) -> usize {
        match self.kind() {
            FileKind::Ctor => self.header().other as usize,
            FileKind::Str => self.word(8) as usize - 1,
            _ => self.word(8) as usize,
        }
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    /// Field `i` of a constructor, or element `i` of an array.
    #[inline(always)]
    pub fn get_field(self, i: usize) -> Option<Field<'a, F>> {
        match self.kind() {
            FileKind::Ctor if i < self.len() => Some(self.get(8 + 8 * i)),
            FileKind::Array if i < self.len() => Some(self.get(24 + 8 * i)),
            _ => None,
        }
    }
    /// The scalars of a constructor; the bytes of a byte array, or of a string without the 0 at
    /// the end.
    #[inline(always)]
    pub fn bytes(self) -> &'a [u8] {
        let (at, n) = match self.kind() {
            FileKind::Ctor => {
                let n = self.header().other as usize;
                (8 + 8 * n, self.header().size as usize - 8 - 8 * n)
            }
            FileKind::Array => (24, 0),
            FileKind::Bytes => (24, self.len()),
            FileKind::Str => (32, self.len()),
        };
        // SAFETY: the object was checked to have them.
        unsafe { std::slice::from_raw_parts((self.ptr.as_ptr() as *const u8).add(at), n) }
    }
}

/// A constructor, in memory of its own or of a file, borrowed as `Ref` is: what is the same for
/// both is read the same way.
pub struct CtorRef<'a, F> {
    ptr: NonNull<Header>,
    _fields: PhantomData<&'a Word<F>>,
}

impl<F> Clone for CtorRef<'_, F> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for CtorRef<'_, F> {}

#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Send for CtorRef<'_, F> {}
#[cfg(feature = "atomic")]
unsafe impl<F: Send + Sync> Sync for CtorRef<'_, F> {}

impl<'a, F> CtorRef<'a, F> {
    #[inline(always)]
    fn header(self) -> &'a Header {
        // SAFETY: as for `Ref::kind`.
        unsafe { self.ptr.as_ref() }
    }
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.header().kind as u32
    }
    #[inline(always)]
    pub fn len(self) -> usize {
        self.header().other as usize
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.ptr.as_ptr() as usize
    }
    #[inline(always)]
    pub fn scalars(self) -> &'a [u8] {
        ObjRef::<'a, F> { ptr: self.ptr, _fields: PhantomData }.scalars()
    }
    /// The constructor, if it is in memory of its own.
    #[inline(always)]
    pub fn obj(self) -> Option<ObjRef<'a, F>> {
        (count_get(&self.header().count) != 0).then_some(ObjRef { ptr: self.ptr, _fields: PhantomData })
    }
    /// Field `i`, if it has one.
    #[inline(always)]
    pub fn field(self, i: usize) -> Option<Field<'a, F>> {
        if i >= self.len() {
            return None;
        }
        Some(match self.obj() {
            Some(o) => Field::Heap(&o.fields()[i]),
            None => FileRef { ptr: self.ptr, _fields: PhantomData }.get(8 + 8 * i),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    #[test]
    fn fields_and_scalars() {
        let o = Obj::new(Info::new(3), 3, 5, |i| i * 10);
        assert_eq!(o.fields(), &[0, 10, 20]);
        assert_eq!(o.scalars(), &[0; 5]);
        assert_eq!(o.info().tag(), 3);
        assert_eq!(o.len(), 3);
    }

    #[test]
    fn from_an_array() {
        let o = Obj::from_array(Info::new(5), [Rc::new(1), Rc::new(2)], &[1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!((*o.fields()[0], *o.fields()[1]), (1, 2));
        assert_eq!(o.scalars(), &[1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!((o.info().tag(), o.len()), (5, 2));
        let f = o.fields()[1].clone();
        drop(o);
        assert_eq!(Rc::strong_count(&f), 1);
        let e: Obj<u64> = Obj::from_array(Info::new(0), [], &[]);
        assert!(e.is_empty() && e.scalars().is_empty());
    }

    #[test]
    fn sharing_and_changing() {
        let mut a = Obj::new(Info::new(1), 2, 3, |i| Rc::new(i));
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
        assert_eq!(b.info().tag(), 4);
        // The field that both have is shared, and freed once.
        assert_eq!(Rc::strong_count(&a.fields()[1]), 2);
        drop(a);
        assert_eq!(Rc::strong_count(&b.fields()[1]), 1);
    }

    #[test]
    fn empty_and_large() {
        let o: Obj<u64> = Obj::new(Info::new(0), 0, 0, |_| 0);
        assert!(o.is_empty() && o.scalars().is_empty());
        let o = Obj::new(Info::new(0), 255, 100, |i| vec![i]);
        assert_eq!(o.fields()[254], vec![254]);
        assert_eq!(o.scalars().len(), 100);
    }

    #[test]
    fn freed_once() {
        let x = Rc::new(());
        let o = Obj::new(Info::new(0), 4, 0, |_| x.clone());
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
        let o = W::from_obj(Obj::new(Info::new(2), 2, 1, |i| i as u64 + 40));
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

    /// Memory for a span, at a multiple of 64 KiB, kept for good.
    fn span_memory(len: usize) -> &'static mut [u8] {
        let l = Layout::from_size_align(len, Span::ALIGN).unwrap();
        // SAFETY: the layout is not empty, and the memory is zeroed, kept and given out once.
        unsafe {
            let p = std::alloc::alloc_zeroed(l);
            assert!(!p.is_null());
            std::slice::from_raw_parts_mut(p, len)
        }
    }

    fn put(b: &mut [u8], at: usize, words: &[u64]) {
        for (i, w) in words.iter().enumerate() {
            b[at + 8 * i..at + 8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
    }

    /// A header as Lean writes one: count 0, then the size, the other byte and the kind.
    fn head(size: u64, other: u64, kind: u64) -> u64 {
        kind << 56 | other << 48 | size << 32
    }

    type W = Word<u64>;

    #[test]
    fn objects_of_files() {
        let b = span_memory(256);
        let base = b.as_ptr() as u64;
        // A string, a constructor with two fields and 8 bytes of scalars, and an array of two.
        put(b, 16, &[head(0, 0, 249), 3, 3, 2]);
        b[48..51].copy_from_slice(b"hi\0");
        put(b, 56, &[head(32, 2, 1), base + 16, 5 << 1 | 1, 7]);
        put(b, 88, &[head(0, 0, 246), 2, 2, base + 56, 1]);
        let span = Span::new(b).unwrap();
        let Some(Reach::Word(r)) = span.reach::<W>(base + 88, 256) else { panic!() };
        let Is::File(a) = r.is() else { panic!() };
        assert_eq!((a.kind(), a.len(), a.addr() as u64), (FileKind::Array, 2, base + 88));
        assert!(r.as_obj().is_none() && r.as_ctor().is_none() && r.downcast::<String>().is_none());
        assert!(matches!(a.get_field(1), Some(Field::Word(n)) if matches!(n.is(), Is::Nat(0))));
        assert!(a.get_field(2).is_none());
        let Some(Field::Word(c)) = a.get_field(0) else { panic!() };
        let ctor = c.as_ctor().unwrap();
        assert!(c.as_obj().is_none() && ctor.obj().is_none());
        assert_eq!((ctor.tag(), ctor.len(), ctor.scalars(), ctor.addr() as u64), (1, 2, &7u64.to_le_bytes()[..], base + 56));
        assert!(matches!(ctor.field(1), Some(Field::Word(n)) if matches!(n.is(), Is::Nat(5))));
        let Some(Field::Word(s)) = ctor.field(0) else { panic!() };
        let Is::File(s) = s.is() else { panic!() };
        assert_eq!((s.kind(), s.bytes()), (FileKind::Str, &b"hi"[..]));
        // Never counted, and never freed.
        let w = c.to_owned();
        let more = w.clone();
        assert_eq!((w.count(), c.count()), (0, 0));
        drop((w, more));
        assert_eq!(ctor.tag(), 1);
    }

    #[test]
    fn what_a_file_cannot_refer_to() {
        let b = span_memory(512);
        let base = b.as_ptr() as u64;
        put(b, 0, &[head(16, 1, 0), 1]);
        // Fields that refer to: itself; after it; not to the start of a word; before the span;
        // an object that is counted; one of a kind that files do not have; one that is too long.
        put(b, 16, &[head(16, 1, 0), base + 16]);
        put(b, 32, &[head(16, 1, 0), base + 48]);
        put(b, 48, &[head(16, 1, 0), base + 4]);
        put(b, 64, &[head(16, 1, 0), base - 8]);
        put(b, 80, &[head(8, 0, 0) | 1]);
        put(b, 88, &[head(16, 1, 0), base + 80]);
        put(b, 104, &[head(8, 0, 254)]);
        put(b, 112, &[head(16, 1, 0), base + 104]);
        put(b, 128, &[head(64, 0, 0)]);
        put(b, 136, &[head(16, 1, 0), base + 128]);
        put(b, 152, &[head(0, 0, 246), u64::MAX]);
        put(b, 168, &[head(16, 1, 0), base + 152]);
        let span = Span::new(b).unwrap();
        for at in [16, 32, 48, 64, 88, 112, 136, 168] {
            let Some(Reach::Word(r)) = span.reach::<W>(base + at, 512) else { panic!("{at}") };
            assert!(matches!(r.as_ctor().unwrap().field(0), Some(Field::Bad)), "{at}");
        }
        // A word that is a number is one.
        assert!(matches!(span.reach::<W>(base + 0, 512), Some(Reach::Word(_))));
        assert!(span.reach::<W>(base + 16, 16).is_none(), "beyond what was asked");
        assert!(span.reach::<W>(base + 80, 512).is_none(), "counted");
        assert!(span.reach::<W>(base + 512, 1024).is_none(), "beyond the span");
        // Not at a multiple of 64 KiB.
        let odd = span_memory(Span::ALIGN + 8);
        assert!(Span::new(&mut odd[8..]).is_err());
    }

    #[test]
    fn large_numbers_of_files() {
        let b = span_memory(128);
        let base = b.as_ptr() as u64;
        // Two digits, negative.
        put(b, 0, &[head(0, 0, 250), ((-2i32) as u32 as u64) << 32 | 2, 0, 3, 4]);
        put(b, 40, &[head(16, 1, 0), base]);
        let span = Span::new(b).unwrap();
        let Some(Reach::Word(r)) = span.reach::<W>(base + 40, 128) else { panic!() };
        let Some(Field::Big(d)) = r.as_ctor().unwrap().field(0) else { panic!() };
        assert_eq!(d.len(), 40);
        assert!(matches!(span.reach::<W>(base, 39), None));
    }

    #[test]
    fn constructors_of_both_kinds() {
        let o = W::from_obj(Obj::new(Info::new(3), 2, 3, |i| i as u64));
        let c = o.borrow().as_ctor().unwrap();
        assert_eq!((c.tag(), c.len(), c.scalars().len()), (3, 2, 3));
        assert!(c.obj().is_some() && matches!(c.field(1), Some(Field::Heap(1))) && c.field(2).is_none());
    }

    #[test]
    fn refs() {
        type W = Word<u64>;
        let o = W::from_obj(Obj::new(Info::new(4), 2, 3, |i| i as u64 + 5));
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
