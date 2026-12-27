//! The objects of constructors: the only unsafe code for values, as `lean-machine-map` is for
//! files and `lean-machine-sandbox` for the system.
//!
//! An object is one allocation: a header, with the reference count, the tag, the allocation number
//! and the number of fields and of bytes of scalars; then the fields; then the scalars. A value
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

#[cfg(not(feature = "atomic"))]
type Count = std::cell::Cell<usize>;
#[cfg(feature = "atomic")]
type Count = std::sync::atomic::AtomicUsize;

/// The allocation number, and the tag in the lowest 16 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct Info(u64);

impl Info {
    #[inline(always)]
    pub fn new(tag: u32, id: u64) -> Info {
        debug_assert!(tag < 1 << 16 && id < 1 << 48);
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

#[repr(C)]
struct Header {
    count: Count,
    info: Info,
    fields: u32,
    scalars: u32,
}

/// A reference to an object with fields of type `F`.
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

impl<F> Obj<F> {
    /// An object of `fields` fields, `f(i)` for each in order, and `scalars` bytes of scalars, all 0.
    #[inline]
    pub fn new(info: Info, fields: usize, scalars: usize, mut f: impl FnMut(usize) -> F) -> Obj<F> {
        let (n, m) = (u32::try_from(fields).unwrap_or_else(|_| too_large()), u32::try_from(scalars).unwrap_or_else(|_| too_large()));
        let (l, at_fields, at_scalars) = layout::<F>(fields, scalars);
        // SAFETY: the layout is not empty, as it has the header. Every part is written before the
        // object is given out: the header, each field, and the scalars. If `f` panics, the
        // allocation and the fields written so far are leaked, which is safe.
        unsafe {
            let p = alloc(l);
            if p.is_null() {
                handle_alloc_error(l)
            }
            let h = p as *mut Header;
            h.write(Header { count: Count::new(1), info, fields: n, scalars: m });
            let fs = p.add(at_fields) as *mut F;
            for i in 0..fields {
                fs.add(i).write(f(i));
            }
            p.add(at_scalars).write_bytes(0, scalars);
            Obj { ptr: NonNull::new_unchecked(h), _fields: PhantomData }
        }
    }
    #[inline(always)]
    fn header(&self) -> &Header {
        // SAFETY: the header lives as long as a reference to the object.
        unsafe { self.ptr.as_ref() }
    }
    #[inline(always)]
    pub fn info(&self) -> Info {
        self.header().info
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.header().fields as usize
    }
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline(always)]
    fn places(&self) -> (*mut F, *mut u8, usize, usize) {
        let h = self.header();
        let (n, m) = (h.fields as usize, h.scalars as usize);
        let (_, at_fields, at_scalars) = layout::<F>(n, m);
        let p = self.ptr.as_ptr() as *mut u8;
        // SAFETY: both are within the allocation, which `layout` gave for these numbers.
        unsafe { (p.add(at_fields) as *mut F, p.add(at_scalars), n, m) }
    }
    #[inline(always)]
    pub fn fields(&self) -> &[F] {
        let (fs, _, n, _) = self.places();
        // SAFETY: `n` fields were written by `new`, and can only change through `&mut self`.
        unsafe { std::slice::from_raw_parts(fs, n) }
    }
    #[inline(always)]
    pub fn scalars(&self) -> &[u8] {
        let (_, s, _, m) = self.places();
        // SAFETY: as for the fields.
        unsafe { std::slice::from_raw_parts(s, m) }
    }
    /// How many references there are to the object.
    #[inline(always)]
    pub fn count(&self) -> usize {
        #[cfg(not(feature = "atomic"))]
        return self.header().count.get();
        #[cfg(feature = "atomic")]
        return self.header().count.load(std::sync::atomic::Ordering::Acquire);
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
    pub fn get_mut(&mut self) -> Option<(&mut Info, &mut [F], &mut [u8])> {
        if self.count() != 1 {
            return None;
        }
        let (fs, s, n, m) = self.places();
        // SAFETY: nothing else refers to the object, and `&mut self` keeps it so while these live.
        // The three parts do not overlap.
        unsafe { Some((&mut (*self.ptr.as_ptr()).info, std::slice::from_raw_parts_mut(fs, n), std::slice::from_raw_parts_mut(s, m))) }
    }
}

impl<F: Clone> Obj<F> {
    /// The same as `get_mut`, but copies the object first if something else refers to it. The copy
    /// has the same allocation number, as with `Rc::make_mut`.
    #[inline]
    pub fn make_mut(&mut self) -> (&mut Info, &mut [F], &mut [u8]) {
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
        if self.header().count.fetch_add(1, std::sync::atomic::Ordering::Relaxed) > isize::MAX as usize {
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
        // dropped once, and then the allocation is given back with the layout it was made with.
        unsafe {
            std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(fs, n));
            dealloc(self.ptr.as_ptr() as *mut u8, l);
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
    fn sharing_and_changing() {
        let mut a = Obj::new(Info::new(1, 5), 2, 3, |i| Rc::new(i));
        {
            let (info, fs, s) = a.get_mut().unwrap();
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
        let o = Obj::new(Info::new(0, 1), 1000, 100, |i| vec![i]);
        assert_eq!(o.fields()[999], vec![999]);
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
}
