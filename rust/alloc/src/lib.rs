//! The allocator of the machine's programs: the only unsafe code for memory, as `lean-machine-obj`
//! is for values.
//!
//! Almost every allocation of a program is a small object, freed soon after it is made. These are
//! kept by size, in steps of 16 bytes up to 512, in lists of free blocks that each thread has of its
//! own, as in Lean's runtime: making one takes a block from the list, and freeing it puts it back,
//! with no lock and nothing else to look at. A list that is empty gets a new chunk of memory from
//! the system, cut into blocks. Larger or more aligned allocations go to the system's allocator.
//!
//! A block that one thread frees goes to its own list, also if another thread made it. Memory in
//! the lists is not given back to the system: a program's small objects come and go, and the room
//! is used again. The cost is memory: room freed by objects of one size is not used for another.
//!
//! Chunks are aligned to their size, and each starts with the size of its blocks and a word for each
//! block, which the machine's objects keep their allocation number in (`object`, `number`), so that
//! the objects themselves need no room for it. Objects too large for a list have it just before.
//!
//! Its tests run under Miri with `MIRIFLAGS=-Zmiri-ignore-leaks`, as the chunks stay allocated.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr::null_mut;
use std::sync::Mutex;

/// The step between sizes, which is also the alignment of every block.
const STEP: usize = 16;
/// The number of sizes kept.
const SIZES: usize = 32;
/// The largest size kept.
pub const LARGEST: usize = STEP * SIZES;
/// How much memory a list gets at a time: a chunk, aligned to its size.
const CHUNK: usize = 1 << 16;
/// How much memory is asked of the system at a time, to cut into chunks: aligned to 2 MiB, so that
/// the system can give it in pages of that size.
const SLAB: usize = 1 << 25;
const SLAB_ALIGN: usize = 1 << 21;
/// The start of a chunk: where its first block is, and `2^32 / size` of its blocks, rounded up, to
/// find a block's number by multiplying instead of dividing.
const META: usize = 16;

/// The allocator: see the crate's documentation.
pub struct Small;

thread_local! {
    /// The first free block of each size; each free block starts with the address of the next.
    static FREE: [Cell<*mut u8>; SIZES] = const { [const { Cell::new(null_mut()) }; SIZES] };
}

/// The list for a layout, if it is kept.
#[inline(always)]
fn size(l: Layout) -> Option<usize> {
    (l.size() <= LARGEST && l.align() <= STEP).then(|| l.size().max(1).div_ceil(STEP) - 1)
}

/// The last slab, and how much of it is cut into chunks.
struct Slab {
    base: *mut u8,
    used: usize,
}
// SAFETY: the slab is only reached under the lock, and its chunks are given to one list each.
unsafe impl Send for Slab {}
static SLABS: Mutex<Slab> = Mutex::new(Slab { base: null_mut(), used: SLAB });

/// A new chunk, aligned to `CHUNK`, or null.
fn chunk() -> *mut u8 {
    let mut s = SLABS.lock().unwrap_or_else(|e| e.into_inner());
    if s.used == SLAB {
        // SAFETY: a nonzero size and a valid alignment.
        let base = unsafe { System.alloc(Layout::from_size_align_unchecked(SLAB, SLAB_ALIGN)) };
        if base.is_null() {
            return base;
        }
        *s = Slab { base, used: 0 };
    }
    // SAFETY: `used` is below `SLAB`, so the chunk is in the slab.
    let c = unsafe { s.base.add(s.used) };
    s.used += CHUNK;
    c
}

/// How many blocks of `b` bytes a chunk has, and where the first is.
#[inline(always)]
fn cut(b: usize) -> (usize, usize) {
    let mut n = (CHUNK - META) / (b + 8);
    loop {
        let first = (META + 8 * n).next_multiple_of(16);
        if first + n * b <= CHUNK {
            return (n, first);
        }
        n -= 1;
    }
}

/// A new chunk for list `i`, cut into blocks: the first is given out, and the others go to the list,
/// which is empty.
#[cold]
#[inline(never)]
fn refill(head: &Cell<*mut u8>, i: usize) -> *mut u8 {
    let b = (i + 1) * STEP;
    let chunk = chunk();
    if chunk.is_null() {
        return chunk;
    }
    let (n, first) = cut(b);
    // SAFETY: the chunk is `CHUNK` bytes, aligned to `CHUNK`, and nothing else uses it: its start
    // says what it is cut in, and block `k` is in it, aligned for a pointer, and not given out.
    unsafe {
        (chunk as *mut usize).write(first);
        (chunk as *mut u64).add(1).write((1u64 << 32).div_ceil(b as u64));
        let mut next = null_mut();
        for k in (1..n).rev() {
            let p = chunk.add(first + k * b);
            (p as *mut *mut u8).write(next);
            next = p;
        }
        head.set(next);
        chunk.add(first)
    }
}

/// Lists for when those of the thread cannot be reached, as while it ends: shared, behind a lock.
static FALLBACK: Mutex<[usize; SIZES]> = Mutex::new([0; SIZES]);

/// A block of list `i` from `FALLBACK`.
#[cold]
fn fallback(i: usize) -> *mut u8 {
    let mut lists = FALLBACK.lock().unwrap_or_else(|e| e.into_inner());
    let head = Cell::new(lists[i] as *mut u8);
    let p = head.get();
    let p = if p.is_null() {
        refill(&head, i)
    } else {
        // SAFETY: a free block starts with the address of the next.
        head.set(unsafe { (p as *mut *mut u8).read() });
        p
    };
    lists[i] = head.get() as usize;
    p
}

// SAFETY: a block given out is `(i + 1) * STEP` bytes, aligned to `STEP`, in a chunk, and in no
// list until it is freed; a layout's size and alignment decide its list, the same when it is freed.
// When the lists of this thread cannot be reached, as while it ends, blocks come from `FALLBACK`,
// which are in chunks too, and one freed then stays allocated.
unsafe impl GlobalAlloc for Small {
    #[inline(always)]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let Some(i) = size(l) else { return unsafe { System.alloc(l) } };
        FREE.try_with(|free| {
            let head = &free[i];
            let p = head.get();
            if p.is_null() {
                return refill(head, i);
            }
            // SAFETY: a free block starts with the address of the next.
            head.set(unsafe { (p as *mut *mut u8).read() });
            p
        })
        .unwrap_or_else(|_| fallback(i))
    }

    #[inline(always)]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let Some(i) = size(l) else { return unsafe { System.dealloc(p, l) } };
        let kept = FREE.try_with(|free| {
            let head = &free[i];
            // SAFETY: the block is the caller's to give back, and large enough for a pointer.
            unsafe { (p as *mut *mut u8).write(head.get()) };
            head.set(p);
        });
        if kept.is_err() {
            // The block stays allocated: it may be part of a chunk.
        }
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        // SAFETY: as the trait requires of the caller.
        let to = unsafe { Layout::from_size_align_unchecked(new, l.align()) };
        match (size(l), size(to)) {
            (None, None) => unsafe { System.realloc(p, l, new) },
            (Some(a), Some(b)) if a == b => p,
            _ => {
                let q = unsafe { self.alloc(to) };
                if !q.is_null() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(p, q, l.size().min(new));
                        self.dealloc(p, l);
                    }
                }
                q
            }
        }
    }
}

/// The list of an object of `size` bytes, if it is kept in one.
#[inline(always)]
fn object_list(size: usize) -> Option<usize> {
    (size <= LARGEST).then(|| size.max(1).div_ceil(STEP) - 1)
}

/// The layout of an object of `size` bytes that no list keeps: 16 bytes before it, for its number.
#[inline(always)]
fn large(size: usize) -> Layout {
    Layout::from_size_align(size.checked_add(16).unwrap_or(usize::MAX), 16).unwrap_or_else(|_| std::process::abort())
}

/// Memory for an object of `size` bytes, aligned to 16, with a word for its number (`number`); or
/// null. It is given back with `free_object`, of the same size.
#[inline(always)]
pub fn object(size: usize) -> *mut u8 {
    match object_list(size) {
        // SAFETY: the size is below `LARGEST`, and the alignment is `STEP`, so this is list `i`.
        Some(_) => unsafe { Small.alloc(Layout::from_size_align_unchecked(size.max(1), STEP)) },
        None => {
            // SAFETY: the layout is not empty.
            let p = unsafe { System.alloc(large(size)) };
            if p.is_null() { p } else { p.wrapping_add(16) }
        }
    }
}

/// Gives back an object's memory.
///
/// # Safety
///
/// `p` came from `object(size)`, with the same `size`, and is not used again.
#[inline(always)]
pub unsafe fn free_object(p: *mut u8, size: usize) {
    match object_list(size) {
        // SAFETY: as `object` made it.
        Some(_) => unsafe { Small.dealloc(p, Layout::from_size_align_unchecked(size.max(1), STEP)) },
        None => unsafe { System.dealloc(p.sub(16), large(size)) },
    }
}

/// The word that the object at `p`, of `size` bytes, keeps its number in.
///
/// # Safety
///
/// `p` came from `object(size)`, with the same `size`, and is not freed. The word is the object's:
/// it is read and written as its other parts are.
#[inline(always)]
pub unsafe fn number(p: *mut u8, size: usize) -> *mut u64 {
    match object_list(size) {
        Some(_) => {
            // SAFETY: the block is in a chunk aligned to `CHUNK`, which starts with where the first
            // block is and the inverse of their size, then a word for each block. A block starts a
            // multiple of the size after the first, `k * b`, and `k * b * ceil(2^32 / b) / 2^32` is
            // `k` for `k * b` below 2^16, as the excess is below `k * b / 2^32`.
            unsafe {
                let chunk = p.sub(p as usize & (CHUNK - 1));
                let first = (chunk as *const usize).read();
                let inv = (chunk as *const u64).add(1).read();
                let k = ((p as usize - chunk as usize - first) as u64 * inv >> 32) as usize;
                chunk.add(META + 8 * k) as *mut u64
            }
        }
        // SAFETY: `object` left 16 bytes before it.
        None => unsafe { p.sub(8) as *mut u64 },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_of_objects() {
        let sizes = [8, 16, 24, 40, 100, 512, 513, 2000];
        let mut objs = vec![];
        for (k, &size) in sizes.iter().cycle().take(sizes.len() * 50).enumerate() {
            let p = object(size);
            assert!(!p.is_null() && p as usize % 16 == 0);
            unsafe {
                p.write_bytes(0xAB, size);
                number(p, size).write(k as u64);
            }
            objs.push((p, size, k as u64));
        }
        for &(p, size, k) in &objs {
            unsafe {
                assert_eq!(number(p, size).read(), k, "a number kept");
                assert!((0..size).all(|j| *p.add(j) == 0xAB), "an object kept: numbers are elsewhere");
            }
        }
        for (p, size, _) in objs {
            unsafe { free_object(p, size) };
        }
    }

    #[test]
    fn blocks_are_used_again() {
        let a = Small;
        let l = Layout::from_size_align(24, 8).unwrap();
        unsafe {
            let p = a.alloc(l);
            p.write_bytes(7, 24);
            a.dealloc(p, l);
            let q = a.alloc(Layout::from_size_align(32, 16).unwrap());
            assert_eq!(p, q, "the same size, 32 bytes, takes the block freed last");
            a.dealloc(q, Layout::from_size_align(32, 16).unwrap());
        }
    }

    #[test]
    fn many_of_each_size() {
        let a = Small;
        for size in [1, 16, 17, 100, 512, 513, 4096] {
            let l = Layout::from_size_align(size, 8).unwrap();
            let ps: Vec<*mut u8> = (0..300).map(|_| unsafe { a.alloc(l) }).collect();
            for (k, p) in ps.iter().enumerate() {
                assert!(!p.is_null() && *p as usize % 8 == 0);
                unsafe { p.write_bytes(k as u8, size) };
            }
            for (k, p) in ps.iter().enumerate() {
                assert!((0..size).all(|j| unsafe { *p.add(j) } == k as u8), "blocks overlap");
            }
            for p in ps {
                unsafe { a.dealloc(p, l) };
            }
        }
    }

    #[test]
    fn grows_and_shrinks() {
        let a = Small;
        let l = Layout::from_size_align(8, 8).unwrap();
        unsafe {
            let mut p = a.alloc(l);
            p.write_bytes(3, 8);
            let mut size = 8;
            for new in [40, 600, 5000, 300, 16] {
                p = a.realloc(p, Layout::from_size_align(size, 8).unwrap(), new);
                assert!((0..size.min(new).min(8)).all(|j| *p.add(j) == 3));
                size = new;
            }
            a.dealloc(p, Layout::from_size_align(size, 8).unwrap());
        }
    }

    #[test]
    fn freed_on_another_thread() {
        let l = Layout::from_size_align(64, 8).unwrap();
        let p = unsafe { Small.alloc(l) } as usize;
        std::thread::spawn(move || unsafe { Small.dealloc(p as *mut u8, l) }).join().unwrap();
        let q = std::thread::spawn(move || unsafe { Small.alloc(l) } as usize).join().unwrap();
        assert!(q != 0);
    }
}
