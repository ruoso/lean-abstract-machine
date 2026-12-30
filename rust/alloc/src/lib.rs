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
/// How much memory a list gets at a time: a chunk.
const CHUNK: usize = 1 << 16;
/// How much memory is asked of the system at a time, to cut into chunks: aligned to 2 MiB, so that
/// the system can give it in pages of that size.
const SLAB: usize = 1 << 25;
const SLAB_ALIGN: usize = 1 << 21;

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
    let n = CHUNK / b;
    // SAFETY: the chunk is `CHUNK` bytes, aligned to `CHUNK`, and nothing else uses it: block `k`
    // is in it, aligned for a pointer, and not given out.
    unsafe {
        let mut next = null_mut();
        for k in (1..n).rev() {
            let p = chunk.add(k * b);
            (p as *mut *mut u8).write(next);
            next = p;
        }
        head.set(next);
        chunk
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

#[cfg(test)]
mod tests {
    use super::*;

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
