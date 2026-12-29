//! The allocator of the machine's programs: the only unsafe code for memory, as `lean-machine-obj`
//! is for values.
//!
//! Almost every allocation of a program is a small object, freed soon after it is made. These are
//! kept by size, in steps of 8 bytes up to 512, as in Lean's runtime, in lists of free blocks that each thread has of its
//! own: making one takes a block from the list, and freeing it puts it back,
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

/// The step between sizes, which is also the alignment of every block. A block whose size is a
/// multiple of 16 is also aligned to 16: chunks are, and are cut in blocks of one size.
const STEP: usize = 8;
/// The number of sizes kept.
const SIZES: usize = 64;
/// The largest size kept.
pub const LARGEST: usize = STEP * SIZES;
/// How much memory a list gets from the system at a time.
const CHUNK: usize = 1 << 16;

/// The allocator: see the crate's documentation.
pub struct Small;

thread_local! {
    /// The first free block of each size; each free block starts with the address of the next.
    static FREE: [Cell<*mut u8>; SIZES] = const { [const { Cell::new(null_mut()) }; SIZES] };
}

/// The list for a layout, if it is kept.
#[inline(always)]
fn size(l: Layout) -> Option<usize> {
    let n = l.size().max(1);
    match l.align() {
        ..=STEP if n <= LARGEST => Some(n.div_ceil(STEP) - 1),
        16 if n <= LARGEST => Some(n.div_ceil(16) * 2 - 1),
        _ => None,
    }
}

/// A layout of the whole block of list `i`.
#[inline(always)]
fn block(i: usize) -> Layout {
    let b = (i + 1) * STEP;
    // SAFETY: the size is a multiple of the alignment, a power of two, and small.
    unsafe { Layout::from_size_align_unchecked(b, if b % 16 == 0 { 16 } else { STEP }) }
}

/// A new chunk for list `i`, cut into blocks: the first is given out, and the others go to the list,
/// which is empty.
#[cold]
#[inline(never)]
fn refill(head: &Cell<*mut u8>, i: usize) -> *mut u8 {
    let b = (i + 1) * STEP;
    let n = CHUNK / b;
    // SAFETY: a nonzero size and a valid alignment.
    let chunk = unsafe { System.alloc(Layout::from_size_align_unchecked(n * b, 16)) };
    if chunk.is_null() {
        return chunk;
    }
    let mut next = null_mut();
    for k in (1..n).rev() {
        // SAFETY: block `k` is in the chunk, aligned for a pointer, and not given out.
        unsafe {
            let p = chunk.add(k * b);
            (p as *mut *mut u8).write(next);
            next = p;
        }
    }
    head.set(next);
    chunk
}

// SAFETY: a block given out is `(i + 1) * STEP` bytes, aligned to `STEP`, and to 16 if its size is
// a multiple of 16, which is the size of the blocks for alignment 16; and in no list until it
// is freed; a layout's size and alignment decide its list, the same when it is freed. When the
// lists of this thread cannot be reached, as while it ends, the block is made and freed by the
// system's allocator in the size of the whole block, so that it can go to a list either way.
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
        .unwrap_or_else(|_| unsafe { System.alloc(block(i)) })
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
            let q = a.alloc(Layout::from_size_align(20, 4).unwrap());
            assert_eq!(p, q, "the same size, 24 bytes, takes the block freed last");
            a.dealloc(q, Layout::from_size_align(20, 4).unwrap());
            let r = a.alloc(Layout::from_size_align(24, 16).unwrap());
            assert!(r as usize % 16 == 0, "aligned to 16 when asked");
            a.dealloc(r, Layout::from_size_align(24, 16).unwrap());
        }
    }

    #[test]
    fn many_of_each_size() {
        let a = Small;
        for (size, align) in [8, 16].into_iter().flat_map(|al| [1, 16, 17, 24, 100, 512, 513, 4096].map(|s| (s, al))) {
            let l = Layout::from_size_align(size, align).unwrap();
            let ps: Vec<*mut u8> = (0..300).map(|_| unsafe { a.alloc(l) }).collect();
            for (k, p) in ps.iter().enumerate() {
                assert!(!p.is_null() && *p as usize % align == 0);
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
