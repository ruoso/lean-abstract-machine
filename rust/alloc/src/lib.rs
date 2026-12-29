//! The allocator of the machine's programs: the only unsafe code for memory, as `lean-machine-obj`
//! is for values.
//!
//! Almost every allocation of a program is a small object, freed soon after it is made. These are
//! kept by size, in steps of 16 bytes up to 512, in lists of free blocks that each thread has of its
//! own, as in Lean's runtime: making one takes a block from the list, and freeing it puts it back,
//! with no lock and nothing else to look at. A list that is empty gets a new chunk of memory from
//! the system, cut into blocks. Larger or more aligned allocations go to the system's allocator.
//!
//! A block that one thread frees goes to its own list, also if another thread made it. So that free
//! blocks do not pile up in threads that do not need them, a thread keeps few: when a list grows
//! long, it goes whole to a list of lists that all threads share, and a thread whose list is empty
//! takes one from there before it asks the system. Memory is not given back to the system: a
//! program's small objects come and go, and the room is used again.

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
/// How much memory a list gets from the system at a time.
const CHUNK: usize = 1 << 16;

/// The allocator: see the crate's documentation.
pub struct Small;

/// How many blocks of list `i` a thread has before they go to the shared lists: a chunk's worth.
#[inline(always)]
fn batch(i: usize) -> usize {
    CHUNK / ((i + 1) * STEP)
}

/// A thread's free blocks of one size, in a list: each free block starts with the address of the
/// next.
struct List {
    head: Cell<*mut u8>,
    /// How many there are, at most: it decides when the list goes aside, not where it ends.
    n: Cell<usize>,
    /// A list that was long enough, kept to use next.
    spare: Cell<*mut u8>,
}

thread_local! {
    static FREE: [List; SIZES] = const {
        [const { List { head: Cell::new(null_mut()), n: Cell::new(0), spare: Cell::new(null_mut()) } }; SIZES]
    };
}

/// For each size, the lists that threads gave up, by address: the first block of each list has the
/// address of the next list after that of its next block.
static SHARED: [Mutex<usize>; SIZES] = [const { Mutex::new(0) }; SIZES];

fn shared(i: usize) -> std::sync::MutexGuard<'static, usize> {
    SHARED[i].lock().unwrap_or_else(|e| e.into_inner())
}

/// Give a list to the shared lists of size `i`.
#[cold]
#[inline(never)]
fn give(i: usize, list: *mut u8) {
    let mut first = shared(i);
    // SAFETY: the list's first block is free, and has room for two addresses.
    unsafe { (list as *mut usize).add(1).write(*first) };
    *first = list as usize;
}

/// A list from the shared lists of size `i`, or null.
fn take(i: usize) -> *mut u8 {
    let mut first = shared(i);
    let list = *first as *mut u8;
    if !list.is_null() {
        // SAFETY: as in `give`.
        *first = unsafe { (list as *mut usize).add(1).read() };
    }
    list
}

/// The list for a layout, if it is kept.
#[inline(always)]
fn size(l: Layout) -> Option<usize> {
    (l.size() <= LARGEST && l.align() <= STEP).then(|| l.size().max(1).div_ceil(STEP) - 1)
}

/// A layout of the whole block of list `i`.
#[inline(always)]
fn block(i: usize) -> Layout {
    // SAFETY: the size is a multiple of the alignment, a power of two, and small.
    unsafe { Layout::from_size_align_unchecked((i + 1) * STEP, STEP) }
}

/// A block for an empty list `i`: from its spare list, a shared list or a new chunk, of which the
/// others go to the list.
#[cold]
#[inline(never)]
fn refill(list: &List, i: usize) -> *mut u8 {
    let mut more = list.spare.replace(null_mut());
    if more.is_null() {
        more = take(i);
    }
    if !more.is_null() {
        // SAFETY: a free block starts with the address of the next.
        list.head.set(unsafe { (more as *mut *mut u8).read() });
        list.n.set(batch(i) - 1);
        return more;
    }
    let head = &list.head;
    let b = (i + 1) * STEP;
    let n = CHUNK / b;
    // SAFETY: a nonzero size and a valid alignment.
    let chunk = unsafe { System.alloc(Layout::from_size_align_unchecked(n * b, STEP)) };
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
    list.n.set(n - 1);
    chunk
}

// SAFETY: a block given out is `(i + 1) * STEP` bytes, aligned to `STEP`, and in no list until it
// is freed; a layout's size and alignment decide its list, the same when it is freed. When the
// lists of this thread cannot be reached, as while it ends, the block is made and freed by the
// system's allocator in the size of the whole block, so that it can go to a list either way.
unsafe impl GlobalAlloc for Small {
    #[inline(always)]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let Some(i) = size(l) else { return unsafe { System.alloc(l) } };
        FREE.try_with(|free| {
            let list = &free[i];
            let p = list.head.get();
            if p.is_null() {
                return refill(list, i);
            }
            // SAFETY: a free block starts with the address of the next.
            list.head.set(unsafe { (p as *mut *mut u8).read() });
            list.n.set(list.n.get().saturating_sub(1));
            p
        })
        .unwrap_or_else(|_| unsafe { System.alloc(block(i)) })
    }

    #[inline(always)]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let Some(i) = size(l) else { return unsafe { System.dealloc(p, l) } };
        let kept = FREE.try_with(|free| {
            let list = &free[i];
            // SAFETY: the block is the caller's to give back, and large enough for a pointer.
            unsafe { (p as *mut *mut u8).write(list.head.get()) };
            list.head.set(p);
            let n = list.n.get() + 1;
            if n >= batch(i) {
                // The list is long: it is kept aside, and the one kept before goes to the others.
                let old = list.spare.replace(p);
                if !old.is_null() {
                    give(i, old);
                }
                list.head.set(null_mut());
                list.n.set(0);
            } else {
                list.n.set(n);
            }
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
