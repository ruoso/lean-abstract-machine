//! A counted reference, as `std::rc::Rc` and `std::sync::Arc` are, whose object is counted in one
//! of three ways, as in Lean's runtime:
//!
//! - **local**, the way every object starts: only the thread that made it counts it, with plain
//!   loads and stores, and frees it at the end;
//! - **shared**: any thread counts it, atomically, and the last one frees it;
//! - **immortal**: nobody counts it, and it is never freed.
//!
//! `share` and `freeze` change an object from local to the others, for its own thread. The program
//! does that to all objects that another thread can reach: what is not counted locally can be
//! copied between threads at no further cost.
//!
//! A local object can also be given to one other thread, which will count it instead (`send`): its
//! own thread must hold the only reference, and give it away. The object is then in transit: local,
//! but of no thread, and the first thread that counts it takes it. It is the only unsafe code for counting values, as
//! `lean-machine-map` is for files.
//!
//! **Why it is sound whatever the program does.** Every count is an atomic number, and a local one
//! is only written by its own thread: each copy or drop of a local object checks that it is made
//! by the thread that made the object, and stops the program if not. So when a program forgets to
//! share an object that another thread reaches, the result is that error, and never two threads
//! writing the same count. Other threads can still read the object itself, which nobody changes:
//! a change in place (`get_mut`) needs the only reference, and a thread that reaches an object
//! holds a counted reference to it or to what holds it.

#[cfg(any(miri, not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))))]
use std::cell::Cell;
use std::marker::PhantomData;
use std::ops::Deref;
use std::ptr::NonNull;
use std::sync::atomic::{fence, AtomicIsize, AtomicU64, Ordering::*};

/// The count: more than 0 for a local object, the number of references; less than 0 for a shared
/// one, minus the number; 0 for an immortal one. A shared object that is made immortal gets
/// `FROZEN` instead, far from the other numbers, and is immortal for as long as its count stays at
/// or below `STICKY`: other threads may be counting it at that moment, and those updates only move
/// it a little. Lean's runtime does the same.
///
/// The counting is the same for every type, on a header at the start of each object, so that the
/// code that copies and drops references does not depend on what they refer to. A program with
/// many kinds of objects then has one copy of that code, as with `Arc`.
#[repr(C)]
struct Inner<T> {
    head: Head,
    value: T,
}

#[repr(C)]
struct Head {
    count: AtomicIsize,
    /// The thread that counts it while it is local: the one that made it, or that took it back
    /// from being shared (`get_mut`).
    owner: AtomicU64,
}

impl Head {
    /// One reference more.
    #[inline(always)]
    fn up(&self) {
        let n = self.count.load(Relaxed);
        if n > 0 && n < isize::MAX && self.owner.load(Relaxed) == me() {
            self.count.store(n + 1, Relaxed);
        } else if n != 0 {
            self.up_else()
        }
    }

    #[inline(never)]
    fn up_else(&self) {
        let n = self.count.load(Relaxed);
        if n > 0 {
            if self.owner.load(Relaxed) != me() {
                adopt(&self.owner)
            }
            if n == isize::MAX {
                too_many()
            }
            self.count.store(n + 1, Relaxed);
        } else if n < 0 && n > STICKY {
            // More references than `-STICKY` cannot exist in memory.
            self.count.fetch_sub(1, Relaxed);
        }
    }

    /// One reference less. True if it was the last: the object is to be freed.
    #[inline(always)]
    fn down(&self) -> bool {
        let n = self.count.load(Relaxed);
        if n > 0 && self.owner.load(Relaxed) == me() {
            if n == 1 {
                return true;
            }
            self.count.store(n - 1, Relaxed);
            false
        } else if n == 0 {
            false
        } else {
            self.down_else()
        }
    }

    #[inline(never)]
    fn down_else(&self) -> bool {
        let n = self.count.load(Relaxed);
        if n > 0 {
            if self.owner.load(Relaxed) != me() {
                adopt(&self.owner)
            }
            if n == 1 {
                return true;
            }
            self.count.store(n - 1, Relaxed);
            false
        } else if n < 0 && n > STICKY {
            if self.count.fetch_add(1, Release) == -1 {
                // As `Arc` does: all that the other references did happens before the object goes.
                fence(Acquire);
                return true;
            }
            false
        } else {
            false
        }
    }
}

const FROZEN: isize = isize::MIN / 2;
const STICKY: isize = isize::MIN / 4;

pub struct Rc<T> {
    ptr: NonNull<Inner<T>>,
    _owns: PhantomData<Inner<T>>,
}

// Threads can hold references to the same object: their counts are atomic, and only the owner's
// thread writes a local one (see above). Dropping the last reference drops the value, maybe in
// another thread, and the value can be read by several.
unsafe impl<T: Send + Sync> Send for Rc<T> {}
unsafe impl<T: Send + Sync> Sync for Rc<T> {}

/// This thread's number, never 0 (Miri, which cannot run the instruction, uses the other way): the address of its control block, which the thread pointer
/// holds. It is one instruction, where a `thread_local!` here is two calls. Another thread may
/// get the same number once this one has ended, which only means that its local objects, if one
/// were still reachable by mistake, would not be told apart from the new thread's: the thread that
/// ended counts nothing any more.
#[cfg(all(target_os = "linux", target_arch = "x86_64", not(miri)))]
#[inline(always)]
fn me() -> u64 {
    let p: u64;
    // On x86-64 Linux the first word of the thread control block, at `%fs:0`, is its address
    // (the TLS ABI). Reading it changes nothing.
    unsafe { std::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) p, options(nostack, readonly, preserves_flags, pure)) };
    p
}

#[cfg(all(target_os = "linux", target_arch = "aarch64", not(miri)))]
#[inline(always)]
fn me() -> u64 {
    let p: u64;
    // The thread pointer register, which no two running threads share.
    unsafe { std::arch::asm!("mrs {}, tpidr_el0", out(reg) p, options(nostack, nomem, preserves_flags, pure)) };
    p
}

#[cfg(any(miri, not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))))]
static NEXT: AtomicU64 = AtomicU64::new(1);

#[cfg(any(miri, not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))))]
thread_local! {
    static ME: Cell<u64> = const { Cell::new(0) };
}

#[cfg(any(miri, not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))))]
#[inline(always)]
fn me() -> u64 {
    ME.with(|m| match m.get() {
        0 => {
            let n = NEXT.fetch_add(1, Relaxed);
            m.set(n);
            n
        }
        n => n,
    })
}

#[cold]
#[inline(never)]
fn foreign() -> ! {
    panic!("lean-machine-rc: an object that is local to one thread was counted by another")
}

/// A local object that this thread counts and is not its own: it is taken if it is in transit, and
/// otherwise the program stops.
#[cold]
#[inline(never)]
fn adopt(owner: &AtomicU64) {
    // What the sending thread did to the object happens before (it passed it by a lock as well).
    if owner.compare_exchange(0, me(), Acquire, Relaxed).is_err() {
        foreign()
    }
}

/// What `send` did with an object.
pub enum Sent {
    /// It is in transit now: what it refers to is to be sent too.
    Moved,
    /// It was shared or immortal: nothing to do for it, nor for what it refers to.
    Not,
    /// Something else refers to it: it has to be shared, with what it refers to.
    Counted,
}

#[cold]
#[inline(never)]
fn too_many() -> ! {
    std::process::abort()
}

impl<T> Rc<T> {
    /// A local object, of this thread.
    pub fn new(value: T) -> Rc<T> {
        let inner = Box::new(Inner { head: Head { count: AtomicIsize::new(1), owner: AtomicU64::new(me()) }, value });
        Rc { ptr: NonNull::from(Box::leak(inner)), _owns: PhantomData }
    }

    /// A shared object, which any thread can count from the start.
    pub fn new_shared(value: T) -> Rc<T> {
        let r = Rc::new(value);
        r.inner().head.count.store(-1, Relaxed);
        r
    }

    #[inline(always)]
    fn inner(&self) -> &Inner<T> {
        // The object stays while there is a reference to it.
        unsafe { self.ptr.as_ref() }
    }

    /// Whether `this` is the only reference, so that nothing else can reach the object.
    #[inline]
    fn unique(this: &Self) -> bool {
        let i = this.inner();
        match i.head.count.load(Relaxed) {
            1 => match i.head.owner.load(Relaxed) {
                0 => {
                    adopt(&i.head.owner);
                    true
                }
                o => o == me(),
            },
            // As `Arc` does: what the other references did before they went must be seen.
            -1 => i.head.count.load(Acquire) == -1,
            _ => false,
        }
    }

    /// The same, and then the object is local to this thread. What a shared object refers to has
    /// to be shared, and what is put into an object that is changed is not: so a shared one becomes
    /// local before it is changed. Nothing else can reach it meanwhile.
    #[inline]
    fn claim(this: &mut Self) -> bool {
        if !Rc::unique(this) {
            return false;
        }
        let i = this.inner();
        if i.head.count.load(Relaxed) == -1 {
            i.head.owner.store(me(), Relaxed);
            i.head.count.store(1, Relaxed);
        }
        true
    }

    /// The value to change, if `this` is the only reference. The object is then local.
    #[inline]
    pub fn get_mut(this: &mut Self) -> Option<&mut T> {
        // Nothing else refers to the object, and `this` is borrowed for as long as the result.
        Rc::claim(this).then(|| unsafe { &mut this.ptr.as_mut().value })
    }

    /// The value to change: this one if `this` is the only reference, else a local copy.
    #[inline]
    pub fn make_mut(this: &mut Self) -> &mut T
    where
        T: Clone,
    {
        if !Rc::claim(this) {
            *this = Rc::new(this.inner().value.clone());
        }
        unsafe { &mut this.ptr.as_mut().value }
    }

    /// The value, if `this` is the only reference.
    pub fn try_unwrap(this: Self) -> Result<T, Self> {
        if !Rc::unique(&this) {
            return Err(this);
        }
        let this = std::mem::ManuallyDrop::new(this);
        // The only reference, which is forgotten: the object is ours to take apart.
        let inner = unsafe { Box::from_raw(this.ptr.as_ptr()) };
        Ok(inner.value)
    }

    /// The number of references; for an immortal object, `usize::MAX`.
    pub fn strong_count(this: &Self) -> usize {
        match this.inner().head.count.load(Acquire) {
            n if n == 0 || n <= STICKY => usize::MAX,
            n => n.unsigned_abs(),
        }
    }

    pub fn as_ptr(this: &Self) -> *const T {
        &this.inner().value
    }

    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    /// Whether the object is local, that is, counted by its own thread only.
    pub fn is_local(this: &Self) -> bool {
        this.inner().head.count.load(Relaxed) > 0
    }

    /// Whether the object is immortal.
    pub fn is_immortal(this: &Self) -> bool {
        let n = this.inner().head.count.load(Relaxed);
        n == 0 || n <= STICKY
    }

    /// Make a local object shared. True if it was local: then what it refers to has to be shared
    /// too, before another thread can reach it. The object must be of this thread.
    pub fn share(this: &Self) -> bool {
        let i = this.inner();
        let n = i.head.count.load(Relaxed);
        if n <= 0 {
            return false;
        }
        if i.head.owner.load(Relaxed) != me() {
            adopt(&i.head.owner)
        }
        i.head.count.store(-n, Relaxed);
        true
    }

    /// Give a local object to another thread, if this reference is the only one and this thread
    /// gives it away: the object is then in transit until a thread counts it.
    pub fn send(this: &Self) -> Sent {
        let i = this.inner();
        match i.head.count.load(Relaxed) {
            1 => {
                let o = i.head.owner.load(Relaxed);
                if o != me() && o != 0 {
                    foreign()
                }
                i.head.owner.store(0, Relaxed);
                Sent::Moved
            }
            n if n > 1 => Sent::Counted,
            _ => Sent::Not,
        }
    }

    /// Make an object immortal. True if it was not: then what it refers to has to be frozen too, or
    /// shared. Any thread can freeze a shared object, and a local one of its own.
    pub fn freeze(this: &Self) -> bool {
        let i = this.inner();
        let n = i.head.count.load(Relaxed);
        if n > 0 {
            if i.head.owner.load(Relaxed) != me() {
                adopt(&i.head.owner)
            }
            i.head.count.store(0, Relaxed);
            true
        } else if n < 0 && n > STICKY {
            // Updates of other threads in flight may be lost or move it a little: it stays
            // immortal, and nothing frees it, as that needs the count to reach -1 from -1 away.
            i.head.count.store(FROZEN, Relaxed);
            true
        } else {
            false
        }
    }

    /// The last reference went.
    #[inline(never)]
    fn free(&mut self) {
        drop(unsafe { Box::from_raw(self.ptr.as_ptr()) });
    }
}

impl<T> Clone for Rc<T> {
    #[inline]
    fn clone(&self) -> Rc<T> {
        self.inner().head.up();
        Rc { ptr: self.ptr, _owns: PhantomData }
    }
}

impl<T> Drop for Rc<T> {
    #[inline]
    fn drop(&mut self) {
        if self.inner().head.down() {
            self.free()
        }
    }
}

impl<T> Deref for Rc<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        &self.inner().value
    }
}

impl<T: Default> Default for Rc<T> {
    fn default() -> Rc<T> {
        Rc::new(T::default())
    }
}

/// By value, as for `std::rc::Rc`.
impl<T: PartialEq> PartialEq for Rc<T> {
    fn eq(&self, other: &Rc<T>) -> bool {
        **self == **other
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Rc<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner().value.fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    /// Counts how many are dropped.
    struct Noted<'a>(&'a AtomicUsize);
    impl Drop for Noted<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Relaxed);
        }
    }

    #[test]
    fn a_local_object_goes_with_its_last_reference() {
        let gone = AtomicUsize::new(0);
        let a = Rc::new(Noted(&gone));
        let b = a.clone();
        assert_eq!(Rc::strong_count(&a), 2);
        drop(a);
        assert_eq!(gone.load(Relaxed), 0);
        drop(b);
        assert_eq!(gone.load(Relaxed), 1);
    }

    #[test]
    fn only_the_only_reference_changes_it_in_place() {
        let mut a = Rc::new(vec![1]);
        Rc::make_mut(&mut a).push(2);
        let b = a.clone();
        assert!(Rc::get_mut(&mut a).is_none());
        Rc::make_mut(&mut a).push(3);
        assert_eq!((&*a, &*b), (&vec![1, 2, 3], &vec![1, 2]));
        assert!(!Rc::ptr_eq(&a, &b));
        assert_eq!(Rc::try_unwrap(a).ok(), Some(vec![1, 2, 3]));
        let c = b.clone();
        let b = Rc::try_unwrap(b).unwrap_err();
        drop(c);
        assert_eq!(Rc::try_unwrap(b).ok(), Some(vec![1, 2]));
    }

    #[test]
    fn a_shared_object_is_counted_by_all_threads() {
        let gone = AtomicUsize::new(0);
        let a = Rc::new(Noted(&gone));
        assert!(Rc::share(&a) && !Rc::share(&a));
        std::thread::scope(|s| {
            for _ in 0..4 {
                let b = a.clone();
                s.spawn(move || {
                    for _ in 0..1000 {
                        drop(b.clone());
                    }
                    drop(b);
                });
            }
        });
        assert_eq!((Rc::strong_count(&a), gone.load(Relaxed)), (1, 0));
        let mut a = a;
        assert!(Rc::get_mut(&mut a).is_some());
        drop(a);
        assert_eq!(gone.load(Relaxed), 1);
    }

    #[test]
    fn the_last_reference_to_a_shared_object_can_be_in_another_thread() {
        let gone = AtomicUsize::new(0);
        let a = Rc::new(Noted(&gone));
        Rc::share(&a);
        std::thread::scope(|s| {
            s.spawn(move || drop(a));
        });
        assert_eq!(gone.load(Relaxed), 1);
    }

    #[test]
    fn an_immortal_object_is_never_dropped() {
        let gone = AtomicUsize::new(0);
        let mut a = Rc::new(Noted(&gone));
        assert!(Rc::freeze(&a) && Rc::is_immortal(&a));
        assert_eq!(Rc::strong_count(&a), usize::MAX);
        assert!(Rc::get_mut(&mut a).is_none());
        std::thread::scope(|s| {
            let b = a.clone();
            s.spawn(move || drop(b.clone()));
        });
        drop(a);
        assert_eq!(gone.load(Relaxed), 0);
    }

    #[test]
    fn a_shared_object_can_be_frozen_while_others_count_it() {
        let gone = AtomicUsize::new(0);
        let a = Rc::new(Noted(&gone));
        Rc::share(&a);
        std::thread::scope(|s| {
            for _ in 0..4 {
                let b = a.clone();
                s.spawn(move || {
                    for _ in 0..100 {
                        drop(b.clone());
                    }
                    drop(b);
                });
            }
            assert!(Rc::freeze(&a));
        });
        assert!(Rc::is_immortal(&a) && !Rc::freeze(&a));
        drop(a);
        assert_eq!(gone.load(Relaxed), 0);
    }

    #[test]
    fn a_shared_object_stays_shared() {
        let a = Rc::new(1);
        Rc::share(&a);
        assert!(!Rc::share(&a) && !Rc::is_immortal(&a) && !Rc::is_local(&a));
    }

    #[test]
    fn a_shared_object_becomes_local_to_be_changed() {
        let a = Rc::new(vec![1]);
        Rc::share(&a);
        let p = Rc::as_ptr(&a) as usize;
        std::thread::scope(|s| {
            s.spawn(move || {
                // Only this thread can reach it now.
                let mut b = a;
                Rc::make_mut(&mut b).push(2);
                assert!(Rc::is_local(&b) && Rc::as_ptr(&b) as usize == p);
                let c = b.clone();
                drop((b, c));
            });
        });
    }

    #[test]
    fn a_local_object_can_be_given_to_another_thread() {
        let a = Rc::new(vec![1]);
        assert!(matches!(Rc::send(&a), Sent::Moved));
        std::thread::scope(|s| {
            s.spawn(move || {
                let b = a.clone();
                assert!(Rc::is_local(&b));
                drop((a, b));
            });
        });
        let c = Rc::new(1);
        let d = c.clone();
        assert!(matches!(Rc::send(&c), Sent::Counted));
        drop((c, d));
    }

    #[test]
    #[should_panic(expected = "counted by another")]
    fn an_object_in_transit_is_taken_once() {
        let a = std::mem::ManuallyDrop::new(Rc::new(vec![1]));
        Rc::send(&a);
        std::thread::scope(|s| {
            s.spawn(|| std::mem::forget((*a).clone())).join().unwrap();
        });
        // This thread gave it away.
        std::mem::forget((*a).clone());
    }

    #[test]
    fn a_copy_of_a_shared_object_is_local() {
        let mut a = Rc::new(vec![1]);
        Rc::share(&a);
        let b = a.clone();
        Rc::make_mut(&mut a).push(2);
        assert!(Rc::is_local(&a) && !Rc::is_local(&b));
    }

    #[test]
    fn a_local_object_cannot_be_counted_by_another_thread() {
        let a = Rc::new(1);
        let failed = std::thread::scope(|s| s.spawn(|| a.clone()).join().is_err());
        assert!(failed);
        let b = a.clone();
        let failed = std::thread::scope(|s| s.spawn(move || drop(b)).join().is_err());
        assert!(failed);
        assert!(Rc::is_local(&a));
    }
}
