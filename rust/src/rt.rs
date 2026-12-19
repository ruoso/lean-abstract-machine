//! What programs compiled to Rust need while they run. `LeanMachine/ToRust.lean` writes them.
//!
//! A compiled program has the same values, operations and allocation numbers as an interpreted
//! one, if it runs one thread at a time. It doesn't count steps. `threads.rs` has Lean's tasks. A
//! trap ends the process.

pub use crate::image::Sys;
pub use crate::prim::{look, look1, look2, look3, Bin, Cmp, IntOp, Prim};
pub use crate::val::*;
use crate::threads::{lock, Lazy, Shared, Slot};
use std::io::Write;
pub use std::mem::ManuallyDrop;
use std::mem::take;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Mutex, OnceLock};

/// A function as closures call it. Takes its arguments out of a list of the right length, and
/// leaves nothing there that has to be freed.
pub type Entry = fn(&mut Rt, &mut [Val]) -> Val;

/// A literal that needs memory.
pub enum Lit {
    Str(&'static str),
    /// A number of at least 2^64.
    Nat(&'static [u64]),
}

/// What one crate of a compiled program has.
pub struct Part {
    /// The functions that closures can refer to: number, arity and code.
    pub fns: &'static [(u32, u32, Entry)],
    pub lits: &'static [Lit],
}

fn no_entry(m: &mut Rt, _: &mut [Val]) -> Val {
    m.stop(Trap::unknownFn)
}

/// What one system thread has for itself, and where to find the rest.
pub struct Rt {
    /// The last allocation number used.
    pub ids: u64,
    /// The last one that this thread may use.
    pub(crate) last: u64,
    /// Up to which one they are counted.
    pub(crate) counted: u64,
    /// Literals that need memory.
    pub lits: &'static [Val],
    pub(crate) shared: &'static Shared,
    /// Which of Lean's threads is running: 0 for the main one.
    pub(crate) current: u64,
}

const USAGE: &str = "usage: PROGRAM [--threads=N] [--args=IMAGE] [FILE [MODULE]]";

/// Run a program of `n` functions, starting with `start`. The literals of all parts are numbered in
/// order. The image on the command line has no code, only arguments.
pub fn main_(n: usize, parts: &'static [&'static Part], start: Entry) -> ! {
    let (args, image, threads) = match options() {
        Ok(x) => x,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2)
        }
    };
    crate::with_stack(Some(threads), move || {
        let (mut args, ids) = match arguments(&args, image) {
            Ok(x) => x,
            Err(e) => {
                eprintln!("{e}");
                return 2;
            }
        };
        let (mut fns, mut lits): (Vec<(u32, Entry)>, _) = (vec![(0, no_entry); n], vec![]);
        for p in parts {
            for &(i, arity, f) in p.fns {
                fns[i as usize] = (arity, f);
            }
            lits.extend(p.lits.iter().map(|l| match l {
                Lit::Str(s) => Val::str(s.to_string()),
                Lit::Nat(n) => Val::big_nat(n.to_vec()),
            }));
        }
        // It is there until the program ends.
        let mut m = Rt::new(Box::leak(Box::new(Shared::new(threads, ids, fns, lits))));
        m.enter();
        let v = start(&mut m, &mut args);
        m.finished(v)
    })
}

/// The names on the command line, the path of the image, and how many threads may run at the same
/// time: without the option, as many as there are processors.
fn options() -> Result<(Vec<String>, Option<String>, usize), String> {
    let (mut names, mut image, mut threads) = (vec![], None, None);
    for a in std::env::args().skip(1) {
        if let Some(path) = a.strip_prefix("--args=") {
            image = Some(path.to_string());
        } else if let Some(n) = a.strip_prefix("--threads=") {
            threads = Some(n.parse().ok().filter(|n| *n > 0).ok_or(USAGE)?);
        } else if a.starts_with("--") {
            return Err(USAGE.into());
        } else {
            names.push(a);
        }
    }
    let threads = threads.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()));
    Ok((names, image, threads))
}

fn arguments(names: &[String], image: Option<String>) -> Result<(Vec<Val>, u64), String> {
    let input = crate::input(&names.iter().collect::<Vec<_>>())?.ok_or(USAGE)?;
    match image {
        None => Ok((vec![Val::str(input)], 0)),
        Some(path) => {
            let bytes = std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
            crate::arguments(&crate::image::Reader::new(&bytes).image()?, input)
        }
    }
}

/// A number as an operand, which doesn't have to be freed.
#[inline(always)]
pub fn num(ty: Ty, n: u64) -> ManuallyDrop<Val> {
    ManuallyDrop::new(Val::num(ty, n))
}

/// `consume`, where what it leaves of its arguments is freed.
#[inline(always)]
pub fn consume<const N: usize>(p: Prim, args: [Val; N]) -> Res<Val> {
    let mut args = ManuallyDrop::new(args);
    let r = crate::prim::consume(p, &mut args[..]);
    for x in args.iter_mut() {
        take(x).done();
    }
    r
}

/// A result of type `ty`.
#[inline(always)]
pub fn uint(ty: Ty, r: Res<Val>) -> Res<u64> {
    let v = r?;
    let n = v.uint(ty);
    v.done();
    n
}

impl Rt {
    pub(crate) fn new(shared: &'static Shared) -> Rt {
        Rt { ids: 0, last: 0, counted: 0, lits: &shared.lits, shared, current: 0 }
    }
    #[cold]
    #[inline(never)]
    pub fn stop(&mut self, t: Trap) -> ! {
        self.shared.stop(t)
    }
    #[cold]
    #[inline(never)]
    pub fn missing(&mut self, what: &str) -> ! {
        self.stop(Trap::missing(Rc::from(what)))
    }
    #[inline(always)]
    pub fn ok<T>(&mut self, r: Res<T>) -> T {
        match r {
            Ok(v) => v,
            Err(t) => self.stop(t),
        }
    }

    /// Where to take the next allocation number from.
    #[inline(always)]
    fn ids(&mut self) -> &mut u64 {
        if self.ids == self.last {
            self.more_ids()
        }
        &mut self.ids
    }

    #[inline(always)]
    pub fn ctor<const N: usize>(&mut self, tag: u32, scalars: usize, fields: [Val; N]) -> Val {
        // All fields are taken, so there is nothing to free.
        let mut fields = ManuallyDrop::new(fields);
        let id = self.ids();
        *id += 1;
        Val::ctor(Head::new(tag, *id, Scalars::zeros(scalars)), N, |i| take(&mut fields[i]))
    }

    /// The value of a function without parameters, computed when it is first needed.
    #[inline]
    pub fn constant(&mut self, i: usize, f: fn(&mut Rt) -> Val) -> Val {
        match self.shared.consts[i].get() {
            Some(v) => v.clone(),
            None => self.compute(i, f),
        }
    }
    /// If another thread does the same and is finished first, its value counts.
    #[inline(never)]
    fn compute(&mut self, i: usize, f: fn(&mut Rt) -> Val) -> Val {
        let v = f(self);
        let place = &self.shared.consts[i];
        match place.set(v.clone()) {
            Ok(()) => v,
            Err(_) => place.get().cloned().unwrap_or(v),
        }
    }
    pub fn set_constant(&mut self, i: usize, v: Val) -> Val {
        if self.shared.consts[i].set(v).is_err() {
            self.missing("a second value for a constant")
        }
        Val::UNIT
    }

    /// Apply a closure. Like `Entry`, this leaves nothing in `args` that has to be freed.
    pub fn apply(&mut self, f: Val, args: &mut [Val]) -> Val {
        let Val::Clo(c) = f else { self.stop(Trap::notClosure) };
        let Some(&(arity, entry)) = self.shared.fns.get(c.f as usize) else { self.stop(Trap::unknownFn) };
        let (arity, have) = (arity as usize, c.args.len());
        if have == 0 && args.len() == arity {
            return entry(self, args);
        }
        if have > arity {
            self.stop(Trap::arityMismatch)
        }
        let total = have + args.len();
        let f = c.f;
        // If this was the only use of the closure, what it holds is not shared any more.
        let mut held = Rc::try_unwrap(c).map(|c| c.args.into_iter());
        // This is called once for each, in order.
        let mut held = |i: usize| match &mut held {
            Ok(args) => args.next().unwrap_or_default(),
            Err(c) => c.args[i].clone(),
        };
        if total < arity {
            let args = (0..total).map(|i| if i < have { held(i) } else { take(&mut args[i - have]) });
            return Val::Clo(Rc::new(Clo { f, args: args.collect() }));
        }
        let (now, later) = args.split_at_mut(arity - have);
        let v = if arity <= 8 {
            let mut all: ManuallyDrop<[Val; 8]> = Default::default();
            for (i, x) in all[..arity].iter_mut().enumerate() {
                *x = if i < have { held(i) } else { take(&mut now[i - have]) };
            }
            entry(self, &mut all[..arity])
        } else {
            let mut all: Vec<Val> = (0..have).map(held).chain(now.iter_mut().map(take)).collect();
            entry(self, &mut all)
        };
        if later.is_empty() {
            v
        } else {
            self.apply(v, later)
        }
    }

    pub fn force(&mut self, x: Val) -> Val {
        let Val::Thunk(t) = x else { self.stop(Trap::notThunk) };
        if let Some(v) = t.value.get() {
            return v.clone();
        }
        let f = lock(&t.f).clone();
        // The function is only removed after there is a value.
        if let Some(v) = t.value.get() {
            return v.clone();
        }
        let v = self.apply(f, &mut [Val::UNIT]);
        match t.value.set(v.clone()) {
            Ok(()) => {
                let f = take(&mut *lock(&t.f));
                f.done();
                v
            }
            Err(_) => t.value.get().cloned().unwrap_or(v),
        }
    }

    #[inline(always)]
    fn slot<'a>(&mut self, x: &'a Val) -> &'a Mutex<Option<Val>> {
        match x {
            Val::Ref(r) => &r.0,
            _ => self.stop(Trap::notRef),
        }
    }

    #[inline(always)]
    pub fn addr(&mut self, x: &Val) -> u64 {
        x.addr(self.ids())
    }
    #[inline]
    pub fn get_ref(&mut self, x: &Val) -> Val {
        let (slot, mut tries) = (self.slot(x), 0);
        loop {
            let v = lock(slot).clone();
            match v {
                Some(v) => return v,
                None => self.taken(&mut tries),
            }
        }
    }
    #[inline]
    pub fn take_ref(&mut self, x: &Val) -> Val {
        let (slot, mut tries) = (self.slot(x), 0);
        loop {
            let v = lock(slot).take();
            match v {
                Some(v) => return v,
                None => self.taken(&mut tries),
            }
        }
    }
    #[inline]
    pub fn swap_ref(&mut self, x: &Val, y: Val) -> Val {
        let (slot, mut tries) = (self.slot(x), 0);
        loop {
            if let Some(v) = lock(slot).as_mut() {
                return std::mem::replace(v, y);
            }
            self.taken(&mut tries)
        }
    }
    #[inline]
    pub fn set_ref(&mut self, x: &Val, y: Val) -> Val {
        // What was there is dropped after the lock.
        let old = lock(self.slot(x)).replace(y);
        if let Some(v) = old {
            v.done()
        }
        Val::UNIT
    }

    /// Any other operation on the state of the machine.
    #[inline]
    pub fn sys<const N: usize>(&mut self, op: Sys, args: [Val; N]) -> Val {
        let mut a: [Val; 3] = Default::default();
        for (x, y) in a.iter_mut().zip(args) {
            *x = y;
        }
        let r = self.sys_(op, N, a);
        self.ok(r)
    }
    fn sys_(&mut self, op: Sys, n: usize, [x, y, z]: [Val; 3]) -> Res<Val> {
        Ok(match (op, n) {
            (Sys::MkRef, 1) => Val::Ref(Rc::new(Slot(Mutex::new(Some(x))))),
            (Sys::MkThunk, 1) => Val::Thunk(Rc::new(Lazy { value: OnceLock::new(), f: Mutex::new(x) })),
            (Sys::ThunkPure, 1) => Val::Thunk(Rc::new(Lazy { value: OnceLock::from(x), f: Mutex::default() })),
            (Sys::Output, 1) => {
                let _ = lock(&self.shared.out).write_all(x.as_str()?.as_bytes());
                Val::UNIT
            }
            (Sys::Panic, 2) => {
                let _ = lock(&self.shared.out).write_all(y.as_str()?.as_bytes());
                x
            }
            (Sys::Initializing, 0) => Val::bool(!self.shared.initialized.load(Relaxed)),
            (Sys::EndInit, 0) => {
                self.shared.initialized.store(true, Relaxed);
                Val::UNIT
            }
            (Sys::MkCtor, 3) => Val::make(&x, &y, &z, self.ids())?,
            _ => return self.thread_op(op, n, [x, y]),
        })
    }
}
