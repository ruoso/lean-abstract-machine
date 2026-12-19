//! What programs compiled to Rust need while they run. `LeanMachine/ToRust.lean` writes them.
//!
//! A compiled program has the same values, operations and allocation numbers as an interpreted
//! one. It doesn't count steps. `threads.rs` has Lean's tasks. A trap ends the process.

pub use crate::image::Sys;
pub use crate::prim::{look, look1, look2, look3, Bin, Cmp, IntOp, Prim};
pub use crate::val::*;
use crate::threads::{Cell, Waiter, Worker};
use std::collections::VecDeque;
use std::io::Write;
pub use std::mem::ManuallyDrop;
use std::mem::take;

/// A function as closures call it. Takes its arguments out of a list of the right length, and
/// leaves nothing there that has to be freed.
pub type Entry = fn(&mut Rt, &mut [Val]) -> Val;

enum Thunk {
    Done(Val),
    Suspended(Val),
}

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

pub struct Rt {
    /// The last allocation number used.
    pub ids: u64,
    /// Literals that need memory.
    pub lits: Vec<Val>,
    fns: Vec<(u32, Entry)>,
    consts: Vec<Option<Val>>,
    refs: Vec<Val>,
    thunks: Vec<Thunk>,
    /// The results of tasks and promises.
    pub(crate) cells: Vec<Cell>,
    /// What can go on, with the value that it gets, in this order.
    pub(crate) ready: VecDeque<(Val, Waiter)>,
    /// System threads that have nothing to do.
    pub(crate) idle: Vec<Worker>,
    /// Which of Lean's threads is running: 0 for the main one.
    pub(crate) current: u64,
    /// The result of the program, kept while other threads finish.
    pub(crate) result: Option<Val>,
    initialized: bool,
    out: std::io::BufWriter<std::io::Stdout>,
}

const USAGE: &str = "usage: PROGRAM [--args=IMAGE] [FILE [MODULE]]";

/// Run a program of `n` functions, starting with `start`. The literals of all parts are numbered in
/// order. The image on the command line has no code, only arguments.
pub fn main_(n: usize, parts: &'static [&'static Part], start: Entry) -> ! {
    crate::with_stack(true, move || {
        let (mut args, ids) = match arguments() {
            Ok(x) => x,
            Err(e) => {
                eprintln!("{e}");
                return 2;
            }
        };
        let mut m = Rt::empty();
        m.ids = ids;
        m.consts = vec![None; n];
        m.fns = vec![(0, no_entry); n];
        m.out = std::io::BufWriter::with_capacity(1 << 16, std::io::stdout());
        for p in parts {
            for &(i, arity, f) in p.fns {
                m.fns[i as usize] = (arity, f);
            }
            m.lits.extend(p.lits.iter().map(|l| match l {
                Lit::Str(s) => Val::str(s.to_string()),
                Lit::Nat(n) => Val::big_nat(n.to_vec()),
            }));
        }
        let v = start(&mut m, &mut args);
        m.result = Some(v);
        m.go_on()
    })
}

fn arguments() -> Result<(Vec<Val>, u64), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (options, names): (Vec<&String>, Vec<&String>) = args.iter().partition(|a| a.starts_with("--"));
    let input = crate::input(&names)?.ok_or(USAGE)?;
    match options[..] {
        [] => Ok((vec![Val::str(input)], 0)),
        [a] => {
            let path = a.strip_prefix("--args=").ok_or(USAGE)?;
            let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            crate::arguments(&crate::image::Reader::new(&bytes).image()?, input)
        }
        _ => Err(USAGE.into()),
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
    /// Without a program. This takes the place of the real one while another thread has that.
    pub(crate) fn empty() -> Rt {
        Rt {
            ids: 0,
            lits: vec![],
            fns: vec![],
            consts: vec![],
            refs: vec![],
            thunks: vec![],
            cells: vec![],
            ready: VecDeque::new(),
            idle: vec![],
            current: 0,
            result: None,
            initialized: false,
            out: std::io::BufWriter::with_capacity(0, std::io::stdout()),
        }
    }
    /// The end of the program, with its result.
    pub(crate) fn exit(&mut self, v: Val) -> ! {
        let _ = self.out.flush();
        eprintln!("finished, {} allocations", self.ids);
        std::process::exit((v.branch() != Ok(0)) as i32)
    }
    #[cold]
    #[inline(never)]
    pub fn stop(&mut self, t: Trap) -> ! {
        let _ = self.out.flush();
        eprintln!("trap: {t:?}");
        std::process::exit(1)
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

    #[inline(always)]
    pub fn ctor<const N: usize>(&mut self, tag: u32, scalars: usize, fields: [Val; N]) -> Val {
        // All fields are taken, so there is nothing to free.
        let mut fields = ManuallyDrop::new(fields);
        self.ids += 1;
        Val::ctor(Head::new(tag, self.ids, Scalars::zeros(scalars)), N, |i| take(&mut fields[i]))
    }

    /// The value of a function without parameters, computed when it is first needed.
    #[inline]
    pub fn constant(&mut self, i: usize, f: fn(&mut Rt) -> Val) -> Val {
        match &self.consts[i] {
            Some(v) => v.clone(),
            None => {
                let v = f(self);
                self.consts[i] = Some(v.clone());
                v
            }
        }
    }
    pub fn set_constant(&mut self, i: usize, v: Val) -> Val {
        self.consts[i] = Some(v);
        Val::UNIT
    }

    /// Apply a closure. Like `Entry`, this leaves nothing in `args` that has to be freed.
    pub fn apply(&mut self, f: Val, args: &mut [Val]) -> Val {
        let Val::Clo(c) = f else { self.stop(Trap::notClosure) };
        let Some(&(arity, entry)) = self.fns.get(c.f as usize) else { self.stop(Trap::unknownFn) };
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
        let Val::Thunk(i) = x else { self.stop(Trap::notThunk) };
        let f = match self.thunks.get(i as usize) {
            Some(Thunk::Done(v)) => return v.clone(),
            Some(Thunk::Suspended(f)) => f.clone(),
            None => self.stop(Trap::danglingRef),
        };
        let v = self.apply(f, &mut [Val::UNIT]);
        self.thunks[i as usize] = Thunk::Done(v.clone());
        v
    }

    #[inline(always)]
    fn slot(&mut self, x: &Val) -> Res<&mut Val> {
        match x {
            Val::Ref(i) => self.refs.get_mut(*i as usize).ok_or(Trap::danglingRef),
            _ => Err(Trap::notRef),
        }
    }
    fn thunk(&mut self, t: Thunk) -> Val {
        self.thunks.push(t);
        Val::Thunk(self.thunks.len() as u64 - 1)
    }

    #[inline(always)]
    pub fn addr(&mut self, x: &Val) -> u64 {
        x.addr(&mut self.ids)
    }
    #[inline]
    pub fn get_ref(&mut self, x: &Val) -> Val {
        let r = self.slot(x).map(|v| v.clone());
        self.ok(r)
    }
    #[inline]
    pub fn take_ref(&mut self, x: &Val) -> Val {
        let r = self.slot(x).map(take);
        self.ok(r)
    }
    #[inline]
    pub fn swap_ref(&mut self, x: &Val, y: Val) -> Val {
        match self.slot(x) {
            Ok(v) => std::mem::replace(v, y),
            Err(t) => self.stop(t),
        }
    }
    #[inline]
    pub fn set_ref(&mut self, x: &Val, y: Val) -> Val {
        self.swap_ref(x, y).done();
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
            (Sys::MkRef, 1) => {
                self.refs.push(x);
                Val::Ref(self.refs.len() as u64 - 1)
            }
            (Sys::MkThunk, 1) => self.thunk(Thunk::Suspended(x)),
            (Sys::ThunkPure, 1) => self.thunk(Thunk::Done(x)),
            (Sys::Output, 1) => {
                let _ = self.out.write_all(x.as_str()?.as_bytes());
                Val::UNIT
            }
            (Sys::Panic, 2) => {
                let _ = self.out.write_all(y.as_str()?.as_bytes());
                x
            }
            (Sys::Initializing, 0) => Val::bool(!self.initialized),
            (Sys::EndInit, 0) => {
                self.initialized = true;
                Val::UNIT
            }
            (Sys::MkCtor, 3) => Val::make(&x, &y, &z, &mut self.ids)?,
            _ => return self.thread_op(op, n, [x, y]),
        })
    }
}
