//! What programs compiled to Rust need while they run. `LeanMachine/ToRust.lean` writes them.
//!
//! A compiled program has the same values, operations and allocation numbers as an interpreted
//! one. It doesn't count steps, and it has no threads yet. A trap ends the process.

pub use crate::image::Sys;
pub use crate::prim::{consume, look, look1, look2, look3, Bin, Cmp, IntOp, Prim};
pub use crate::val::*;
use std::io::Write;
use std::mem::take;
use std::rc::Rc;

/// A function as closures call it: takes its arguments out of a list of the right length.
pub type Entry = fn(&mut Rt, &mut [Val]) -> Val;

enum Thunk {
    Done(Val),
    Suspended(Val),
}

pub struct Rt {
    /// The last allocation number used.
    pub ids: u64,
    /// Literals that need memory.
    pub lits: Vec<Val>,
    fns: &'static [(u32, Entry)],
    consts: Vec<Option<Val>>,
    refs: Vec<Val>,
    thunks: Vec<Thunk>,
    initialized: bool,
    out: std::io::BufWriter<std::io::Stdout>,
}

/// Run function `start` on the contents of the file named on the command line.
pub fn main_(fns: &'static [(u32, Entry)], lits: fn() -> Vec<Val>, start: Entry) -> ! {
    crate::with_stack(move || {
        let input = match std::env::args().nth(1).map(std::fs::read_to_string) {
            Some(Ok(s)) => s,
            Some(Err(e)) => {
                eprintln!("{e}");
                return 2;
            }
            None => String::new(),
        };
        let mut m = Rt {
            ids: 0,
            lits: lits(),
            fns,
            consts: vec![None; fns.len()],
            refs: vec![],
            thunks: vec![],
            initialized: false,
            out: std::io::BufWriter::with_capacity(1 << 16, std::io::stdout()),
        };
        let v = start(&mut m, &mut [Val::str(input)]);
        let _ = m.out.flush();
        eprintln!("finished, {} allocations", m.ids);
        (v.branch() != Ok(0)) as i32
    })
}

/// A number as an operand, which doesn't have to be freed.
#[inline(always)]
pub fn num(ty: Ty, n: u64) -> std::mem::ManuallyDrop<Val> {
    std::mem::ManuallyDrop::new(Val::num(ty, n))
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
    pub fn ctor<const N: usize>(&mut self, tag: u32, scalars: usize, mut fields: [Val; N]) -> Val {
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
        let mut held = Rc::try_unwrap(c);
        let mut held = |i: usize| match &mut held {
            Ok(c) => take(&mut c.args[i]),
            Err(c) => c.args[i].clone(),
        };
        if total < arity {
            let args = (0..total).map(|i| if i < have { held(i) } else { take(&mut args[i - have]) });
            return Val::Clo(Rc::new(Clo { f, args: args.collect() }));
        }
        let (now, later) = args.split_at_mut(arity - have);
        let v = if arity <= 8 {
            let mut all: [Val; 8] = Default::default();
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

    /// An operation on the state of the machine.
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
            (Sys::GetRef, 1) => self.slot(&x)?.clone(),
            (Sys::TakeRef, 1) => take(self.slot(&x)?),
            (Sys::SetRef, 2) => {
                *self.slot(&x)? = y;
                Val::UNIT
            }
            (Sys::SwapRef, 2) => std::mem::replace(self.slot(&x)?, y),
            (Sys::MkThunk, 1) => self.thunk(Thunk::Suspended(x)),
            (Sys::ThunkPure, 1) => self.thunk(Thunk::Done(x)),
            (Sys::Addr, 1) => Val::num(Ty::Usize, x.addr(&mut self.ids)),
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
            _ => return Err(Trap::missing(Rc::from(format!("{op:?} in compiled code")))),
        })
    }
}
