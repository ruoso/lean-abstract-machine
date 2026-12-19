//! Runs a program: the steps of `LeanMachine/Core.lean`.
//!
//! The bindings of all functions that have not returned are on one stack, and `base` is where
//! those of the running function start. Each thread has its own stack. A step that Lean's
//! version takes to return a value, or to apply a closure, is counted where that happens here.

use crate::image::{Instr, Program, Sys, Use, NOWHERE};
use crate::object;
use crate::prim;
use crate::val::*;
use std::collections::{HashSet, VecDeque};
use std::io::Write;
use std::mem::take;
use std::rc::Rc;

pub enum Frame {
    /// Bind the returned value and continue.
    Bind { base: u32, pc: u32 },
    /// Apply the returned closure to these arguments.
    App(Box<[Val]>),
    /// Apply this closure to the returned value.
    ApplyTo(Val),
    /// Keep the returned value as that of a constant, or of a thunk.
    Const(u32),
    Thunk(u32),
    /// Wait for the returned Lean task.
    Wait,
    /// The end of a thread: the result of a cell.
    Finish(u32),
}

#[derive(Default)]
pub struct Thread {
    pub stack: Vec<Val>,
    pub frames: Vec<Frame>,
}

pub enum Cell {
    Done(Val),
    /// The threads that wait for it, in the order in which they continue.
    Pending(Vec<Thread>),
}

enum Thunk {
    Done(Val),
    Suspended(Val),
}

pub enum Stop {
    Finish(Val),
    Trap(Trap),
    /// Reached the number of steps asked for.
    Limit,
}

impl From<Trap> for Stop {
    fn from(t: Trap) -> Stop {
        Stop::Trap(t)
    }
}

pub struct Machine<'p> {
    prog: &'p Program,
    pub thread: Thread,
    base: usize,
    pub pc: usize,
    pub steps: u64,
    /// The last allocation number used.
    pub ids: u64,
    /// The last one in the input, which is plain data.
    input_ids: u64,
    refs: Vec<Val>,
    thunks: Vec<Thunk>,
    pub cells: Vec<Cell>,
    consts: Vec<Option<Val>>,
    ready: VecDeque<(Val, Thread)>,
    result: Option<Val>,
    initialized: bool,
    out: std::io::BufWriter<std::io::Stdout>,
}

/// Read a binding, and take its value if this is the last use.
#[inline(always)]
fn get(stack: &mut [Val], base: usize, x: Use) -> Val {
    let slot = &mut stack[base + (x >> 1) as usize];
    if x & 1 == 1 {
        take(slot)
    } else {
        slot.clone()
    }
}

#[inline(always)]
fn forget(stack: &mut [Val], base: usize, x: Use) {
    if x & 1 == 1 {
        stack[base + (x >> 1) as usize] = Val::Erased;
    }
}

/// Keep the `n` values at the top, and remove what is between them and `to`.
#[inline(always)]
fn slide(stack: &mut Vec<Val>, to: usize, n: usize) {
    let from = stack.len() - n;
    if from - to >= n {
        for i in 0..n {
            stack.swap(to + i, from + i);
        }
        stack.truncate(to + n);
    } else {
        stack.drain(to..from);
    }
}

impl<'p> Machine<'p> {
    pub fn new(prog: &'p Program, ids: u64) -> Machine<'p> {
        Machine {
            prog,
            thread: Thread::default(),
            base: 0,
            pc: 0,
            steps: 0,
            ids,
            input_ids: ids,
            refs: vec![],
            thunks: vec![],
            cells: vec![],
            consts: vec![None; prog.fns.len()],
            ready: VecDeque::new(),
            result: None,
            initialized: false,
            out: std::io::BufWriter::with_capacity(1 << 16, std::io::stdout()),
        }
    }

    /// Call a function. Continue with `run`.
    pub fn start(&mut self, f: u32, args: Vec<Val>) -> Result<(), Stop> {
        self.steps += 1;
        let clo = Val::Clo(Rc::new(Clo { f, args: vec![] }));
        self.after(Some(clo), args)
    }

    pub fn flush(&mut self) {
        // Nobody may be reading the output any more. That is no reason to fail.
        let _ = self.out.flush();
    }

    fn after(&mut self, f: Option<Val>, args: Vec<Val>) -> Result<(), Stop> {
        match f {
            Some(f) => match self.apply(f, args)? {
                Some(v) => self.ret(v),
                None => Ok(()),
            },
            None => Ok(()),
        }
    }

    /// Enter a function whose arguments are at the top of the stack.
    #[inline(always)]
    fn enter(&mut self, f: u32, n: usize) {
        self.base = self.thread.stack.len() - n;
        self.pc = self.prog.fns[f as usize].0 as usize;
    }

    /// Apply a closure. Gives the result if there are too few arguments for a call.
    fn apply(&mut self, f: Val, mut args: Vec<Val>) -> Result<Option<Val>, Stop> {
        let Val::Clo(c) = f else { return Err(Trap::notClosure.into()) };
        let arity = self.prog.fns.get(c.f as usize).ok_or(Trap::unknownFn)?.1 as usize;
        let total = c.args.len() + args.len();
        if total < arity {
            let mut all = Vec::with_capacity(total);
            all.extend_from_slice(&c.args);
            all.append(&mut args);
            return Ok(Some(Val::Clo(Rc::new(Clo { f: c.f, args: all }))));
        }
        if total > arity {
            if c.args.len() > arity {
                return Err(Trap::arityMismatch.into());
            }
            let rest = args.split_off(arity - c.args.len());
            self.thread.frames.push(Frame::App(rest.into_boxed_slice()));
        }
        self.thread.stack.extend_from_slice(&c.args);
        self.thread.stack.append(&mut args);
        self.enter(c.f, arity);
        Ok(None)
    }

    /// Return a value, until there is an instruction to run next.
    fn ret(&mut self, mut v: Val) -> Result<(), Stop> {
        loop {
            self.steps += 1;
            match self.thread.frames.pop() {
                Some(Frame::Bind { base, pc }) => {
                    self.base = base as usize;
                    self.pc = pc as usize;
                    self.thread.stack.push(v);
                    return Ok(());
                }
                Some(Frame::App(args)) => match self.apply(v, args.into_vec())? {
                    Some(w) => v = w,
                    None => return Ok(()),
                },
                Some(Frame::ApplyTo(f)) => match self.apply(f, vec![v])? {
                    Some(w) => v = w,
                    None => return Ok(()),
                },
                Some(Frame::Const(f)) => self.consts[f as usize] = Some(v.clone()),
                Some(Frame::Thunk(i)) => self.thunks[i as usize] = Thunk::Done(v.clone()),
                Some(Frame::Wait) => {
                    let Val::Cell(i) = v else { return Err(Trap::notCell.into()) };
                    v = self.wait(i)?;
                }
                Some(Frame::Finish(i)) => {
                    self.finish(i, v)?;
                    v = self.dispatch()?;
                }
                None => {
                    self.result = Some(v);
                    v = self.dispatch()?;
                }
            }
        }
    }

    /// Wait for a cell. Gives the value to return next, maybe in another thread.
    fn wait(&mut self, i: u32) -> Result<Val, Stop> {
        match self.cells.get_mut(i as usize) {
            Some(Cell::Done(v)) => Ok(v.clone()),
            Some(Cell::Pending(ws)) => {
                ws.push(take(&mut self.thread));
                self.dispatch()
            }
            None => Err(Trap::danglingRef.into()),
        }
    }

    fn finish(&mut self, i: u32, v: Val) -> Res<()> {
        let cell = self.cells.get_mut(i as usize).ok_or(Trap::danglingRef)?;
        if let Cell::Pending(ws) = cell {
            let ws = take(ws);
            *cell = Cell::Done(v.clone());
            self.ready.extend(ws.into_iter().map(|w| (v.clone(), w)));
        }
        Ok(())
    }

    /// Continue with the next thread that can run, and give the value that it gets.
    fn dispatch(&mut self) -> Result<Val, Stop> {
        if self.ready.is_empty() {
            if let Some(v) = self.result.take() {
                return Err(Stop::Finish(v));
            }
            self.drop_promises()?;
        }
        let (v, thread) = self.ready.pop_front().ok_or(Trap::deadlock)?;
        self.thread = thread;
        Ok(v)
    }

    fn new_cell(&mut self, c: Cell) -> u32 {
        self.cells.push(c);
        self.cells.len() as u32 - 1
    }

    /// A new thread with these frames, the last first, that gets the value of `cell`.
    fn spawn(&mut self, cell: u32, frames: Vec<Frame>) -> Res<()> {
        let t = Thread { stack: vec![], frames };
        match self.cells.get_mut(cell as usize).ok_or(Trap::danglingRef)? {
            Cell::Done(v) => {
                let v = v.clone();
                self.ready.push_back((v, t));
            }
            Cell::Pending(ws) => ws.push(t),
        }
        Ok(())
    }

    /// Nothing can run. A promise that nothing refers to any more has the result `none`.
    fn drop_promises(&mut self) -> Res<()> {
        let awaited = self.awaited();
        for i in 0..self.cells.len() as u32 {
            if let Cell::Pending(ws) = &self.cells[i as usize] {
                if !ws.is_empty() && !awaited.contains(&i) {
                    self.finish(i, Val::Enum(0))?;
                }
            }
        }
        Ok(())
    }

    /// The cells that a waiting thread, or anything it can reach, could still give a value.
    fn awaited(&self) -> HashSet<u32> {
        let mut found = HashSet::new();
        let mut todo: Vec<&Val> = self.consts.iter().flatten().collect();
        for c in &self.cells {
            let Cell::Pending(ws) = c else { continue };
            for t in ws {
                todo.extend(&t.stack);
                for f in &t.frames {
                    match f {
                        Frame::App(args) => todo.extend(args.iter()),
                        Frame::ApplyTo(f) => todo.push(f),
                        Frame::Finish(i) => {
                            found.insert(*i);
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut seen: HashSet<usize> = HashSet::new();
        let mut refs = vec![false; self.refs.len()];
        let mut thunks = vec![false; self.thunks.len()];
        let mut cells = vec![false; self.cells.len()];
        let first = |seen: &mut Vec<bool>, i: u32| !std::mem::replace(&mut seen[i as usize], true);
        while let Some(v) = todo.pop() {
            match v {
                Val::Ref(i) if first(&mut refs, *i) => todo.push(&self.refs[*i as usize]),
                Val::Thunk(i) if first(&mut thunks, *i) => match &self.thunks[*i as usize] {
                    Thunk::Done(v) | Thunk::Suspended(v) => todo.push(v),
                },
                Val::Cell(i) if first(&mut cells, *i) => {
                    if let Cell::Done(v) = &self.cells[*i as usize] {
                        todo.push(v)
                    }
                }
                Val::Clo(c) if !c.args.is_empty() && seen.insert(Rc::as_ptr(c) as usize) => todo.extend(&c.args),
                Val::Array(xs) if !xs.is_empty() && seen.insert(Rc::as_ptr(xs) as usize) => todo.extend(xs.iter()),
                _ => object!(v, o => {
                    let id = o.head.id();
                    let input = id != 0 && id <= self.input_ids;
                    if !input && !o.fields.is_empty() && seen.insert(Rc::as_ptr(o) as usize) {
                        match &o.fields[..] {
                            [Val::Cell(i)] if o.head.tag() == PROMISE => { found.insert(*i); }
                            _ if o.head.tag() == PROMISE => {}
                            fs => todo.extend(fs),
                        }
                    }
                }, {}),
            }
        }
        found
    }

    /// An object's address is eight times its allocation number, and that of a tagged word is
    /// odd. Anything else gets a new number each time, so it is never equal to anything.
    fn addr(&mut self, v: &Val) -> Val {
        let a = match v {
            Val::Enum(t) => 2 * *t as u64 + 1,
            Val::Nat(n) | Val::UInt(_, n) if *n < 1 << 63 => 2 * n + 1,
            Val::Erased => 1,
            _ => match v.parts() {
                Some((h, _)) if h.id() != 0 => 8 * h.id(),
                // Without an allocation number, but with scalars and no fields.
                Some((h, [])) => 2 * h.tag() as u64 + 1,
                _ => {
                    self.ids += 1;
                    8 * self.ids
                }
            },
        };
        Val::UInt(Ty::Usize, a)
    }

    fn sys(&mut self, op: Sys, n: usize, args: usize) -> Result<Val, Stop> {
        let mut a: [Val; 3] = Default::default();
        for i in 0..n {
            a[i] = get(&mut self.thread.stack, self.base, self.prog.uses[args + i]);
        }
        let refs = |v: &Val| if let Val::Ref(i) = v { Ok(*i as usize) } else { Err(Trap::notRef) };
        let cell = |v: &Val| if let Val::Cell(i) = v { Ok(*i) } else { Err(Trap::notRef) };
        let [x, y, z] = a;
        Ok(match (op, n) {
            (Sys::MkRef, 1) => {
                self.refs.push(x);
                Val::Ref(self.refs.len() as u32 - 1)
            }
            (Sys::GetRef, 1) => self.refs.get(refs(&x)?).cloned().ok_or(Trap::danglingRef)?,
            (Sys::TakeRef, 1) => take(self.refs.get_mut(refs(&x)?).ok_or(Trap::danglingRef)?),
            (Sys::SetRef, 2) => {
                *self.refs.get_mut(refs(&x)?).ok_or(Trap::danglingRef)? = y;
                Val::UNIT
            }
            (Sys::SwapRef, 2) => {
                std::mem::replace(self.refs.get_mut(refs(&x)?).ok_or(Trap::danglingRef)?, y)
            }
            (Sys::MkThunk, 1) => {
                self.thunks.push(Thunk::Suspended(x));
                Val::Thunk(self.thunks.len() as u32 - 1)
            }
            (Sys::ThunkPure, 1) => {
                self.thunks.push(Thunk::Done(x));
                Val::Thunk(self.thunks.len() as u32 - 1)
            }
            (Sys::Addr, 1) => self.addr(&x),
            (Sys::ThreadPure, 1) => Val::Cell(self.new_cell(Cell::Done(x))),
            (Sys::ThreadSpawn, 1) => {
                let i = self.new_cell(Cell::Pending(vec![]));
                let t = Thread { stack: vec![], frames: vec![Frame::Finish(i), Frame::ApplyTo(x)] };
                self.ready.push_back((Val::UNIT, t));
                Val::Cell(i)
            }
            (Sys::ThreadMap | Sys::ThreadBind | Sys::ThreadMapIO | Sys::ThreadBindIO, 2) => {
                let j = cell(&y)?;
                let i = self.new_cell(Cell::Pending(vec![]));
                let mut frames = vec![Frame::Finish(i)];
                if matches!(op, Sys::ThreadBind | Sys::ThreadBindIO) {
                    frames.push(Frame::Wait);
                }
                if matches!(op, Sys::ThreadMapIO | Sys::ThreadBindIO) {
                    frames.push(Frame::App(Box::new([Val::UNIT])));
                }
                frames.push(Frame::ApplyTo(x));
                self.spawn(j, frames)?;
                Val::Cell(i)
            }
            (Sys::ThreadState, 1) => match self.cells.get(cell(&x)? as usize) {
                Some(Cell::Done(_)) => Val::UInt(Ty::U8, 2),
                Some(Cell::Pending(_)) => Val::UInt(Ty::U8, 0),
                None => return Err(Trap::danglingRef.into()),
            },
            (Sys::NewCell, 0) => {
                let i = self.new_cell(Cell::Pending(vec![]));
                self.ids += 1;
                Val::ctor(Head::new(PROMISE, self.ids, Scalars::NONE), 1, |_| Val::Cell(i))
            }
            (Sys::ResolveCell, 2) => {
                let i = match &y {
                    Val::C1(o) if o.head.tag() == PROMISE => cell(&o.fields[0])?,
                    _ => return Err(Trap::notPromise.into()),
                };
                self.ids += 1;
                let mut x = x;
                self.finish(i, Val::ctor(Head::new(1, self.ids, Scalars::NONE), 1, |_| take(&mut x)))?;
                Val::UNIT
            }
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
            (Sys::MkCtor, 3) => {
                let fs = y.as_array()?;
                let n = z.small_nat()?.filter(|n| *n < 1 << 16).ok_or(Trap::tooLarge)?;
                let tag = x.small_nat()?.filter(|t| *t < 1 << 16).ok_or(Trap::tooLarge)?;
                self.ids += 1;
                Val::ctor(Head::new(tag as u32, self.ids, Scalars::zeros(n as usize)), fs.len(), |i| fs[i].clone())
            }
            _ => return Err(Trap::primArity.into()),
        })
    }

    /// Leave the running function for a call, after which it continues at `pc`.
    #[inline(always)]
    fn suspend(&mut self, tail: bool, pc: usize) {
        if tail {
            self.thread.stack.truncate(self.base);
        } else {
            self.thread.frames.push(Frame::Bind { base: self.base as u32, pc: pc as u32 });
        }
    }

    /// Run until the end, a trap, or `limit` steps. A run of several steps counted as one
    /// instruction is not interrupted, so it may go a little beyond the limit.
    pub fn run(&mut self, limit: u64) -> Stop {
        match self.run_(limit) {
            Err(s) => s,
            Ok(()) => Stop::Limit,
        }
    }

    fn run_(&mut self, limit: u64) -> Result<(), Stop> {
        let prog = self.prog;
        macro_rules! at {
            ($x:expr) => {
                &self.thread.stack[self.base + ($x >> 1) as usize]
            };
        }
        macro_rules! get {
            ($x:expr) => {
                get(&mut self.thread.stack, self.base, $x)
            };
        }
        macro_rules! forget {
            ($($x:expr),*) => { $(forget(&mut self.thread.stack, self.base, $x);)* };
        }
        macro_rules! push {
            ($v:expr) => {{
                let v = $v;
                self.thread.stack.push(v)
            }};
        }
        while self.steps < limit {
            let instr = prog.code[self.pc];
            self.pc += 1;
            self.steps += 1;
            match instr {
                Instr::Lit(i) => push!(prog.lits[i as usize].clone()),
                Instr::Nat(n) => push!(Val::Nat(n)),
                Instr::UInt(ty, n) => push!(Val::UInt(ty, n)),
                Instr::Enum(tag) => push!(Val::Enum(tag)),
                Instr::Erased => push!(Val::Erased),
                Instr::Ctor { tag, n, scalars, args } => {
                    self.ids += 1;
                    let uses = &prog.uses[args as usize..args as usize + n as usize];
                    let head = Head::new(tag as u32, self.ids, Scalars::zeros(scalars as usize));
                    let v = Val::ctor(head, n as usize, |i| get!(uses[i]));
                    push!(v)
                }
                Instr::Proj { i, x } => {
                    let v = match at!(x) {
                        Val::Enum(_) => return Err(Trap::fieldOutOfRange.into()),
                        v => {
                            let fs = v.parts().ok_or(Trap::notCtor)?.1;
                            fs.get(i as usize).ok_or(Trap::fieldOutOfRange)?.clone()
                        }
                    };
                    forget!(x);
                    push!(v)
                }
                Instr::GetScalar { ty, word, offset, x } => {
                    let (h, fs) = at!(x).parts().ok_or(Trap::notCtor)?;
                    let at = scalar_at(fs.len(), word as usize, offset as usize)?;
                    let n = read_bytes(h.scalars.bytes(), at, ty.bytes())?;
                    forget!(x);
                    push!(Val::UInt(ty, n))
                }
                Instr::GetFloat { word, offset, x } => {
                    let (h, fs) = at!(x).parts().ok_or(Trap::notCtor)?;
                    let at = scalar_at(fs.len(), word as usize, offset as usize)?;
                    let n = read_bytes(h.scalars.bytes(), at, 8)?;
                    forget!(x);
                    push!(Val::Float(n))
                }
                Instr::Prim1(p, x) => {
                    let v = prim::look1(p, at!(x))?;
                    forget!(x);
                    push!(v)
                }
                Instr::Prim2(p, x, y) => {
                    let v = prim::look2(p, at!(x), at!(y))?;
                    forget!(x, y);
                    push!(v)
                }
                Instr::Prim3(p, x, y, z) => {
                    let v = prim::look3(p, at!(x), at!(y), at!(z))?;
                    forget!(x, y, z);
                    push!(v)
                }
                Instr::PrimN { p, n, args } => {
                    let uses = &prog.uses[args as usize..args as usize + n as usize];
                    let vs: Vec<&Val> = uses.iter().map(|x| at!(x)).collect();
                    let v = prim::look(p, &vs)?;
                    for x in uses {
                        forget!(*x);
                    }
                    push!(v)
                }
                Instr::Consume { p, n, args } => {
                    let uses = &prog.uses[args as usize..args as usize + n as usize];
                    let v = match *uses {
                        [x] => prim::consume(p, &mut [get!(x)])?,
                        [x, y] => prim::consume(p, &mut [get!(x), get!(y)])?,
                        [x, y, z] => prim::consume(p, &mut [get!(x), get!(y), get!(z)])?,
                        _ => {
                            let mut vs: Vec<Val> = uses.iter().map(|x| get!(*x)).collect();
                            prim::consume(p, &mut vs)?
                        }
                    };
                    push!(v)
                }
                Instr::ArrGetD(d, xs, i) => {
                    let a = at!(xs).as_array()?;
                    let v = a.get(at!(i).pos()?).unwrap_or(at!(d)).clone();
                    forget!(d, xs, i);
                    push!(v)
                }
                Instr::Unbox(ty, x) => {
                    let n = at!(x).uint(ty)?;
                    forget!(x);
                    push!(Val::UInt(ty, n))
                }
                Instr::Call { tail, n, f, args } => {
                    let n = n as usize;
                    for x in &prog.uses[args as usize..args as usize + n] {
                        push!(get!(*x));
                    }
                    if tail {
                        slide(&mut self.thread.stack, self.base, n);
                    } else {
                        self.thread.frames.push(Frame::Bind { base: self.base as u32, pc: self.pc as u32 });
                    }
                    self.enter(f, n);
                }
                Instr::Pap { n, f, args } => {
                    let uses = &prog.uses[args as usize..args as usize + n as usize];
                    let args = uses.iter().map(|x| get!(*x)).collect();
                    push!(Val::Clo(Rc::new(Clo { f, args })))
                }
                Instr::Apply { tail, n, x, args } => {
                    let n = n as usize;
                    let Val::Clo(c) = get!(x) else { return Err(Trap::notClosure.into()) };
                    let uses = &prog.uses[args as usize..args as usize + n];
                    let arity = prog.fns.get(c.f as usize).ok_or(Trap::unknownFn)?.1 as usize;
                    let total = c.args.len() + n;
                    if total == arity {
                        // The same as `apply`, without a list of the arguments.
                        self.thread.stack.extend_from_slice(&c.args);
                        for x in uses {
                            push!(get!(*x));
                        }
                        if tail {
                            slide(&mut self.thread.stack, self.base, total);
                        } else {
                            self.thread.frames.push(Frame::Bind { base: self.base as u32, pc: self.pc as u32 });
                        }
                        self.enter(c.f, total);
                    } else {
                        let vs = uses.iter().map(|x| get!(*x)).collect();
                        self.suspend(tail, self.pc);
                        self.after(Some(Val::Clo(c)), vs)?;
                    }
                }
                Instr::Const { tail, f } => match &self.consts[f as usize] {
                    Some(v) => push!(v.clone()),
                    None => {
                        if prog.fns[f as usize].1 != 0 {
                            return Err(Trap::arityMismatch.into());
                        }
                        self.suspend(tail, self.pc);
                        self.thread.frames.push(Frame::Const(f));
                        self.enter(f, 0);
                    }
                },
                Instr::SetConst { f, x } => {
                    self.consts[f as usize] = Some(get!(x));
                    push!(Val::UNIT)
                }
                Instr::Sys { op, n, args } => {
                    let v = self.sys(op, n as usize, args as usize)?;
                    push!(v)
                }
                Instr::Force { tail, x } => {
                    let Val::Thunk(i) = get!(x) else { return Err(Trap::notThunk.into()) };
                    match self.thunks.get(i as usize).ok_or(Trap::danglingRef)? {
                        Thunk::Done(v) => push!(v.clone()),
                        Thunk::Suspended(f) => {
                            let f = f.clone();
                            self.suspend(tail, self.pc);
                            self.thread.frames.push(Frame::Thunk(i));
                            self.steps += 1;
                            self.after(Some(f), vec![Val::UNIT])?;
                        }
                    }
                }
                Instr::Wait { tail, x } => {
                    let Val::Cell(i) = get!(x) else { return Err(Trap::notRef.into()) };
                    self.suspend(tail, self.pc);
                    let v = self.wait(i)?;
                    self.ret(v)?;
                }
                Instr::Thread => {
                    let i = match self.thread.frames.first() {
                        Some(Frame::Finish(i)) => *i as u64 + 1,
                        _ => 0,
                    };
                    push!(Val::UInt(Ty::U64, i))
                }
                Instr::Ret(x) => {
                    let v = take(&mut self.thread.stack[self.base + (x >> 1) as usize]);
                    self.thread.stack.truncate(self.base);
                    // The common case of `ret`.
                    if let Some(Frame::Bind { base, pc }) = self.thread.frames.last() {
                        self.steps += 1;
                        self.base = *base as usize;
                        self.pc = *pc as usize;
                        self.thread.frames.pop();
                        push!(v)
                    } else {
                        self.ret(v)?
                    }
                }
                Instr::Drop(x) => self.thread.stack[self.base + x as usize] = Val::Erased,
                Instr::SetField { x, i, y } => {
                    let v = if y >> 1 == x { at!(y).clone() } else { get!(y) };
                    let (_, fs) = match &mut self.thread.stack[self.base + x as usize] {
                        Val::Enum(_) => return Err(Trap::fieldOutOfRange.into()),
                        x => x.parts_mut().ok_or(Trap::notCtor)?,
                    };
                    *fs.get_mut(i as usize).ok_or(Trap::fieldOutOfRange)? = v;
                }
                Instr::SetScalar { width, word, offset, x, y } => {
                    let v = if y >> 1 == x { at!(y).clone() } else { get!(y) };
                    let (h, fs) = self.thread.stack[self.base + x as usize].parts_mut().ok_or(Trap::notCtor)?;
                    let at = scalar_at(fs.len(), word as usize, offset as usize)?;
                    write_scalar(h.scalars.bytes_mut(), at, width as usize, &v)?;
                }
                Instr::SetTag { x, tag } => match &mut self.thread.stack[self.base + x as usize] {
                    Val::Enum(t) => *t = tag as u32,
                    x => x.parts_mut().ok_or(Trap::notCtor)?.0.set_tag(tag as u32),
                },
                Instr::Join(to) => self.pc = to as usize,
                Instr::Jmp { n, depth, target, args } => {
                    let n = n as usize;
                    for x in &prog.uses[args as usize..args as usize + n] {
                        push!(get!(*x));
                    }
                    slide(&mut self.thread.stack, self.base + depth as usize, n);
                    self.pc = target as usize;
                }
                Instr::Case { x, table } => {
                    let tag = self.thread.stack[self.base + x as usize].branch()?;
                    let table = table as usize;
                    let i = if tag < prog.tables[table] as u64 { table + 2 + tag as usize } else { table + 1 };
                    let to = prog.tables[i];
                    if to == NOWHERE {
                        return Err(Trap::noAlternative.into());
                    }
                    self.pc = to as usize;
                }
                Instr::Trap(i) => return Err(prog.traps[i as usize].clone().into()),
            }
        }
        Ok(())
    }

    /// The function that an instruction belongs to.
    fn name_at(&self, pc: usize) -> &str {
        let i = self.prog.fns.partition_point(|f| f.0 as usize <= pc);
        self.prog.names.get(i.wrapping_sub(1)).map_or("unknown", |s| s)
    }

    /// Where a thread is.
    pub fn trace(&self, t: &Thread, pc: Option<usize>) {
        if let Some(pc) = pc {
            eprintln!("in {}: {:?}", self.name_at(pc), self.prog.code[pc]);
            for (i, v) in t.stack[self.base.min(t.stack.len())..].iter().enumerate() {
                eprintln!("  {i}: {}", self.show(v, 2));
            }
        }
        for f in t.frames.iter().rev().take(45) {
            match f {
                Frame::Bind { pc, .. } => eprintln!("  {}", self.name_at(*pc as usize)),
                Frame::App(_) => eprintln!("  more arguments"),
                Frame::ApplyTo(f) => eprintln!("  apply {}", self.show(f, 0)),
                Frame::Const(f) => eprintln!("  constant {}", self.prog.names[*f as usize]),
                Frame::Thunk(i) => eprintln!("  thunk {i}"),
                Frame::Wait => eprintln!("  wait"),
                Frame::Finish(i) => eprintln!("  end of thread {i}"),
            }
        }
        eprintln!("  ({} frames)", t.frames.len());
    }

    /// A value, down to a limited depth.
    pub fn show(&self, v: &Val, depth: usize) -> String {
        let all = |xs: &[Val]| {
            let more = if xs.len() > 12 { format!(" …{}", xs.len()) } else { String::new() };
            if depth == 0 {
                return format!("…{}", xs.len());
            }
            xs.iter().take(12).map(|x| self.show(x, depth - 1)).collect::<Vec<_>>().join(" ") + &more
        };
        match v {
            Val::Erased => "_".into(),
            Val::Nat(n) => n.to_string(),
            Val::BigNat(b) => format!("{b:x?}"),
            Val::Int(n) => format!("{n}i"),
            Val::BigInt(b) => format!("{b:x?}i"),
            Val::UInt(_, n) => format!("{n}u"),
            Val::Float(b) => format!("{}", f64::from_bits(*b)),
            Val::Float32(b) => format!("{}", f32::from_bits(*b)),
            Val::Enum(t) => format!("#{t}"),
            Val::Clo(c) => {
                let name = self.prog.names.get(c.f as usize).map_or("unknown", |s| s);
                format!("<{name} {}>", all(&c.args))
            }
            Val::Ref(i) => format!("ref{i}"),
            Val::Cell(i) => format!("cell{i}"),
            Val::Thunk(i) => format!("thunk{i}"),
            Val::Str(s) => format!("{:?}", s.chars().take(60).collect::<String>()),
            Val::Array(xs) => format!("[{}]", all(xs)),
            Val::Bytes(b) => format!("bytes{}", b.len()),
            _ => {
                let Some((h, fs)) = v.parts() else { return "?".into() };
                format!("(#{} {} | {:?})", h.tag(), all(fs), h.scalars.bytes())
            }
        }
    }
}
