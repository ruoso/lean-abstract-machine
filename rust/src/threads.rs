//! Lean's tasks and promises in compiled programs.
//!
//! Compiled code can't leave a function in the middle and come back later. So while one of Lean's
//! threads waits, the system thread that runs it waits too, and others go on with the rest. But
//! only one runs at a time: the one that has the `Rt`, with the whole state of the machine. It
//! gives that to another one through a channel when it has to wait, or is finished. So there are
//! no races, and the order is always the same. It is the order of the interpreter in `run.rs`.

use crate::rt::Rt;
use crate::image::Sys;
use crate::val::*;
use std::mem::{replace, take};
use std::sync::mpsc::{channel, Sender};

/// What a system thread gets when it is its turn.
pub(crate) enum Turn {
    /// The result that it has waited for.
    Value(Rt, Val),
    Job(Rt, Job),
}
pub(crate) type Worker = Sender<Turn>;

/// A thread of Lean that hasn't started: apply `f` to a value that will be there by then.
pub(crate) struct Job {
    f: Val,
    arg: Val,
    /// It is an `IO` action, which takes one more argument.
    io: bool,
    /// The result is a task, whose result is wanted.
    bind: bool,
    /// Where the result goes.
    cell: u64,
}

pub(crate) enum Waiter {
    Thread(Worker),
    Job(Job),
}

pub(crate) enum Cell {
    Done(Val),
    /// What goes on with the result, in this order. If this is a promise, a reference to the
    /// object that can resolve it, to see whether that still exists.
    Pending(Vec<Waiter>, Option<Weak<Obj<[Val; 1]>>>),
}

/// The stack of every thread but the first. Only what is used takes memory.
const STACK: usize = 1 << 30;

impl Rt {
    /// Which of Lean's threads is running.
    pub fn thread(&self) -> u64 {
        self.current
    }

    fn cell(&mut self, i: u64) -> Res<&mut Cell> {
        self.cells.get_mut(i as usize).ok_or(Trap::danglingRef)
    }
    fn new_cell(&mut self, c: Cell) -> u64 {
        self.cells.push(c);
        self.cells.len() as u64 - 1
    }

    /// The result of a task or promise.
    pub fn wait(&mut self, x: Val) -> Val {
        let Val::Cell(i) = x else { self.stop(Trap::notRef) };
        let turn = match self.cell(i) {
            Err(t) => self.stop(t),
            Ok(Cell::Done(v)) => return v.clone(),
            Ok(Cell::Pending(waiters, _)) => {
                let (me, turn) = channel();
                waiters.push(Waiter::Thread(me));
                turn
            }
        };
        let current = self.current;
        let (v, next) = self.next();
        // Maybe it is this thread's own turn again. Then this sends to itself.
        next.start(replace(self, Rt::empty()), v);
        match turn.recv() {
            Ok(Turn::Value(m, v)) => {
                *self = m;
                self.current = current;
                v
            }
            // Cannot happen: the sender is kept until it is used, and only for a value.
            _ => self.stop(Trap::deadlock),
        }
    }

    /// Give a cell its value, unless it has one.
    fn finish(&mut self, i: u64, v: Val) -> Res<()> {
        let cell = self.cell(i)?;
        if let Cell::Pending(waiters, _) = cell {
            let waiters = take(waiters);
            *cell = Cell::Done(v.clone());
            self.ready.extend(waiters.into_iter().map(|w| (v.clone(), w)));
        }
        Ok(())
    }

    /// What to go on with. If that is nothing, this is the end of the program.
    fn next(&mut self) -> (Val, Waiter) {
        if self.ready.is_empty() {
            if let Some(v) = self.result.take() {
                self.exit(v)
            }
            self.drop_promises();
        }
        match self.ready.pop_front() {
            Some(x) => x,
            None => self.stop(Trap::deadlock),
        }
    }

    /// Nothing can run. A promise that nothing refers to any more has the result `none`.
    fn drop_promises(&mut self) {
        for i in 0..self.cells.len() {
            if let Cell::Pending(waiters, Some(promise)) = &self.cells[i] {
                if !waiters.is_empty() && promise.strong_count() == 0 {
                    let r = self.finish(i as u64, Val::Enum(0));
                    self.ok(r)
                }
            }
        }
    }

    /// The running thread is finished. Go on with others, for as long as there are any.
    pub(crate) fn go_on(mut self) -> ! {
        loop {
            let (v, next) = self.next();
            let job = match next {
                Waiter::Job(job) => Job { arg: v, ..job },
                Waiter::Thread(_) => {
                    let (me, turn) = channel();
                    self.idle.push(me);
                    next.start(self, v);
                    match turn.recv() {
                        Ok(Turn::Job(m, job)) => {
                            self = m;
                            job
                        }
                        // Cannot happen, as in `wait`.
                        _ => Rt::empty().stop(Trap::deadlock),
                    }
                }
            };
            self.run_job(job)
        }
    }

    fn run_job(&mut self, job: Job) {
        self.current = job.cell + 1;
        let mut v = if job.io {
            self.apply(job.f, &mut [job.arg, Val::UNIT])
        } else {
            self.apply(job.f, &mut [job.arg])
        };
        if job.bind {
            v = self.wait(v);
        }
        let r = self.finish(job.cell, v);
        self.ok(r)
    }

    /// The operations on tasks and promises.
    pub(crate) fn thread_op(&mut self, op: Sys, n: usize, [x, y]: [Val; 2]) -> Res<Val> {
        let of = |v: &Val| if let Val::Cell(i) = v { Ok(*i) } else { Err(Trap::notRef) };
        Ok(match (op, n) {
            (Sys::ThreadPure, 1) => Val::Cell(self.new_cell(Cell::Done(x))),
            (Sys::ThreadSpawn, 1) => {
                let cell = self.new_cell(Cell::Pending(vec![], None));
                let job = Job { f: x, arg: Val::Erased, io: false, bind: false, cell };
                self.ready.push_back((Val::UNIT, Waiter::Job(job)));
                Val::Cell(cell)
            }
            (Sys::ThreadMap | Sys::ThreadBind | Sys::ThreadMapIO | Sys::ThreadBindIO, 2) => {
                let source = of(&y)?;
                let cell = self.new_cell(Cell::Pending(vec![], None));
                let job = Waiter::Job(Job {
                    f: x,
                    arg: Val::Erased,
                    io: matches!(op, Sys::ThreadMapIO | Sys::ThreadBindIO),
                    bind: matches!(op, Sys::ThreadBind | Sys::ThreadBindIO),
                    cell,
                });
                match self.cell(source)? {
                    Cell::Done(v) => {
                        let v = v.clone();
                        self.ready.push_back((v, job))
                    }
                    Cell::Pending(waiters, _) => waiters.push(job),
                }
                Val::Cell(cell)
            }
            (Sys::ThreadState, 1) => match self.cell(of(&x)?)? {
                Cell::Done(_) => Val::num(Ty::U8, 2),
                Cell::Pending(..) => Val::num(Ty::U8, 0),
            },
            (Sys::NewCell, 0) => {
                let i = self.new_cell(Cell::Pending(vec![], None));
                let p = self.ctor(PROMISE, 0, [Val::Cell(i)]);
                if let (Val::C1(o), Cell::Pending(_, promise)) = (&p, self.cell(i)?) {
                    *promise = Some(Rc::downgrade(o));
                }
                p
            }
            (Sys::ResolveCell, 2) => {
                let i = match &y {
                    Val::C1(o) if o.head.tag() == PROMISE => of(&o.fields[0])?,
                    _ => return Err(Trap::notPromise),
                };
                let v = self.ctor(1, 0, [x]);
                self.finish(i, v)?;
                Val::UNIT
            }
            _ => return Err(Trap::primArity),
        })
    }
}

impl Waiter {
    /// Let this go on with the value `v`, while the thread that calls this one stops.
    fn start(self, mut m: Rt, v: Val) {
        match self {
            Waiter::Thread(t) => {
                let _ = t.send(Turn::Value(m, v));
            }
            Waiter::Job(job) => {
                let job = Job { arg: v, ..job };
                if let Some(t) = m.idle.pop() {
                    let _ = t.send(Turn::Job(m, job));
                    return;
                }
                let run = move || {
                    m.run_job(job);
                    m.go_on()
                };
                if let Err(e) = std::thread::Builder::new().stack_size(STACK).spawn(run) {
                    eprintln!("cannot start a thread: {e}");
                    std::process::exit(2)
                }
            }
        }
    }
}
