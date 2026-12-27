//! Lean's tasks and promises in compiled programs.
//!
//! Compiled code can't leave a function in the middle and come back later. So while one of Lean's
//! threads waits, the system thread that runs it waits too, and another one goes on with the rest.
//! At most `limit` run at the same time.
//!
//! Values never change while two threads can see them, so threads share them freely. What does
//! change is here and in `rt.rs`, and is of two kinds. Constants, thunks and the results of tasks
//! get a value once. References and the queue of threads have a lock.
//!
//! With a limit of one, the order is always the same: that of the interpreter in `run.rs`.
//!
//! No value is dropped while a lock is held, because dropping a promise takes locks.

use crate::image::Sys;
use crate::rt::{Entry, Rt};
use crate::val::*;
use std::collections::VecDeque;
use std::io::Write;
use std::mem::take;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::mpsc::{channel, Sender};
use std::sync::{Mutex, MutexGuard, OnceLock};

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    // A panic ends the program, so no lock is ever left behind by one.
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// The place that an `IO.Ref` refers to. It is empty after `take`, until a value is put back.
/// Meanwhile others wait, so that `modify` is one step for them.
pub struct Slot(pub(crate) Mutex<Option<Val>>);

/// A value computed when it is first needed. Two threads may both compute it. The first one
/// that is finished decides.
pub struct Lazy {
    pub(crate) value: OnceLock<Val>,
    pub(crate) f: Mutex<Val>,
}

/// The result of a task or promise.
pub struct Cell {
    pub(crate) value: OnceLock<Val>,
    /// What goes on with the result, in this order.
    waiting: Mutex<Vec<Waiter>>,
    number: u64,
}

/// Part of the object that can resolve a promise. When nothing refers to that any more, the
/// result is `none`.
pub struct Guard {
    cell: Rc<Cell>,
    shared: &'static Shared,
}

impl Drop for Guard {
    fn drop(&mut self) {
        if self.cell.value.get().is_some() {
            return;
        }
        if self.shared.limit == 1 {
            // The interpreter only finds this out when nothing else can run.
            lock(&self.shared.pool).dropped.push(self.cell.clone());
        } else {
            self.shared.finish(&self.cell, Val::Enum(0));
        }
    }
}

/// What a system thread gets when it may go on.
pub(crate) enum Turn {
    /// The result that it has waited for.
    Value(Val),
    Job(Job),
}

/// A thread of Lean that hasn't started: apply `f` to a value that will be there by then.
pub(crate) struct Job {
    f: Val,
    arg: Val,
    /// It is an `IO` action, which takes one more argument.
    io: bool,
    /// The result is a task, whose result is wanted.
    bind: bool,
    /// Where the result goes.
    cell: Rc<Cell>,
}

pub(crate) enum Waiter {
    Thread(Sender<Turn>),
    Job(Job),
}

#[derive(Default)]
pub(crate) struct Pool {
    /// What can go on, with the value that it gets, in this order.
    ready: VecDeque<(Val, Waiter)>,
    /// System threads that have nothing to do.
    idle: Vec<Sender<Turn>>,
    /// How many threads are running.
    running: usize,
    /// Promises that nothing can resolve any more, if there is a fixed order.
    dropped: Vec<Rc<Cell>>,
    /// The result of the program, kept while other threads finish.
    result: Option<Val>,
}

/// What all threads of a program share.
pub(crate) struct Shared {
    pub fns: Vec<(u32, Entry)>,
    pub initialized: AtomicBool,
    pub out: Mutex<std::io::BufWriter<std::io::Stdout>>,
    pub files: Mutex<crate::Outputs>,
    /// How many threads may run at the same time.
    limit: usize,
    pool: Mutex<Pool>,
    /// The last allocation number that was used, or given to a thread to use.
    ids: AtomicU64,
    /// The table of functions by name, and the position of each function by its number.
    pub(crate) functions: (&'static [u8], crate::image::Index),
    /// The allocation numbers that the arguments use, which the program did not allocate.
    given: u64,
    /// How many of those given to threads were used.
    used: AtomicU64,
    cells: AtomicU64,
}

/// The stack of every thread but the first. Only what is used takes memory.
const STACK: usize = 1 << 30;

/// How many allocation numbers a thread gets at a time.
const BLOCK: u64 = 1 << 20;

/// A system thread that can go on now. It counts as running already.
enum Start {
    Send(Sender<Turn>, Turn),
    New(Job),
}

impl Pool {
    /// Let as many threads run as may.
    fn fill(&mut self, limit: usize) -> Vec<Start> {
        let mut out = vec![];
        while self.running < limit {
            let Some((v, next)) = self.ready.pop_front() else { break };
            self.running += 1;
            out.push(match next {
                Waiter::Thread(t) => Start::Send(t, Turn::Value(v)),
                Waiter::Job(job) => {
                    let job = Job { arg: v, ..job };
                    match self.idle.pop() {
                        Some(t) => Start::Send(t, Turn::Job(job)),
                        None => Start::New(job),
                    }
                }
            });
        }
        out
    }
}

impl Shared {
    pub fn new(limit: usize, ids: u64, fns: Vec<(u32, Entry)>, files: crate::Outputs) -> Shared {
        Shared {
            fns,
            initialized: AtomicBool::new(false),
            out: Mutex::new(std::io::BufWriter::with_capacity(1 << 16, std::io::stdout())),
            files: Mutex::new(files),
            limit,
            pool: Mutex::new(Pool { running: 1, ..Pool::default() }),
            ids: AtomicU64::new(ids),
            functions: (&[], Default::default()),
            given: ids,
            used: AtomicU64::new(ids),
            cells: AtomicU64::new(0),
        }
    }

    /// A cell, which other threads can reach, and so what it holds.
    fn cell(&self, v: Option<Val>) -> Rc<Cell> {
        let value = OnceLock::new();
        if let Some(v) = v {
            v.share();
            let _ = value.set(v);
        }
        Rc::new_shared(Cell { value, waiting: Mutex::new(vec![]), number: self.cells.fetch_add(1, Relaxed) })
    }

    /// Give a cell its value, unless it has one.
    fn finish(&'static self, cell: &Cell, v: Val) {
        v.share();
        let waiters = {
            let mut waiting = lock(&cell.waiting);
            if cell.value.get().is_some() {
                return;
            }
            let _ = cell.value.set(v.clone());
            take(&mut *waiting)
        };
        if !waiters.is_empty() {
            self.add(waiters.into_iter().map(|w| (v.clone(), w)).collect())
        }
    }

    fn add(&'static self, ready: Vec<(Val, Waiter)>) {
        let start = {
            let mut pool = lock(&self.pool);
            pool.ready.extend(ready);
            pool.fill(self.limit)
        };
        self.start(start)
    }

    fn start(&'static self, threads: Vec<Start>) {
        for t in threads {
            match t {
                Start::Send(t, turn) => {
                    let _ = t.send(turn);
                }
                Start::New(job) => {
                    let run = move || {
                        let mut m = Rt::new(self);
                        m.enter();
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

    /// A thread stops running. Others may go on instead.
    fn release(&'static self, mut pool: MutexGuard<Pool>) {
        pool.running -= 1;
        let mut start = pool.fill(self.limit);
        if pool.running == 0 {
            // Nothing can run. Either this is the end of the program, or a promise was dropped.
            if let Some(v) = pool.result.take() {
                drop(pool);
                self.exit(v)
            }
            let mut dropped = take(&mut pool.dropped);
            dropped.sort_by_key(|c| c.number);
            for c in dropped {
                let waiters = take(&mut *lock(&c.waiting));
                if waiters.is_empty() {
                    pool.dropped.push(c);
                } else {
                    let _ = c.value.set(Val::Enum(0));
                    pool.ready.extend(waiters.into_iter().map(|w| (Val::Enum(0), w)));
                }
            }
            start = pool.fill(self.limit);
            if start.is_empty() {
                drop(pool);
                self.stop(Trap::deadlock)
            }
        }
        drop(pool);
        self.start(start)
    }

    /// The end of the program, with its result.
    fn exit(&self, v: Val) -> ! {
        let _ = lock(&self.out).flush();
        let n = if self.limit == 1 { &self.ids } else { &self.used };
        eprintln!("finished, {} allocations", n.load(Relaxed) - self.given);
        let success = v.branch() == Ok(0);
        if let Err(e) = lock(&self.files).finish(success) {
            eprintln!("{e}");
            std::process::exit(1)
        }
        std::process::exit(!success as i32)
    }
    pub fn stop(&self, t: Trap) -> ! {
        let _ = lock(&self.out).flush();
        let _ = lock(&self.files).finish(false);
        eprintln!("trap: {t:?}");
        std::process::exit(1)
    }
}

impl Rt {
    /// Before other threads run instead of this one, or the program ends.
    fn leave(&mut self) {
        if self.shared.limit == 1 {
            self.shared.ids.store(self.ids, Relaxed);
        } else {
            self.shared.used.fetch_add(self.ids - self.counted, Relaxed);
            self.counted = self.ids;
        }
    }
    /// Before this thread runs. If there is only one at a time, they all continue the same
    /// numbers. Otherwise each takes some for itself when it needs them.
    pub(crate) fn enter(&mut self) {
        if self.shared.limit == 1 {
            self.ids = self.shared.ids.load(Relaxed);
            self.last = u64::MAX;
        }
    }
    #[cold]
    #[inline(never)]
    pub(crate) fn more_ids(&mut self) {
        self.shared.used.fetch_add(self.ids - self.counted, Relaxed);
        self.ids = self.shared.ids.fetch_add(BLOCK, Relaxed);
        self.counted = self.ids;
        self.last = self.ids + BLOCK;
        if self.last >= 1 << 48 {
            self.stop(Trap::tooLarge)
        }
    }

    /// Which of Lean's threads is running.
    pub fn thread(&self) -> u64 {
        self.current
    }

    /// Someone has taken the value of a reference. Wait a little for it to come back.
    #[cold]
    #[inline(never)]
    pub(crate) fn taken(&mut self, tries: &mut u32) {
        if self.shared.limit == 1 {
            // Whoever took it waits for something else, so it won't.
            self.stop(Trap::deadlock)
        }
        *tries += 1;
        if *tries < 100 {
            std::thread::yield_now()
        } else {
            std::thread::sleep(std::time::Duration::from_micros(50))
        }
    }

    /// The result of a task or promise.
    pub fn wait(&mut self, x: Val) -> Val {
        let Val::Cell(c) = &x else { self.stop(Trap::notRef) };
        if let Some(v) = c.value.get() {
            return v.clone();
        }
        let turn = {
            let mut waiting = lock(&c.waiting);
            if let Some(v) = c.value.get() {
                return v.clone();
            }
            let (me, turn) = channel();
            waiting.push(Waiter::Thread(me));
            turn
        };
        self.leave();
        self.shared.release(lock(&self.shared.pool));
        match turn.recv() {
            Ok(Turn::Value(v)) => {
                self.enter();
                v
            }
            // Cannot happen: the sender is kept until it is used, and only for a value.
            _ => self.stop(Trap::deadlock),
        }
    }

    /// The program is finished, except for other threads.
    pub(crate) fn finished(self, v: Val) -> ! {
        v.share();
        lock(&self.shared.pool).result = Some(v);
        self.go_on()
    }

    /// The running thread is finished. Go on with others, for as long as there are any.
    fn go_on(mut self) -> ! {
        let (me, turn) = channel();
        loop {
            self.leave();
            let mut pool = lock(&self.shared.pool);
            let job = match pool.ready.pop_front() {
                Some((v, Waiter::Job(job))) => {
                    drop(pool);
                    Job { arg: v, ..job }
                }
                next => {
                    pool.idle.push(me.clone());
                    match next {
                        Some((v, Waiter::Thread(t))) => {
                            drop(pool);
                            let _ = t.send(Turn::Value(v));
                        }
                        _ => self.shared.release(pool),
                    }
                    match turn.recv() {
                        Ok(Turn::Job(job)) => job,
                        // Cannot happen, as in `wait`.
                        _ => self.stop(Trap::deadlock),
                    }
                }
            };
            self.enter();
            self.run_job(job)
        }
    }

    fn run_job(&mut self, job: Job) {
        self.current = job.cell.number + 1;
        let mut v = if job.io {
            self.apply(job.f, &mut [job.arg, Val::UNIT])
        } else {
            self.apply(job.f, &mut [job.arg])
        };
        if job.bind {
            v = self.wait(v);
        }
        self.shared.finish(&job.cell, v)
    }

    /// The operations on tasks and promises.
    pub(crate) fn thread_op(&mut self, op: Sys, n: usize, [x, y]: [Val; 2]) -> Res<Val> {
        let shared = self.shared;
        Ok(match (op, n) {
            (Sys::ThreadPure, 1) => Val::Cell(shared.cell(Some(x))),
            (Sys::ThreadSpawn, 1) => {
                // The job, and so the thread that runs it, is the only one to use the function.
                let x = x.send();
                let cell = shared.cell(None);
                let job = Job { f: x, arg: Val::ERASED, io: false, bind: false, cell: cell.clone() };
                shared.add(vec![(Val::UNIT, Waiter::Job(job))]);
                Val::Cell(cell)
            }
            (Sys::ThreadMap | Sys::ThreadBind | Sys::ThreadMapIO | Sys::ThreadBindIO, 2) => {
                let Val::Cell(source) = &y else { return Err(Trap::notRef) };
                let x = x.send();
                let cell = shared.cell(None);
                let job = Waiter::Job(Job {
                    f: x,
                    arg: Val::ERASED,
                    io: matches!(op, Sys::ThreadMapIO | Sys::ThreadBindIO),
                    bind: matches!(op, Sys::ThreadBind | Sys::ThreadBindIO),
                    cell: cell.clone(),
                });
                let now = {
                    let mut waiting = lock(&source.waiting);
                    match source.value.get() {
                        Some(v) => Some((v.clone(), job)),
                        None => {
                            waiting.push(job);
                            None
                        }
                    }
                };
                if let Some(x) = now {
                    shared.add(vec![x])
                }
                Val::Cell(cell)
            }
            (Sys::ThreadState, 1) => match &x {
                Val::Cell(c) => Val::num(Ty::U8, if c.value.get().is_some() { 2 } else { 0 }),
                _ => return Err(Trap::notRef),
            },
            (Sys::NewCell, 0) => {
                let cell = shared.cell(None);
                let guard = Val::Guard(Rc::new(Guard { cell: cell.clone(), shared }));
                self.ctor2(PROMISE, 0, [Val::Cell(cell), guard])
            }
            (Sys::ResolveCell, 2) => {
                let Val::C2(o) = &y else { return Err(Trap::notPromise) };
                let (PROMISE, Val::Cell(cell)) = (o.head.tag(), &o.fields[0]) else { return Err(Trap::notPromise) };
                let v = self.ctor1(1, 0, [x]);
                shared.finish(cell, v);
                Val::UNIT
            }
            _ => return Err(Trap::primArity),
        })
    }
}
