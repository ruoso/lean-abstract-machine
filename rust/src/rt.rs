//! What programs compiled to Rust need while they run. `LeanMachine/ToRust.lean` writes them.
//!
//! A compiled program has the same values, operations and allocation numbers as an interpreted
//! one, if it runs one thread at a time. It doesn't count steps. `threads.rs` has Lean's tasks. A
//! trap ends the process.

pub use crate::image::Sys;
pub use crate::prim::{look, look1, look2, look3, Bin, Cmp, IntOp, Prim};
pub use crate::val::*;
use crate::image::Index;
use crate::threads::{lock, Lazy, Shared, Slot};
use std::io::Write;
pub use std::mem::ManuallyDrop;
use std::mem::take;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::atomic::AtomicU32;
pub use std::sync::OnceLock;
use std::sync::Mutex;

/// A function as closures call it. Takes its arguments out of a list of the right length, and
/// leaves nothing there that has to be freed.
pub type Entry = fn(&mut Rt, &mut [Val]) -> Val;

/// A literal that needs memory.
pub enum Lit {
    Str(&'static str),
    /// A number of at least 2^64.
    Nat(&'static [u64]),
}

/// What one crate of a compiled program has. Nothing here depends on other crates, so one that has
/// not changed doesn't have to be compiled again.
pub struct Part {
    /// The functions that closures can refer to: number, arity and code. The number comes from the
    /// name of the function.
    pub fns: &'static [(u32, u32, Entry)],
    pub lits: &'static [Lit],
    /// The literals as values, once the program runs.
    pub values: &'static [OnceLock<Val>],
    /// The functions that this crate makes closures of.
    pub uses: &'static [Fun],
}

/// A function that may be in any crate.
pub struct Fun {
    id: u32,
    /// Where it is in the table of this program.
    index: AtomicU32,
}

impl Fun {
    pub const fn new(id: u32) -> Fun {
        Fun { id, index: AtomicU32::new(0) }
    }
    #[inline(always)]
    pub fn at(&self) -> u32 {
        self.index.load(Relaxed)
    }
}

fn no_entry(m: &mut Rt, _: &mut [Val]) -> Val {
    m.stop(Trap::unknownFn)
}

/// How many objects of each size a thread keeps to use again.
const KEEP: usize = 1024;

/// Objects that nothing refers to, with nothing in their fields. New ones are made from these, which
/// takes less time than to give their memory back and ask for it again.
#[derive(Default)]
struct Empty {
    c0: Vec<Rc<Obj<[Val; 0]>>>,
    c1: Vec<Rc<Obj<[Val; 1]>>>,
    c2: Vec<Rc<Obj<[Val; 2]>>>,
    c3: Vec<Rc<Obj<[Val; 3]>>>,
    c4: Vec<Rc<Obj<[Val; 4]>>>,
    c5: Vec<Rc<Obj<[Val; 5]>>>,
    c6: Vec<Rc<Obj<[Val; 6]>>>,
    c7: Vec<Rc<Obj<[Val; 7]>>>,
    c8: Vec<Rc<Obj<[Val; 8]>>>,
    closures: Vec<Rc<Clo>>,
}

#[inline(always)]
fn keep<T>(list: &mut Vec<Rc<T>>, o: Rc<T>) {
    if list.len() < KEEP {
        list.push(o)
    }
}

// One function for each number of fields. If these were generic, every crate of a program would have
// its own, and the processor would have to load them all.
macro_rules! sizes {
    ($($n:literal $c:ident $list:ident $ctor:ident $ctors:ident $make:ident $open:ident),*) => {
        impl Rt {
            $(
            /// A new constructor, with its scalars. Writing them after would need to check that
            /// nothing else refers to it.
            #[inline(never)]
            pub fn $ctors(&mut self, tag: u32, scalars: Scalars, fields: [Val; $n]) -> Val {
                let head = Head::new(tag, self.id(), scalars);
                self.$make(head, fields)
            }
            /// A new constructor.
            #[inline(never)]
            pub fn $ctor(&mut self, tag: u32, scalars: usize, fields: [Val; $n]) -> Val {
                let head = self.head(tag, scalars);
                self.$make(head, fields)
            }
            #[inline(always)]
            fn $make(&mut self, head: Head, fields: [Val; $n]) -> Val {
                if let Some(mut o) = self.empty.$list.pop() {
                    if let Some(to) = Rc::get_mut(&mut o) {
                        to.head = head;
                        // There was nothing in the fields.
                        std::mem::forget(std::mem::replace(&mut to.fields, fields));
                        return Val::$c(o);
                    }
                }
                Val::$c(Rc::new(Obj { head, fields }))
            }
            /// Like `open_some`. Mostly these are all the fields, and then there is nothing else to free.
            #[inline(never)]
            #[allow(unused_comparisons)]
            pub fn $open(&mut self, v: Val, fields: [usize; $n]) -> [Val; $n] {
                match v {
                    Val::$c(mut o) if fields.iter().all(|i| *i < $n) => {
                        if Rc::strong_count(&o) == 1 {
                            if let Some(x) = Rc::get_mut(&mut o) {
                                let out = std::array::from_fn(|k| take(&mut x.fields[fields[k]]));
                                keep(&mut self.empty.$list, o);
                                return out;
                            }
                        }
                        let out = std::array::from_fn(|k| o.fields[fields[k]].clone());
                        self.done(Val::$c(o));
                        out
                    }
                    v => {
                        let mut out = [const { Val::ERASED }; $n];
                        self.open_some(v, &fields, &mut out);
                        out
                    }
                }
            }
            )*
        }
    };
}
sizes!(
    0 C0 c0 ctor0 ctor0s make0 open0, 1 C1 c1 ctor1 ctor1s make1 open1, 2 C2 c2 ctor2 ctor2s make2 open2,
    3 C3 c3 ctor3 ctor3s make3 open3, 4 C4 c4 ctor4 ctor4s make4 open4, 5 C5 c5 ctor5 ctor5s make5 open5,
    6 C6 c6 ctor6 ctor6s make6 open6, 7 C7 c7 ctor7 ctor7s make7 open7, 8 C8 c8 ctor8 ctor8s make8 open8
);

/// A constructor without scalars that is not an object, but a Rust value. Functions return their
/// result like this if its type in Lean has few fields. If it has to be an object after all, `close`
/// makes the one that there would have been.
pub struct Out<const N: usize> {
    pub kind: u32,
    /// How many fields it has. The others are erased.
    pub len: u32,
    /// Its allocation number, or 0.
    pub id: u64,
    pub f: [Val; N],
}

/// At most how many fields an `Out` has.
pub const OUT: usize = 3;

/// What one system thread has for itself, and where to find the rest.
pub struct Rt {
    /// The last allocation number used.
    pub ids: u64,
    /// The last one that this thread may use.
    pub(crate) last: u64,
    /// Up to which one they are counted.
    pub(crate) counted: u64,
    pub(crate) shared: &'static Shared,
    /// Which of Lean's threads is running: 0 for the main one.
    pub(crate) current: u64,
    empty: Empty,
    /// The constructor that the last `Val::Held` stands for: its tag, number of fields and fields.
    held: (u32, u32, [Val; OUT]),
}

const USAGE: &str = "usage: lean-machine-compiler [--threads=N] [--args=IMAGE] [--olean=PATH] [--ilean=PATH] [--c=PATH] [--export=PATH] [--ask] [--sandbox=MODE] [FILE [MODULE]]";

/// Run a program, starting with `start`. The image on the command line has no code, only arguments.
/// `functions` is the table of `functions.rs`.
pub fn main_(parts: &'static [&'static Part], start: Entry, functions: &'static [u8]) -> ! {
    let (args, image, threads, outputs) = match options() {
        Ok(x) => x,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2)
        }
    };
    crate::with_stack(Some(threads), move || {
        let n = parts.iter().map(|p| p.fns.len()).sum::<usize>();
        let mut fns: Vec<(u32, Entry)> = Vec::with_capacity(n + 1);
        let mut index = Index::with_capacity_and_hasher(n, Default::default());
        fns.push((0, no_entry));
        for p in parts {
            for &(id, arity, f) in p.fns {
                index.insert(id, fns.len() as u32);
                fns.push((arity, f));
            }
        }
        for p in parts {
            for f in p.uses {
                // If there is none, it is the one that traps.
                f.index.store(index.get(&f.id).copied().unwrap_or(0), Relaxed)
            }
            for (l, v) in p.lits.iter().zip(p.values) {
                let x = match l {
                    Lit::Str(s) => Val::str(s.to_string()),
                    Lit::Nat(n) => Val::big_nat(n.to_vec()),
                };
                x.freeze();
                let _ = v.set(x);
            }
        }
        let (files, names) = crate::Outputs::open(&outputs).unwrap_or_else(|e| crate::fail(&e));
        let (mut args, ids) = arguments(&args, image, &index, threads, &names).unwrap_or_else(|e| crate::fail(&e));
        crate::lock();
        // It is there until the program ends.
        let mut shared = Shared::new(threads, ids, fns, files);
        shared.functions = (functions, index);
        let mut m = Rt::new(Box::leak(Box::new(shared)));
        m.enter();
        let v = start(&mut m, &mut args);
        m.finished(v)
    })
}

/// The names on the command line, the path of the image, how many threads may run at the same
/// time (without the option, as many as there are processors), and the options of the files to write.
fn options() -> Result<(Vec<String>, Option<String>, usize, Vec<String>), String> {
    let (mut names, mut image, mut threads, mut outputs) = (vec![], None, None, vec![]);
    for a in std::env::args().skip(1) {
        if let Some(path) = a.strip_prefix("--args=") {
            image = Some(path.to_string());
        } else if crate::Outputs::is_option(&a) {
            outputs.push(a);
        } else if crate::ask_option(&a) {
        } else if let Some(m) = crate::sandbox_option(&a) {
            m?;
        } else if let Some(n) = a.strip_prefix("--threads=") {
            threads = Some(n.parse().ok().filter(|n| *n > 0).ok_or(USAGE)?);
        } else if a.starts_with("--") {
            return Err(USAGE.into());
        } else {
            names.push(a);
        }
    }
    let threads = threads.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()));
    Ok((names, image, threads, outputs))
}

fn arguments(
    names: &[String],
    image: Option<String>,
    fns: &Index,
    threads: usize,
    outputs: &[String],
) -> Result<(Vec<Val>, u64), String> {
    let input = crate::input(&names.iter().collect::<Vec<_>>())?.ok_or(USAGE)?;
    match image {
        None => Ok((vec![Val::str(input)], 0)),
        Some(path) => {
            let bytes = std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
            crate::arguments(&crate::image::Reader::new(&bytes).image()?, input, Some(fns), threads, outputs)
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
        Rt { ids: 0, last: 0, counted: 0, shared, current: 0, empty: Empty::default(), held: Default::default() }
    }
    #[cold]
    #[inline(never)]
    pub fn stop(&mut self, t: Trap) -> ! {
        self.shared.stop(t)
    }
    #[cold]
    #[inline(never)]
    pub fn missing(&mut self, what: &str) -> ! {
        self.stop(Trap::missing(std::sync::Arc::from(what)))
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

    /// The next allocation number.
    #[inline(always)]
    pub fn id(&mut self) -> u64 {
        let id = self.ids();
        *id += 1;
        *id
    }
    #[inline(always)]
    fn head(&mut self, tag: u32, scalars: usize) -> Head {
        Head::new(tag, self.id(), Scalars::zeros(scalars))
    }

    /// The object that `o` stands for.
    #[inline(always)]
    pub fn close<const N: usize>(&mut self, mut o: Out<N>) -> Val {
        let v = self.close_(o.kind, o.len, o.id, &mut o.f);
        std::mem::forget(o);
        v
    }
    /// Leaves nothing in `f` that has to be freed.
    #[inline(never)]
    fn close_(&mut self, kind: u32, len: u32, id: u64, f: &mut [Val]) -> Val {
        let head = Head::new(kind, id, Scalars::NONE);
        match (len, f) {
            (0, _) if id == 0 => Val::Enum(kind as u64),
            (0, _) => self.make0(head, []),
            (1, [a, ..]) => self.make1(head, [take(a)]),
            (2, [a, b, ..]) => self.make2(head, [take(a), take(b)]),
            (3, [a, b, c, ..]) => self.make3(head, [take(a), take(b), take(c)]),
            _ => self.stop(Trap::fieldOutOfRange),
        }
    }
    /// Take an object apart. If there are more than `N` fields, the others are lost. That doesn't
    /// matter where only the first ones are used, and `close` notices it.
    #[inline(always)]
    pub fn out<const N: usize>(&mut self, v: Val) -> Out<N> {
        let mut f = [const { Val::ERASED }; N];
        let (kind, len, id) = self.out_(v, &mut f);
        Out { kind, len, id, f }
    }
    #[inline(never)]
    fn out_(&mut self, v: Val, f: &mut [Val]) -> (u32, u32, u64) {
        macro_rules! out {
            ($($c:ident $list:ident),*) => {
                match v {
                    Val::Enum(n) => (n as u32, 0, 0),
                    $(Val::$c(mut o) if o.head.scalars.bytes().is_empty() => {
                        let r = (o.head.tag(), o.fields.len() as u32, o.head.id());
                        match Rc::get_mut(&mut o) {
                            Some(x) => {
                                f.iter_mut().zip(x.fields.iter_mut()).for_each(|(to, x)| *to = take(x));
                                x.fields.iter_mut().for_each(|x| self.done(take(x)));
                                keep(&mut self.empty.$list, o)
                            }
                            None => {
                                f.iter_mut().zip(o.fields.iter()).for_each(|(to, x)| *to = x.clone());
                                self.done(Val::$c(o))
                            }
                        }
                        r
                    })*
                    v => self.out_many(v, f),
                }
            };
        }
        out!(C1 c1, C2 c2, C3 c3)
    }
    #[inline(never)]
    fn out_many(&mut self, v: Val, f: &mut [Val]) -> (u32, u32, u64) {
        let kind = v.branch();
        let kind = self.ok(kind).min(u32::MAX as u64) as u32;
        let r = match v.as_ctor() {
            Some(c) => {
                f.iter_mut().enumerate().for_each(|(i, to)| *to = c.get(i).map_or(Val::ERASED, B::val));
                // With scalars it can't be closed again.
                (kind, if c.data.is_empty() { c.len() as u32 } else { u32::MAX }, c.id)
            }
            None => (kind, u32::MAX, 0),
        };
        self.done(v);
        r
    }
    /// The same constructor, with room for another number of fields.
    #[inline(always)]
    pub fn fit<const N: usize, const M: usize>(&mut self, o: Out<N>) -> Out<M> {
        let mut f = [const { Val::ERASED }; M];
        for (i, x) in o.f.into_iter().enumerate() {
            if i < M { f[i] = x } else { self.done(x) }
        }
        Out { kind: o.kind, len: o.len, id: o.id, f }
    }
    /// What a closure returns for this.
    #[inline(always)]
    pub fn hold<const N: usize>(&mut self, o: Out<N>) -> Val {
        if o.len == 0 {
            return self.close(o);
        }
        self.held.0 = o.kind;
        self.held.1 = o.len;
        for (to, x) in self.held.2.iter_mut().zip(o.f) {
            // There was nothing.
            std::mem::forget(std::mem::replace(to, x));
        }
        Val::Held(o.id)
    }

    /// A constructor with more fields than those below.
    #[inline(never)]
    pub fn ctor_many(&mut self, tag: u32, scalars: usize, fields: Vec<Val>) -> Val {
        Val::CN(Rc::new(Obj { head: self.head(tag, scalars), fields }))
    }

    /// Forget a value.
    #[inline(always)]
    pub fn done(&mut self, v: Val) {
        if v.is_flat() {
            std::mem::forget(v)
        } else {
            self.free(v)
        }
    }
    /// The same as dropping it, but keeps the objects that nothing refers to any more. The last field
    /// of each is next in the loop, so a long list doesn't need a deep stack.
    #[inline(never)]
    fn free(&mut self, mut v: Val) {
        // Mostly there are others.
        if v.count() > 1 {
            return drop(v);
        }
        macro_rules! free {
            ($($c:ident $list:ident),*) => {
                match v {
                    $(Val::$c(mut o) => {
                        if Rc::strong_count(&o) > 1 {
                            return;
                        }
                        let Some(x) = Rc::get_mut(&mut o) else { return };
                        let mut next = Val::ERASED;
                        for f in x.fields.iter_mut() {
                            if !f.is_flat() {
                                let before = std::mem::replace(&mut next, take(f));
                                self.done(before)
                            }
                        }
                        keep(&mut self.empty.$list, o);
                        next
                    })*
                    Val::CN(o) => {
                        if let Ok(o) = Rc::try_unwrap(o) {
                            o.fields.into_iter().for_each(|x| self.done(x))
                        }
                        return;
                    }
                    Val::Array(xs) => {
                        if let Ok(xs) = Rc::try_unwrap(xs) {
                            xs.into_iter().for_each(|x| self.done(x))
                        }
                        return;
                    }
                    Val::Clo(mut c) => {
                        if let Some(x) = Rc::get_mut(&mut c) {
                            x.args.slice_mut().iter_mut().for_each(|x| self.done(take(x)));
                            keep(&mut self.empty.closures, c)
                        }
                        return;
                    }
                    _ => return,
                }
            };
        }
        while !v.is_flat() {
            v = free!(C0 c0, C1 c1, C2 c2, C3 c3, C4 c4, C5 c5, C6 c6, C7 c7, C8 c8);
        }
    }

    /// Forget a constructor, except for the given fields, which are all different. If nothing else
    /// refers to it, they don't have to be counted.
    #[inline(never)]
    pub fn open_some(&mut self, mut v: Val, fields: &[usize], out: &mut [Val]) {
        if v.count() > 1 {
            if let Some((_, fs)) = v.parts() {
                if !fields.iter().zip(out).all(|(i, v)| fs.get(*i).map(|f| *v = f.clone()).is_some()) {
                    self.stop(Trap::fieldOutOfRange)
                }
                return;
            }
        }
        macro_rules! open {
            ($($c:ident $list:ident),*) => {
                match v {
                    $(Val::$c(mut o) if fields.iter().all(|i| *i < o.fields.len()) => match Rc::get_mut(&mut o) {
                        Some(x) => {
                            fields.iter().zip(out).for_each(|(i, v)| *v = take(&mut x.fields[*i]));
                            for f in x.fields.iter_mut() {
                                if !f.is_flat() {
                                    self.free(take(f))
                                }
                            }
                            return keep(&mut self.empty.$list, o);
                        }
                        None => Val::$c(o),
                    })*
                    v => v,
                }
            };
        }
        v = open!(C1 c1, C2 c2, C3 c3, C4 c4, C5 c5, C6 c6, C7 c7, C8 c8);
        if !v.take_fields(fields, out) {
            self.stop(v.no_field())
        }
        self.done(v)
    }

    /// The value of a function without parameters, computed when it is first needed.
    #[inline]
    pub fn constant(&mut self, place: &'static OnceLock<Val>, f: fn(&mut Rt) -> Val) -> B<'static> {
        match place.get() {
            Some(v) => B::R(v),
            None => self.compute(place, f),
        }
    }
    /// If another thread does the same and is finished first, its value counts.
    #[inline(never)]
    fn compute(&mut self, place: &'static OnceLock<Val>, f: fn(&mut Rt) -> Val) -> B<'static> {
        let v = f(self);
        // Every thread may read it, until the end.
        v.freeze();
        let _ = place.set(v);
        self.lit(place)
    }
    /// A literal that needs memory.
    #[inline(always)]
    pub fn lit(&mut self, place: &'static OnceLock<Val>) -> B<'static> {
        match place.get() {
            Some(v) => B::R(v),
            None => self.stop(Trap::unreachable),
        }
    }
    pub fn set_constant(&mut self, place: &'static OnceLock<Val>, v: Val) -> Val {
        v.freeze();
        if place.set(v).is_err() {
            self.missing("a second value for a constant")
        }
        Val::UNIT
    }

    /// Apply a closure. Like `Entry`, this leaves nothing in `args` that has to be freed.
    #[inline(never)]
    pub fn apply(&mut self, f: Val, args: &mut [Val]) -> Val {
        match self.call(f, args) {
            Val::Held(id) => {
                let (kind, len, mut f) = take(&mut self.held);
                self.close_(kind, len, id, &mut f)
            }
            v => v,
        }
    }
    /// The same where the result is taken apart.
    #[inline(always)]
    pub fn apply_out<const N: usize>(&mut self, f: Val, args: &mut [Val]) -> Out<N> {
        let mut f_ = [const { Val::ERASED }; N];
        let (kind, len, id) = self.apply_out_(f, args, &mut f_);
        Out { kind, len, id, f: f_ }
    }
    #[inline(never)]
    fn apply_out_(&mut self, f: Val, args: &mut [Val], out: &mut [Val]) -> (u32, u32, u64) {
        match self.call(f, args) {
            Val::Held(id) => {
                for (i, x) in self.held.2.iter_mut().enumerate() {
                    let x = take(x);
                    match out.get_mut(i) {
                        Some(to) => *to = x,
                        None => x.done(),
                    }
                }
                (self.held.0, self.held.1, id)
            }
            v => self.out_(v, out),
        }
    }
    /// What a closure holds. If this was the only use of it, that is not shared any more.
    #[inline(always)]
    fn held_by(&mut self, mut c: Rc<Clo>, to: &mut [Val]) {
        if Rc::strong_count(&c) == 1 {
            if let Some(x) = Rc::get_mut(&mut c) {
                to.iter_mut().zip(x.args.slice_mut()).for_each(|(to, x)| *to = take(x));
                return keep(&mut self.empty.closures, c);
            }
        }
        to.iter_mut().zip(c.args.iter()).for_each(|(to, x)| *to = x.clone());
    }
    #[inline(always)]
    fn closure(&mut self, f: u32, n: usize, mut arg: impl FnMut(&mut Rt, usize) -> Val) -> Val {
        let mut c = self.empty.closures.pop().unwrap_or_default();
        match Rc::get_mut(&mut c) {
            Some(x) => {
                x.f = f;
                x.args.set(n, |i| arg(self, i))
            }
            None => self.stop(Trap::notClosure),
        }
        Val::Clo(c)
    }
    /// A new closure.
    #[inline(always)]
    pub fn pap<const N: usize>(&mut self, f: u32, args: [Val; N]) -> Val {
        self.pap_(f, &mut *ManuallyDrop::new(args))
    }
    #[inline(never)]
    fn pap_(&mut self, f: u32, args: &mut [Val]) -> Val {
        self.closure(f, args.len(), |_, i| take(&mut args[i]))
    }
    /// The result may be a `Val::Held`.
    fn call(&mut self, f: Val, args: &mut [Val]) -> Val {
        let Val::Clo(c) = f else { self.stop(Trap::notClosure) };
        let Some(&(arity, entry)) = self.shared.fns.get(c.f as usize) else { self.stop(Trap::unknownFn) };
        let (arity, have) = (arity as usize, c.args.len());
        if have == 0 && args.len() == arity {
            self.done(Val::Clo(c));
            return entry(self, args);
        }
        if have > arity {
            self.stop(Trap::arityMismatch)
        }
        let total = have + args.len();
        let f = c.f;
        if total < arity {
            return self.closure(f, total, |_, i| if i < have { c.args[i].clone() } else { take(&mut args[i - have]) });
        }
        let (now, later) = args.split_at_mut(arity - have);
        let v = if arity <= 8 {
            let mut all: ManuallyDrop<[Val; 8]> = Default::default();
            self.held_by(c, &mut all[..have]);
            for (x, y) in all[have..arity].iter_mut().zip(now) {
                // There was nothing.
                std::mem::forget(std::mem::replace(x, take(y)));
            }
            entry(self, &mut all[..arity])
        } else {
            let mut all = vec![Val::ERASED; have];
            self.held_by(c, &mut all);
            all.extend(now.iter_mut().map(take));
            entry(self, &mut all)
        };
        if later.is_empty() {
            v
        } else {
            self.call(v, later)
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
        if !Rc::is_local(&t) {
            v.share();
        }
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
    fn slot<'a>(&mut self, x: B<'a>) -> &'a Mutex<Option<Val>> {
        &self.reference(x).0
    }
    #[inline(always)]
    fn reference<'a>(&mut self, x: B<'a>) -> &'a Rc<Slot> {
        match x {
            B::R(Val::Ref(r)) => r,
            _ => self.stop(Trap::notRef),
        }
    }
    /// What is put into a reference that other threads can reach is shared.
    #[inline(always)]
    fn put<'a>(&mut self, x: B<'a>, y: &Val) -> &'a Mutex<Option<Val>> {
        let r = self.reference(x);
        if !Rc::is_local(r) {
            y.share()
        }
        &r.0
    }

    #[inline(always)]
    pub fn addr(&mut self, x: B<'_>) -> u64 {
        x.v().addr(self.ids())
    }
    #[inline]
    pub fn get_ref(&mut self, x: B<'_>) -> Val {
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
    pub fn take_ref(&mut self, x: B<'_>) -> Val {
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
    pub fn swap_ref(&mut self, x: B<'_>, y: Val) -> Val {
        let (slot, mut tries) = (self.put(x, &y), 0);
        loop {
            if let Some(v) = lock(slot).as_mut() {
                return std::mem::replace(v, y);
            }
            self.taken(&mut tries)
        }
    }
    #[inline]
    pub fn set_ref(&mut self, x: B<'_>, y: Val) -> Val {
        // What was there is dropped after the lock.
        let old = lock(self.put(x, &y)).replace(y);
        if let Some(v) = old {
            self.done(v)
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
            (Sys::AskFile, 1) => Val::Bytes(Rc::new(crate::ask_file(x.as_str()?))),
            (Sys::Persist, 1) => {
                x.freeze();
                x
            }
            (Sys::FindFunction, 2) => {
                let (table, index) = &self.shared.functions;
                // A function that the program does not have is the one that traps.
                crate::functions::found(table, &x, &y, |f| index.get(&(f as u32)).copied().unwrap_or(0), self.ids())?
            }
            (Sys::WriteFile, 3) => {
                lock(&self.shared.files).write(&x, &y, &z)?;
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
