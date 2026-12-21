//! Reads `.olean` and `.ir` files, as `LeanMachine/Olean.lean` does and with the same allocation
//! numbers. A file is checked in full when it is read, but its objects become values only when the
//! program first looks at them: a file that imports all of Lean has tens of millions of objects,
//! and only some of them are used. Until then, a constructor or an array is a `Lazy` value, which
//! stands for an object at a place in the file.

use crate::big;
use crate::val::*;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

/// A file, with what it needs to make the values of its objects.
pub struct Region {
    base: u64,
    /// The length of the file.
    pub size: usize,
    /// Where the objects end.
    stop: usize,
    bytes: Vec<u8>,
    /// For each word, whether an object starts there, and whether it is a constructor, which has an
    /// allocation number.
    starts: Vec<u64>,
    ctors: Vec<u64>,
    /// How many constructors there are before each 64 words.
    before: Vec<u32>,
    /// The words up to the last object that starts. No address refers to those after them.
    words: usize,
    /// The allocation number before that of the first constructor.
    first: AtomicU64,
    /// The files before this one of the same module, to which it can refer.
    deps: Vec<Rc<Region>>,
    /// The value of each object that has been asked for, so that shared objects stay so.
    made: Vec<Mutex<HashMap<u32, Val, BuildHasherDefault<Places>>>>,
}

/// An object of a file, made when it is first needed.
pub struct Lazy {
    region: Rc<Region>,
    at: u32,
    value: OnceLock<Val>,
}

impl Lazy {
    /// The value, which is never itself lazy.
    #[inline]
    pub fn get(&self) -> &Val {
        self.value.get_or_init(|| self.region.make(&self.region, self.at as usize))
    }
}

/// Places in a file are distinct numbers, so they need no better hash than this.
#[derive(Default)]
pub struct Places(u64);
impl Hasher for Places {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, b: &[u8]) {
        self.0 = b.iter().fold(self.0, |h, x| (h ^ *x as u64).wrapping_mul(0x100_0000_01b3));
    }
    fn write_u32(&mut self, n: u32) {
        self.0 = (n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 16;
    }
}

/// Objects that several threads ask for are made one at a time in each of these.
const SHARDS: usize = 64;

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

fn unknown(w: u64) -> String {
    format!("reference to an unknown address {w}")
}

/// Where the objects of a file are: the address of the first byte, and the end.
fn bounds(b: &[u8]) -> Result<(u64, usize), String> {
    if b.len() < START || !b.starts_with(b"olean") {
        return Err("not a compiled Lean file".into());
    }
    if b[5] != 4 {
        return Err(format!("unsupported file version {}", b[5]));
    }
    let stop = (word(b, 88)? as usize).checked_add(96).filter(|stop| *stop <= b.len());
    Ok((word(b, 80)?, stop.ok_or("the file is too short")?))
}

/// What an object says about itself.
struct Shape {
    tag: u32,
    /// The number of fields of a constructor.
    other: usize,
    /// How many elements others have.
    n: usize,
    length: usize,
}

const CTOR: u32 = 243;

#[inline(always)]
fn shape(b: &[u8], p: usize, stop: usize) -> Result<Shape, String> {
    let header = word(b, p)?;
    let (tag, other) = ((header >> 56) as u32, (header >> 48 & 0xff) as usize);
    if tag <= CTOR {
        let length = (header >> 32 & 0xffff) as usize;
        if length < 8 + 8 * other || p + length > stop {
            return Err(format!("bad constructor at {p}"));
        }
        return Ok(Shape { tag, other, n: 0, length });
    }
    let n = word(b, p + 8)? as usize;
    let length = match tag {
        246 => n.checked_mul(8).and_then(|n| n.checked_add(24)),
        248 if other != 1 => return Err("arrays of floating-point numbers are not supported".into()),
        248 => n.checked_add(24),
        249 => n.checked_add(32),
        // The sign is that of the number of 64-bit digits.
        250 => Some(24 + 8 * ((n as u64 >> 32) as i32).unsigned_abs() as usize),
        _ => return Err(format!("an object of kind {tag}, which is not plain data")),
    };
    match length {
        Some(length) if length <= stop - p => Ok(Shape { tag, other, n, length }),
        _ => Err(format!("bad object at {p}")),
    }
}

fn bit(bits: &[u64], i: usize) -> bool {
    bits.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
}

/// What an address refers to: an object, in this file or one before it, at a place. Only a bad file
/// refers to a place where no object starts, and that has no value.
enum Target {
    /// The file, as a position in `deps`, or `None` for this one.
    Object(Option<usize>, usize),
    Erased,
}

impl Region {
    /// Read a file, which may refer to the files before it, and check all of it.
    pub fn read(bytes: Vec<u8>, deps: Vec<Rc<Region>>) -> Result<Region, String> {
        let (base, stop) = bounds(&bytes)?;
        if stop > u32::MAX as usize {
            return Err("the file is too large".into());
        }
        let n = stop / 8 / 64 + 1;
        let mut r = Region {
            base,
            size: bytes.len(),
            stop,
            bytes: vec![],
            starts: vec![0; n],
            ctors: vec![0; n],
            before: vec![],
            words: 0,
            first: AtomicU64::new(0),
            deps,
            made: (0..SHARDS).map(|_| Mutex::new(HashMap::default())).collect(),
        };
        let b = &bytes;
        let mut last = 0;
        let mut p = START;
        while p < stop {
            // Objects refer only to those before them.
            r.words = p / 8;
            let Shape { tag, other, n, length } = shape(b, p, stop)?;
            let check = |at: usize| match word(b, at).unwrap_or(0) {
                w if w & 1 == 1 => Ok(()),
                w => r.target(w).map(|_| ()).ok_or_else(|| unknown(w)),
            };
            match tag {
                0..=CTOR => (0..other).try_for_each(|i| check(p + 8 + 8 * i))?,
                246 => (0..n).try_for_each(|i| check(p + 24 + 8 * i))?,
                248 => {}
                249 => {
                    if n == 0 {
                        return Err(format!("bad string at {p}"));
                    }
                    std::str::from_utf8(&b[p + 32..p + length - 1]).map_err(|e| e.to_string())?;
                }
                _ => {
                    if b[6] & 1 == 0 {
                        return Err("unsupported format of large numbers".into());
                    }
                }
            }
            r.starts[p / 8 / 64] |= 1 << (p / 8 % 64);
            if tag <= CTOR {
                r.ctors[p / 8 / 64] |= 1 << (p / 8 % 64);
            }
            last = p / 8 + 1;
            p += length.div_ceil(8) * 8;
        }
        r.words = last;
        let mut count = 0;
        r.before = r.ctors.iter().map(|w| { let before = count; count += w.count_ones(); before }).collect();
        r.bytes = bytes;
        let w = word(&r.bytes, 96)?;
        if w & 1 == 0 && r.target(w).is_none() {
            return Err(unknown(w));
        }
        Ok(r)
    }

    /// How many constructors this file has.
    pub fn constructors(&self) -> u64 {
        let last = self.before.len() - 1;
        self.before[last] as u64 + self.ctors[last].count_ones() as u64
    }

    /// What `load` in `Olean.lean` finds at an address.
    fn target(&self, w: u64) -> Option<Target> {
        let find = |r: &Region, which: Option<usize>| -> Option<Target> {
            let i = (w.checked_sub(r.base)? / 8) as usize;
            if i >= r.words {
                return None;
            }
            Some(if bit(&r.starts, i) { Target::Object(which, i * 8) } else { Target::Erased })
        };
        find(self, None).or_else(|| {
            let mut deps = self.deps.iter().enumerate();
            deps.find_map(|(k, d)| if w < d.base + d.size as u64 { find(d, Some(k)) } else { None })
        })
    }

    /// The allocation number of the constructor at `p`.
    fn id(&self, p: usize) -> u64 {
        let i = p / 8;
        let below = self.ctors[i / 64] & ((1u64 << (i % 64)) - 1);
        self.first.load(Relaxed) + self.before[i / 64] as u64 + below.count_ones() as u64 + 1
    }

    /// The value of a word of the file. `this` is this region.
    fn value(&self, this: &Rc<Region>, w: u64) -> Val {
        if w & 1 == 1 {
            return Val::Nat(w >> 1);
        }
        match self.target(w) {
            Some(Target::Object(None, p)) => self.object(this, p),
            Some(Target::Object(Some(k), p)) => self.deps[k].object(&self.deps[k], p),
            // The file was checked.
            _ => Val::ERASED,
        }
    }

    /// The value of the object at `p`. Constructors with fields, and arrays, are made when they are
    /// first needed, and only once. Other objects are made now.
    fn object(&self, this: &Rc<Region>, p: usize) -> Val {
        let header = word(&self.bytes, p).unwrap_or(0);
        let (tag, other) = ((header >> 56) as u32, header >> 48 & 0xff);
        let later = if tag <= CTOR { other > 0 } else { tag == 246 && word(&self.bytes, p + 8).unwrap_or(0) > 0 };
        if !later {
            return self.make(this, p);
        }
        let mut made = self.made[p / 8 % SHARDS].lock().unwrap_or_else(|e| e.into_inner());
        let v = made.entry(p as u32).or_insert_with(|| {
            Val::Lazy(Rc::new(Lazy { region: this.clone(), at: p as u32, value: OnceLock::new() }))
        });
        // What is made already needs no detour.
        match &*v {
            Val::Lazy(l) => match l.value.get() {
                Some(made) => made.clone(),
                None => v.clone(),
            },
            v => v.clone(),
        }
    }

    /// Make the object at `p`, whose fields are values of their own.
    fn make(&self, this: &Rc<Region>, p: usize) -> Val {
        let b = &self.bytes;
        // The file was checked.
        let Ok(Shape { tag, other, n, length }) = shape(b, p, self.stop) else { return Val::ERASED };
        let get = |i: usize| self.value(this, word(b, i).unwrap_or(0));
        match tag {
            0..=CTOR => {
                let scalars = &b[p + 8 + 8 * other..p + length];
                let scalars = if scalars.is_empty() { Scalars::NONE } else { Scalars::of(scalars) };
                Val::ctor(Head::new(tag, self.id(p), scalars), other, |i| get(p + 8 + 8 * i))
            }
            246 => Val::array((0..n).map(|i| get(p + 24 + 8 * i)).collect()),
            248 => Val::Bytes(Rc::new(b[p + 24..p + length].to_vec())),
            249 => Val::str(String::from_utf8_lossy(&b[p + 32..p + length - 1]).into_owned()),
            _ => {
                let negative = ((n as u64 >> 32) as i32) < 0;
                let m = big::norm((p + 24..p + length).step_by(8).map(|i| word(b, i).unwrap_or(0)).collect());
                // A small natural number is never stored like this, but an integer may be.
                if negative || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
                    Val::big_int(negative, m)
                } else {
                    Val::big_nat(m)
                }
            }
        }
    }

    /// The value of the root.
    fn root(this: &Rc<Region>) -> Val {
        this.value(this, word(&this.bytes, 96).unwrap_or(0))
    }
}

type Group = [(String, String)];

/// The files of one module, which refer to each other, read and checked.
fn group(files: &Group) -> Result<Vec<Rc<Region>>, String> {
    let mut deps: Vec<Rc<Region>> = vec![];
    for (path, _) in files {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        deps.push(Rc::new(Region::read(bytes, deps.clone()).map_err(|e| format!("{path}: {e}"))?));
    }
    Ok(deps)
}

/// `f` of each number below `n`, on several threads.
#[cfg(feature = "threads")]
fn each<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Result<Vec<T>, String> {
    use std::sync::atomic::AtomicUsize;
    let next = AtomicUsize::new(0);
    let work = || std::iter::from_fn(|| Some(next.fetch_add(1, Relaxed)).filter(|i| *i < n)).map(|i| (i, f(i))).collect::<Vec<_>>();
    let mut all = std::thread::scope(|s| {
        let start = |_| std::thread::Builder::new().spawn_scoped(s, work).map_err(|e| e.to_string());
        let running = (0..threads.min(n)).map(start).collect::<Result<Vec<_>, _>>()?;
        let mut all = Vec::with_capacity(n);
        for t in running {
            all.extend(t.join().map_err(|_| "a thread that reads files failed")?)
        }
        Ok::<_, String>(all)
    })?;
    all.sort_by_key(|(i, _)| *i);
    Ok(all.into_iter().map(|(_, x)| x).collect())
}

/// All files, as the array that the program expects. `ids` is the last allocation number in use.
/// The constructors of each file have the next numbers, in order, as if they were all made now.
pub fn files(groups: &[Vec<(String, String)>], ids: &mut u64, threads: usize) -> Result<Vec<Val>, String> {
    #[cfg(feature = "threads")]
    let read = each(threads, groups.len(), |i| group(&groups[i]))?;
    #[cfg(not(feature = "threads"))]
    let read = {
        let _ = threads;
        groups.iter().map(|g| group(g)).collect::<Vec<_>>()
    };
    let mut out = vec![];
    for (files, regions) in groups.iter().zip(read) {
        for ((_, name), r) in files.iter().zip(regions?) {
            r.first.store(*ids, Relaxed);
            *ids += r.constructors();
            out.push(Val::plain(0, vec![Val::str(name.clone()), Val::Nat(r.size as u64), Region::root(&r)]));
        }
    }
    Ok(out)
}
