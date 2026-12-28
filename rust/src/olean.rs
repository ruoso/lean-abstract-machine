//! Reads `.olean` and `.ir` files, as `LeanMachine/Olean.lean` does and with the same allocation
//! numbers. Each file is mapped into memory, read-only (`lean-machine-map`), and its objects are
//! used where they are: a value of a file is `Val::Mapped`, which says where the object is, and
//! reading it reads the file. Nothing is copied or made in advance. Programs that read the same
//! files share their memory, and what a program does not look at is never read. An object is
//! checked each time that it is read, so a damaged file stops the program at the first bad object
//! that it uses.
//!
//! The program relies on the files staying as they are while it runs. Each is looked at when it is
//! opened, and again before the program's outputs are kept (`check`): if one has changed, they are
//! removed. A file that gets shorter in the meantime ends the program with the signal `SIGBUS`.

use crate::big;
use crate::val::*;
use std::fs::File;
use std::os::unix::fs::MetadataExt;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

/// What says that a file is the same: where it is, its length and when it was changed.
#[derive(PartialEq)]
struct Stat([i64; 7]);

impl Stat {
    fn of(file: &File) -> std::io::Result<Stat> {
        let m = file.metadata()?;
        Ok(Stat([m.dev() as i64, m.ino() as i64, m.size() as i64, m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec()]))
    }
}

/// A file. It stays until the program ends, so what refers to it never has to be counted.
pub struct Region {
    path: String,
    /// Open from the start of the run, to look at it again at the end.
    file: Option<(File, Stat)>,
    /// The file, mapped into memory, or for tests made there. It stays until the program ends.
    bytes: &'static [u8],
    base: u64,
    /// Where the objects end.
    stop: usize,
    /// Whether large numbers are stored as GMP does.
    gmp: bool,
    root: u64,
    /// An object has this allocation number plus its place, in words.
    first: AtomicU64,
    /// The files before this one of the same module, to which it can refer.
    deps: Vec<&'static Region>,
    /// Its number in `REGIONS`, by which a value refers to its objects.
    index: u32,
}

thread_local! {
    /// The large numbers of files that fields refer to, as values, by file and place: a borrowed
    /// value of a file is one word, which has no room for them (`Region::get`). They are few.
    static BIGS: std::cell::RefCell<std::collections::HashMap<(u32, u32), &'static Val>> = Default::default();
}

/// A word of a file, as it is there: a reference to an object, or a natural number.
#[derive(Clone, Copy)]
pub enum Raw {
    M(&'static Region, u32),
    N(u64),
}

/// Every file kept, by number: a value of one of its objects is one word, with this number in it.
/// In blocks that are made when the first file of each is kept.
const BLOCK: usize = 1 << 12;
type Block = [OnceLock<&'static Region>; BLOCK];
static REGIONS: [OnceLock<Box<Block>>; 1 << 13] = [const { OnceLock::new() }; 1 << 13];
static NEXT: AtomicU32 = AtomicU32::new(0);

/// The file with this number, which a value has.
#[inline(always)]
pub fn region(i: u32) -> &'static Region {
    let i = i as usize;
    match REGIONS.get(i / BLOCK).and_then(OnceLock::get).and_then(|b| b[i % BLOCK].get()) {
        Some(r) => r,
        None => crate::fail("a value of a file that is not there"),
    }
}

/// All files that were opened, to look at again at the end.
static OPENED: Mutex<Vec<&'static Region>> = Mutex::new(vec![]);

/// What an object is, once checked. Byte arrays and strings are given as their bytes, the latter
/// without the zero at the end.
#[derive(Clone, Copy)]
pub enum Kind {
    Ctor { tag: u32, n: usize, data: &'static [u8] },
    Array(usize),
    Bytes(&'static [u8]),
    Str(&'static [u8]),
    Big,
}

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

/// Where the objects of a file are: the address of the first byte, and the end. `b` is the file.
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

/// `b` starts with the object at `p`, and `room` bytes are left for it.
#[inline(always)]
fn shape(b: &[u8], p: usize, room: usize) -> Result<Shape, String> {
    let header = word(b, 0)?;
    let (tag, other) = ((header >> 56) as u32, (header >> 48 & 0xff) as usize);
    if tag <= CTOR {
        let length = (header >> 32 & 0xffff) as usize;
        if length < 8 + 8 * other || length > room {
            return Err(format!("bad constructor at {p}"));
        }
        return Ok(Shape { tag, other, n: 0, length });
    }
    let n = word(b, 8)? as usize;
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
        Some(length) if length <= room => Ok(Shape { tag, other, n, length }),
        _ => Err(format!("bad object at {p}")),
    }
}

impl Region {
    /// A file, which may refer to the files before it.
    fn open(path: &str, deps: Vec<&'static Region>) -> Result<Region, String> {
        let file = File::open(path).map_err(|e| e.to_string())?;
        let stat = Stat::of(&file).map_err(|e| e.to_string())?;
        let size = stat.0[2] as usize;
        if size > u32::MAX as usize {
            return Err("the file is too large".into());
        }
        let map = map::Map::new(&file, size).map_err(|e| e.to_string())?;
        Region::new(path, Some((file, stat)), Box::leak(Box::new(map)).bytes(), deps)
    }

    fn new(path: &str, file: Option<(File, Stat)>, bytes: &'static [u8], deps: Vec<&'static Region>) -> Result<Region, String> {
        let b = bytes;
        let (base, stop) = bounds(b)?;
        let (gmp, root) = (b[6] & 1 == 1, word(b, 96)?);
        Ok(Region { path: path.into(), file, bytes, base, stop, gmp, root, first: AtomicU64::new(0), deps, index: 0 })
    }

    /// Kept until the program ends.
    fn keep(mut self) -> &'static Region {
        let i = NEXT.fetch_add(1, Relaxed);
        let Some(block) = REGIONS.get(i as usize / BLOCK) else { crate::fail("too many files") };
        self.index = i;
        let r: &'static Region = Box::leak(Box::new(self));
        let block = block.get_or_init(|| Box::new([const { OnceLock::new() }; BLOCK]));
        let _ = block[i as usize % BLOCK].set(r);
        OPENED.lock().unwrap_or_else(|e| e.into_inner()).push(r);
        r
    }

    #[inline(always)]
    pub fn index(&self) -> u32 {
        self.index
    }

    #[inline(always)]
    fn bytes(&self) -> &'static [u8] {
        self.bytes
    }

    /// If the file is bad, the program can't go on.
    #[cold]
    fn bad(&self, e: &str) -> ! {
        crate::fail(&format!("{}: {e}", self.path))
    }

    /// The object at `at`, checked. Constructors, strings and arrays are nearly all of them, and are
    /// checked here; the rest, and what is wrong, by `shape`.
    #[inline(always)]
    pub fn kind(&'static self, at: u32) -> Kind {
        let p = at as usize;
        let b = &self.bytes[..self.stop];
        let word = |i: usize| b.get(i..i + 8).map(|w| u64::from_le_bytes(w.try_into().unwrap_or_default()));
        if let Some(h) = word(p) {
            let (tag, n) = ((h >> 56) as u32, (h >> 48 & 0xff) as usize);
            if tag <= CTOR {
                let length = (h >> 32 & 0xffff) as usize;
                if let Some(data) = b.get(p + 8 + 8 * n..p + length) {
                    return Kind::Ctor { tag, n, data };
                }
            } else if tag == 249 {
                if let Some(s) = word(p + 8).filter(|n| *n > 0).and_then(|n| b.get(p + 32..(p + 31).checked_add(n as usize)?)) {
                    return Kind::Str(s);
                }
            } else if tag == 246 {
                if let Some(n) = word(p + 8).filter(|n| *n <= ((b.len() - p) / 8) as u64) {
                    if 24 + 8 * n as usize <= b.len() - p {
                        return Kind::Array(n as usize);
                    }
                }
            }
        }
        self.other_kind(at)
    }
    /// The same, as a call: for code that is copied into many places.
    #[inline(never)]
    pub fn kind_of(&'static self, at: u32) -> Kind {
        self.kind(at)
    }
    #[inline(never)]
    fn other_kind(&'static self, at: u32) -> Kind {
        let p = at as usize;
        let b = self.bytes().get(p..self.stop).unwrap_or(&[]);
        let Shape { tag, other, n, length } = shape(b, p, b.len()).unwrap_or_else(|e| self.bad(&e));
        match tag {
            0..=CTOR => Kind::Ctor { tag, n: other, data: &self.bytes()[p + 8 + 8 * other..p + length] },
            246 => Kind::Array(n),
            248 => Kind::Bytes(&self.bytes()[p + 24..p + length]),
            249 if n > 0 => Kind::Str(&self.bytes()[p + 32..p + length - 1]),
            249 => self.bad(&format!("bad string at {p}")),
            _ => Kind::Big,
        }
    }

    /// The tag and number of fields of the constructor at `at`, if it is one: read from its first
    /// word, without looking at the rest.
    #[inline(always)]
    pub fn ctor_head(&self, at: u32) -> Option<(u32, usize)> {
        let p = at as usize;
        let w = self.bytes[..self.stop].get(p..p + 8)?;
        let h = u64::from_le_bytes(w.try_into().unwrap_or_default());
        let tag = (h >> 56) as u32;
        (tag <= CTOR).then_some((tag, (h >> 48 & 0xff) as usize))
    }

    /// The scalars of the constructor at `at`, as its first word places them.
    #[inline(always)]
    pub fn ctor_data(&'static self, at: u32) -> Option<&'static [u8]> {
        let p = at as usize;
        let b = &self.bytes[..self.stop];
        let h = u64::from_le_bytes(b.get(p..p + 8)?.try_into().unwrap_or_default());
        let (tag, n, length) = ((h >> 56) as u32, (h >> 48 & 0xff) as usize, (h >> 32 & 0xffff) as usize);
        if tag > CTOR {
            return None;
        }
        b.get(p + 8 + 8 * n..p + length)
    }

    /// The allocation number of the object at `at`.
    #[inline]
    pub fn id(&self, at: u32) -> u64 {
        self.first.load(Relaxed) + at as u64 / 8
    }

    /// The value of the word at `off` in the object at `at`, which is a number or refers to an
    /// object before it, in this file or an earlier one. So no value can contain itself. The caller
    /// has checked that the object has this word.
    #[inline(always)]
    pub fn raw(&'static self, at: u32, off: usize) -> Raw {
        let i = at as usize + off;
        let w = match self.bytes.get(i..i + 8) {
            Some(w) => u64::from_le_bytes(w.try_into().unwrap_or_default()),
            None => self.bad("the file is too short"),
        };
        if w & 1 == 1 {
            return Raw::N(w >> 1);
        }
        // Mostly in this file.
        if let Some(a) = w.checked_sub(self.base).filter(|a| a % 8 == 0 && *a >= START as u64 && *a < at as u64) {
            return Raw::M(self, a as u32);
        }
        self.find(w, at as usize).unwrap_or_else(|| self.bad(&format!("reference to an unknown address {w}")))
    }
    /// The same as a borrowed value.
    #[inline(always)]
    pub fn get(&'static self, at: u32, off: usize) -> B<'static> {
        match self.raw(at, off) {
            Raw::N(n) => B::N(n),
            Raw::M(r, a) => r.at(a),
        }
    }
    /// The object at `at` as a borrowed value: itself, unless it is a large number.
    #[inline(always)]
    pub fn at(&'static self, at: u32) -> B<'static> {
        if self.bytes.get(at as usize + 7) == Some(&250) {
            return self.big_ref(at);
        }
        B::M(self, at)
    }
    #[cold]
    fn big_ref(&'static self, at: u32) -> B<'static> {
        let v: &'static Val = BIGS.with(|b| *b.borrow_mut().entry((self.index, at)).or_insert_with(|| Box::leak(Box::new(self.big(at)))));
        B::R(v)
    }

    /// The object at address `w`, which is before `p` if it is in this file.
    #[inline(never)]
    fn find(&'static self, w: u64, p: usize) -> Option<Raw> {
        let inside = |r: &Region, stop: usize| {
            let at = w.checked_sub(r.base)?;
            (at % 8 == 0 && at >= START as u64 && at < stop as u64).then_some(at as u32)
        };
        if let Some(at) = inside(self, p) {
            return Some(Raw::M(self, at));
        }
        self.deps.iter().find_map(|d| Some(Raw::M(d, inside(d, d.stop)?)))
    }

    /// The string at `at`, which has to be text.
    pub fn str(&'static self, b: &'static [u8]) -> &'static str {
        std::str::from_utf8(b).unwrap_or_else(|e| self.bad(&e.to_string()))
    }

    /// The value that stands for the object at `at`: itself, unless it is a number.
    #[inline]
    pub fn value(&'static self, at: u32) -> Val {
        match self.kind(at) {
            Kind::Big => self.big(at),
            _ => Val::Mapped(self, at),
        }
    }

    /// A number of more than 64 bits.
    #[cold]
    fn big(&'static self, at: u32) -> Val {
        if !self.gmp {
            self.bad("unsupported format of large numbers");
        }
        let b = &self.bytes()[at as usize..];
        let n = word(b, 8).unwrap_or_else(|e| self.bad(&e));
        let negative = ((n >> 32) as i32) < 0;
        let digits = ((n >> 32) as i32).unsigned_abs() as usize;
        let m = (0..digits).map(|i| word(b, 24 + 8 * i).unwrap_or_else(|e| self.bad(&e))).collect();
        let m = big::norm(m);
        // A small natural number is never stored like this, but an integer may be.
        if negative || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
            Val::big_int(negative, m)
        } else {
            Val::big_nat(m)
        }
    }

    /// A copy of the object at `at`, which can be changed: its fields still refer to the file.
    pub fn copy(&'static self, at: u32) -> Val {
        match self.kind(at) {
            Kind::Ctor { tag, n, data } => {
                let scalars = if data.is_empty() { Scalars::NONE } else { Scalars::of(data) };
                Val::ctor(Head::new(tag, self.id(at), scalars), n, |i| self.get(at, 8 + 8 * i).val())
            }
            Kind::Array(n) => Val::array((0..n).map(|i| self.get(at, 24 + 8 * i).val()).collect()),
            Kind::Bytes(b) => Val::Bytes(b.to_vec()),
            Kind::Str(b) => Val::str(self.str(b).to_string()),
            Kind::Big => self.big(at),
        }
    }
}

/// Whether the files are still those that the program read: their outputs are kept only then.
pub fn check() -> Result<(), String> {
    let opened = OPENED.lock().unwrap_or_else(|e| e.into_inner());
    for r in opened.iter() {
        if let Some((file, stat)) = &r.file {
            if Stat::of(file).ok().as_ref() != Some(stat) {
                return Err(format!("{}: changed while the program ran", r.path));
            }
        }
    }
    Ok(())
}

type Group = [(String, String)];

/// The files of one module, which refer to each other.
fn group(files: &Group) -> Result<Vec<&'static Region>, String> {
    let mut deps: Vec<&'static Region> = vec![];
    for (path, _) in files {
        deps.push(Region::open(path, deps.clone()).map_err(|e| format!("{path}: {e}"))?.keep());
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

/// The value of a file's root.
fn root(r: &'static Region) -> Result<Val, String> {
    if r.root & 1 == 1 {
        return Ok(Val::Nat(r.root >> 1));
    }
    let at = r.find(r.root, r.stop).ok_or_else(|| format!("reference to an unknown address {}", r.root))?;
    Ok(match at {
        Raw::M(r, a) => r.value(a),
        Raw::N(n) => Val::Nat(n),
    })
}

/// All files, as the array that the program expects. `ids` is the last allocation number in use.
/// Each file takes as many as it has words.
pub fn files(groups: &[Vec<(String, String)>], ids: &mut u64, threads: usize) -> Result<Vec<Val>, String> {
    #[cfg(feature = "threads")]
    let opened = each(threads.min(8), groups.len(), |i| group(&groups[i]))?;
    #[cfg(not(feature = "threads"))]
    let opened = {
        let _ = threads;
        groups.iter().map(|g| group(g)).collect::<Vec<_>>()
    };
    let opened = opened.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut out = vec![];
    for (files, regions) in groups.iter().zip(opened) {
        for ((path, name), r) in files.iter().zip(regions) {
            let size = r.bytes().len();
            r.first.store(*ids, Relaxed);
            *ids += size.div_ceil(8) as u64;
            let root = root(r).map_err(|e| format!("{path}: {e}"))?;
            out.push(Val::plain(0, vec![Val::str(name.clone()), Val::Nat(size as u64), root]));
        }
    }
    Ok(out)
}

/// A file with `v` in it, as Lean writes them, if all of it can be. Its objects get allocation numbers
/// from 2^40 on that no other file has. This is for tests: of this module, and of the operations
/// with values of files (`lean-machine-interp --prims`).
pub fn written(v: &Val) -> Option<Val> {
    static NEXT: AtomicU64 = AtomicU64::new(1 << 40);
    // A word is not an object of a file.
    if v.is_flat() && !matches!(v.v(), V::Mapped(..)) {
        return None;
    }
    let mut b = vec![0; START];
    b[..5].copy_from_slice(b"olean");
    b[5] = 4;
    b[6] = 1;
    let base = 1 << 32;
    let top = write(&mut b, base, v, &mut Default::default())?;
    let n = b.len() as u64 - 96;
    b[80..88].copy_from_slice(&base.to_le_bytes());
    b[88..96].copy_from_slice(&n.to_le_bytes());
    b[96..104].copy_from_slice(&top.to_le_bytes());
    let r = Region::new("(written)", None, Box::leak(b.into_boxed_slice()), vec![]).ok()?.keep();
    r.first.store(NEXT.fetch_add(r.bytes().len() as u64 / 8 + 1, Relaxed), Relaxed);
    root(r).ok()
}

/// Write `v` and what it refers to, and give the word that refers to it. A constructor with an
/// allocation number is written once: `seen` has where.
fn write(b: &mut Vec<u8>, base: u64, v: &Val, seen: &mut std::collections::HashMap<u64, u64>) -> Option<u64> {
    let boxed = |n: u64| (n < 1 << 63).then_some(2 * n + 1);
    let object = |b: &mut Vec<u8>, header: u64, words: &[u64], bytes: &[u8]| {
        let at = b.len() as u64;
        b.extend_from_slice(&header.to_le_bytes());
        words.iter().for_each(|w| b.extend_from_slice(&w.to_le_bytes()));
        b.extend_from_slice(bytes);
        b.resize(b.len().next_multiple_of(8), 0);
        base + at
    };
    let digits = |b: &mut Vec<u8>, neg: bool, d: &[u64]| {
        let size = if neg { -(d.len() as i32) } else { d.len() as i32 };
        let words: Vec<u64> = [(size as u32 as u64) << 32 | d.len() as u64, 0].into_iter().chain(d.iter().copied()).collect();
        object(b, 250 << 56, &words, &[])
    };
    match v.v() {
        V::Nat(n) | V::Enum(n) => boxed(n),
        V::BigNat(d) => Some(digits(b, false, d)),
        V::BigInt(x) => Some(digits(b, x.0, &x.1)),
        V::Str(s) => {
            let mut bytes = s.as_bytes().to_vec();
            bytes.push(0);
            let n = bytes.len() as u64;
            Some(object(b, 249 << 56, &[n, n, s.chars().count() as u64], &bytes))
        }
        V::Bytes(xs) => Some(object(b, 248 << 56 | 1 << 48, &[xs.len() as u64, xs.len() as u64], xs)),
        V::Array(xs) => {
            let words = xs.iter().map(|x| write(b, base, x, seen)).collect::<Option<Vec<_>>>()?;
            let n = words.len() as u64;
            Some(object(b, 246 << 56, &[[n, n].as_slice(), &words].concat(), &[]))
        }
        V::Mapped(..) => write(b, base, &v.view(), seen),
        _ => {
            let c = v.as_ctor()?;
            if let Some(w) = seen.get(&c.id()).filter(|_| c.id() != 0) {
                return Some(*w);
            }
            let words = (0..c.len()).map(|i| write(b, base, &c.get(i)?.val(), seen)).collect::<Option<Vec<_>>>()?;
            let length = 8 + 8 * words.len() + c.data().len();
            (c.tag() <= CTOR && words.len() < 256 && length < 1 << 16).then_some(())?;
            let header = (c.tag() as u64) << 56 | (words.len() as u64) << 48 | (length as u64) << 32;
            let w = object(b, header, &words, c.data());
            seen.insert(c.id(), w);
            Some(w)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The start of a compiled file: its kind, its version, where its objects start in memory and
    /// how many bytes they take, and where its root is.
    fn header(version: u8, base: u64, objects: u64) -> Vec<u8> {
        let mut b = vec![0; START];
        b[..5].copy_from_slice(b"olean");
        b[5] = version;
        b[80..88].copy_from_slice(&base.to_le_bytes());
        b[88..96].copy_from_slice(&objects.to_le_bytes());
        b
    }

    #[test]
    fn headers() {
        let mut h = header(4, 0x1000, 50);
        h.resize(200, 0);
        assert_eq!(bounds(&h), Ok((0x1000, 146)));
        assert_eq!(bounds(&h[..146]), Ok((0x1000, 146)));
        assert_eq!(bounds(&h[..145]), Err("the file is too short".into()));
        assert_eq!(bounds(&h[..START - 1]), Err("not a compiled Lean file".into()));
        let mut other = h.clone();
        other[..5].copy_from_slice(b"oleon");
        assert_eq!(bounds(&other), Err("not a compiled Lean file".into()));
        assert_eq!(bounds(&header(3, 0, 0)), Err("unsupported file version 3".into()));
        // A length that overflows.
        assert!(bounds(&header(4, 0, u64::MAX)).is_err());
    }

    /// An object: its header word, then the word after it.
    fn object(tag: u64, other: u64, length: u64, n: u64) -> Vec<u8> {
        let mut b = (tag << 56 | other << 48 | length << 32).to_le_bytes().to_vec();
        b.extend_from_slice(&n.to_le_bytes());
        b
    }

    #[test]
    fn constructors() {
        // Two fields and 8 bytes of scalars: 8 + 16 + 8.
        let s = shape(&object(3, 2, 32, 0), 0, 32).unwrap();
        assert_eq!((s.tag, s.other, s.length), (3, 2, 32));
        assert!(shape(&object(3, 2, 16, 0), 0, 100).is_err(), "shorter than its fields");
        assert!(shape(&object(3, 2, 32, 0), 0, 31).is_err(), "longer than the file");
        assert!(shape(&object(CTOR as u64, 0, 8, 0), 0, 8).is_ok());
    }

    #[test]
    fn arrays_strings_and_numbers() {
        // An array of 3 objects, a byte array of 5, a string of 6 bytes, a number of 2 digits.
        assert_eq!(shape(&object(246, 0, 0, 3), 0, 100).unwrap().length, 48);
        assert_eq!(shape(&object(248, 1, 0, 5), 0, 100).unwrap().length, 29);
        assert_eq!(shape(&object(249, 0, 0, 6), 0, 100).unwrap().length, 38);
        assert_eq!(shape(&object(250, 0, 0, 2 << 32), 0, 100).unwrap().length, 40);
        // A negative one has a negative count of digits.
        assert_eq!(shape(&object(250, 0, 0, (-2i32 as u32 as u64) << 32), 0, 100).unwrap().length, 40);
        assert!(shape(&object(246, 0, 0, 3), 0, 47).is_err());
        assert!(shape(&object(246, 0, 0, u64::MAX), 0, usize::MAX).is_err(), "a count that overflows");
    }

    #[test]
    fn what_is_not_plain_data_is_refused() {
        assert!(shape(&object(248, 8, 0, 1), 0, 100).is_err(), "floating-point arrays");
        for tag in [244, 245, 247, 251, 252, 253, 254, 255] {
            let e = shape(&object(tag, 0, 0, 0), 0, 100).err().unwrap();
            assert!(e.contains("not plain data"), "{tag}: {e}");
        }
    }

    #[test]
    fn files_that_are_not_there_or_not_compiled() {
        let mut ids = 0;
        let missing = vec![vec![("/nonexistent/X.olean".to_string(), "lib/X.olean".to_string())]];
        let e = files(&missing, &mut ids, 1).err().unwrap();
        assert!(e.starts_with("/nonexistent/X.olean: "), "{e}");
        let path = std::env::temp_dir().join(format!("lean-machine-test-{}.olean", std::process::id()));
        std::fs::write(&path, b"#!/bin/sh\nnot a compiled file, but long enough to have a header at all, which is 104 bytes or more\n").unwrap();
        let p = path.to_string_lossy().into_owned();
        let e = files(&[vec![(p.clone(), "lib/X.olean".to_string())]], &mut ids, 1).err().unwrap();
        assert!(e.contains("not a compiled Lean file"), "{e}");
        std::fs::remove_file(&path).unwrap();
    }

    fn sample() -> Val {
        let name = Val::ctor(Head::new(1, 0, Scalars::of(&7u64.to_le_bytes())), 2, |i| {
            if i == 0 { Val::Nat(0) } else { Val::str("héllo".into()) }
        });
        let big = Val::big_nat(vec![1, 2, 3]);
        let neg = Val::big_int(true, vec![5, 6]);
        Val::plain(3, vec![name, Val::array(vec![Val::Nat(4), big, neg]), Val::Bytes(vec![9, 8, 7]), Val::Enum(2)])
    }

    #[test]
    fn values_are_read_where_they_are() {
        let v = written(&sample()).unwrap();
        let V::Mapped(r, at) = v.v() else { panic!("not in the file") };
        let c = v.as_ctor().unwrap();
        assert_eq!((c.tag(), c.len(), c.id()), (3, 4, r.id(at)));
        let name = c.get(0).unwrap();
        let n = name.as_ctor().unwrap();
        assert_eq!((n.tag(), n.data()), (1, &7u64.to_le_bytes()[..]));
        assert_eq!(name.field(1).unwrap().as_str(), Ok("héllo"));
        assert_eq!(name.field(0).unwrap().small_nat(), Ok(Some(0)));
        let xs = c.get(1).unwrap().val();
        let xs = xs.as_array().unwrap();
        assert_eq!(xs.len(), 3);
        assert_eq!(xs.get(0).unwrap().val().small_nat(), Ok(Some(4)));
        let mut s = [0];
        assert_eq!(xs.get(1).unwrap().val().nat_digits(&mut s).unwrap(), &[1, 2, 3]);
        assert!(matches!(xs.get(2).unwrap().val().v(), V::BigInt(x) if x.0 && x.1 == vec![5, 6]));
        assert_eq!(c.get(2).unwrap().val().as_bytes().unwrap(), &[9, 8, 7]);
        assert_eq!(c.get(3).unwrap().val().small_nat(), Ok(Some(2)));
        // The same object is the same each time.
        let (a, b) = (c.get(0).unwrap().val(), v.field(0).unwrap());
        assert_eq!(a.addr(&mut 0), b.addr(&mut 0));
    }

    #[test]
    fn values_of_files_can_be_changed() {
        let mut v = written(&sample()).unwrap();
        v.set_field(3, Val::Nat(5)).unwrap();
        assert!(!matches!(v.v(), V::Mapped(..)));
        assert_eq!(v.field(3).unwrap().small_nat(), Ok(Some(5)));
        // The rest is still in the file.
        assert!(matches!(v.field(0).unwrap().v(), V::Mapped(..)));
        let mut s = v.field(0).unwrap().field(1).unwrap();
        s.str_mut().unwrap().push('!');
        assert_eq!(s.as_str(), Ok("héllo!"));
    }
}
