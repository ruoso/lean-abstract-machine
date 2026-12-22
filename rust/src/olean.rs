//! Reads `.olean` and `.ir` files, as `LeanMachine/Olean.lean` does and with the same allocation
//! numbers, but only the parts that are used. A file that imports all of Lean uses about one in
//! twenty of the objects in the files, which are 2 GB. Until the program looks at an object, it is
//! a `Lazy` value, which only says where the object is. Then the block of the file with the object
//! is read, and the object is checked.

use crate::big;
use crate::val::*;
use std::collections::HashMap;
use std::fs::File;
use std::hash::{BuildHasherDefault, Hasher};
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::time::SystemTime;

/// How much of a file is read at a time. The objects that are used are far apart.
const BLOCK: usize = 4096;

/// A file, and what has been read of it.
pub struct Region {
    path: String,
    /// Open from the start of the run.
    file: File,
    /// When the file was last changed, to notice if it is while the program runs.
    changed: Option<SystemTime>,
    base: u64,
    /// The length of the file.
    pub size: usize,
    /// Where the objects end.
    stop: usize,
    /// Whether large numbers are stored as GMP does.
    gmp: bool,
    root: u64,
    /// An object has this allocation number plus its place, in words.
    first: AtomicU64,
    /// The files before this one of the same module, to which it can refer.
    deps: Vec<Rc<Region>>,
    blocks: Mutex<HashMap<u32, Box<[u8]>, BuildHasherDefault<Places>>>,
    /// The value of each object that something refers to, so that shared objects stay so.
    made: Vec<Mutex<HashMap<u32, Val, BuildHasherDefault<Places>>>>,
}

/// An object of a file, made when it is first needed.
pub struct Lazy {
    /// Where it is. A value that is lazy only for a test has no place.
    place: Option<(Rc<Region>, u32)>,
    value: OnceLock<Val>,
}

impl Lazy {
    /// The value, which is never itself lazy.
    #[inline]
    pub fn get(&self) -> &Val {
        self.value.get_or_init(|| match &self.place {
            Some((r, at)) => r.make(r, *at as usize),
            None => Val::ERASED,
        })
    }
    /// Stands for a value that there is already.
    pub fn of(v: Val) -> Lazy {
        Lazy { place: None, value: OnceLock::from(v) }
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
        self.0 = (n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(32);
    }
}

/// Threads that ask for objects wait for each other only if the places are in the same one of these.
const SHARDS: usize = 16;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

fn unknown(w: u64) -> String {
    format!("reference to an unknown address {w}")
}

/// Where the objects of a file are: the address of the first byte, and the end. `b` is the start of
/// the file, which has `size` bytes.
fn bounds(b: &[u8], size: usize) -> Result<(u64, usize), String> {
    if b.len() < START || !b.starts_with(b"olean") {
        return Err("not a compiled Lean file".into());
    }
    if b[5] != 4 {
        return Err(format!("unsupported file version {}", b[5]));
    }
    let stop = (word(b, 88)? as usize).checked_add(96).filter(|stop| *stop <= size);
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
    /// A file, which may refer to the files before it. This only reads its first block.
    fn open(path: &str, deps: Vec<Rc<Region>>) -> Result<Region, String> {
        let file = File::open(path).map_err(|e| e.to_string())?;
        let about = file.metadata().map_err(|e| e.to_string())?;
        let size = about.len() as usize;
        let mut b = vec![0; size.min(BLOCK)];
        file.read_exact_at(&mut b, 0).map_err(|e| e.to_string())?;
        let (base, stop) = bounds(&b, size)?;
        if size > u32::MAX as usize {
            return Err("the file is too large".into());
        }
        Ok(Region {
            path: path.into(),
            file,
            changed: about.modified().ok(),
            base,
            size,
            stop,
            gmp: b[6] & 1 == 1,
            root: word(&b, 96)?,
            first: AtomicU64::new(0),
            deps,
            blocks: Mutex::new(HashMap::from_iter([(0, b.into_boxed_slice())])),
            made: (0..SHARDS).map(|_| Mutex::new(HashMap::default())).collect(),
        })
    }

    /// Read from the file, which stays open from the start, so that nothing is opened later.
    fn read(&self, to: &mut [u8], at: usize) -> Result<(), String> {
        let file = &self.file;
        let about = file.metadata().map_err(|e| e.to_string())?;
        if about.len() != self.size as u64 || about.modified().ok() != self.changed {
            return Err("changed while the program ran".into());
        }
        file.read_exact_at(to, at as u64).map_err(|e| e.to_string())
    }

    /// Copy what is at `at`, and keep the blocks for the objects near it.
    fn copy(&self, to: &mut [u8], at: usize) -> Result<(), String> {
        if to.len() > 16 * BLOCK {
            return self.read(to, at);
        }
        let mut blocks = lock(&self.blocks);
        let mut done = 0;
        while done < to.len() {
            let (k, from) = ((at + done) / BLOCK, (at + done) % BLOCK);
            let block = match blocks.entry(k as u32) {
                std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::hash_map::Entry::Vacant(e) => {
                    let mut b = vec![0; BLOCK.min(self.size - k * BLOCK)];
                    self.read(&mut b, k * BLOCK)?;
                    e.insert(b.into_boxed_slice())
                }
            };
            let n = (to.len() - done).min(block.len() - from);
            to[done..done + n].copy_from_slice(&block[from..from + n]);
            done += n;
        }
        Ok(())
    }

    /// The value of a word of an object at `p`. `this` is this region. An object refers only to those
    /// before it, in this file or an earlier one, so no value can contain itself.
    fn value(&self, this: &Rc<Region>, w: u64, p: usize) -> Result<Val, String> {
        if w & 1 == 1 {
            return Ok(Val::Nat(w >> 1));
        }
        let find = |r: &Region, stop: usize| {
            let at = w.checked_sub(r.base)?;
            (at % 8 == 0 && at >= START as u64 && at < stop as u64).then_some(at as u32)
        };
        if let Some(at) = find(self, p) {
            return Ok(self.object(this, at));
        }
        let mut deps = self.deps.iter();
        deps.find_map(|d| Some(d.object(d, find(d, d.stop)?))).ok_or_else(|| unknown(w))
    }

    /// The value of the object at a place, which is made only when it is needed, and once.
    fn object(&self, this: &Rc<Region>, at: u32) -> Val {
        let mut made = lock(&self.made[at as usize / 8 % SHARDS]);
        let v = made
            .entry(at)
            .or_insert_with(|| Val::Lazy(Rc::new(Lazy { place: Some((this.clone(), at)), value: OnceLock::new() })));
        // What is made already needs no detour.
        match &*v {
            Val::Lazy(l) => l.value.get().unwrap_or(v).clone(),
            v => v.clone(),
        }
    }

    /// Make the object at `p`. If the file is bad, the program can't go on.
    fn make(&self, this: &Rc<Region>, p: usize) -> Val {
        self.try_make(this, p).unwrap_or_else(|e| crate::fail(&format!("{}: {e}", self.path)))
    }

    fn try_make(&self, this: &Rc<Region>, p: usize) -> Result<Val, String> {
        let room = self.stop - p;
        // Most objects are small.
        let mut few = [0; 128];
        let few = &mut few[..room.min(128)];
        self.copy(few, p)?;
        let Shape { tag, other, n, length } = shape(few, p, room)?;
        let mut many = vec![];
        let b: &[u8] = if length <= few.len() {
            &few[..length]
        } else {
            many.resize(length, 0);
            self.copy(&mut many, p)?;
            &many
        };
        let mut bad = None;
        let mut get = |i: usize| {
            word(b, i).and_then(|w| self.value(this, w, p)).unwrap_or_else(|e| {
                bad.get_or_insert(e);
                Val::ERASED
            })
        };
        let v = match tag {
            0..=CTOR => {
                let scalars = &b[8 + 8 * other..];
                let scalars = if scalars.is_empty() { Scalars::NONE } else { Scalars::of(scalars) };
                let id = self.first.load(Relaxed) + p as u64 / 8;
                Val::ctor(Head::new(tag, id, scalars), other, |i| get(8 + 8 * i))
            }
            246 => Val::array((0..n).map(|i| get(24 + 8 * i)).collect()),
            248 => Val::Bytes(Rc::new(b[24..].to_vec())),
            249 => {
                if n == 0 {
                    return Err(format!("bad string at {p}"));
                }
                Val::str(std::str::from_utf8(&b[32..length - 1]).map_err(|e| e.to_string())?.to_string())
            }
            _ => {
                if !self.gmp {
                    return Err("unsupported format of large numbers".into());
                }
                let negative = ((n as u64 >> 32) as i32) < 0;
                let m: Result<Vec<u64>, String> = (24..length).step_by(8).map(|i| word(b, i)).collect();
                let m = big::norm(m?);
                // A small natural number is never stored like this, but an integer may be.
                if negative || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
                    Val::big_int(negative, m)
                } else {
                    Val::big_nat(m)
                }
            }
        };
        bad.map_or(Ok(v), Err)
    }
}

type Group = [(String, String)];

/// The files of one module, which refer to each other.
fn group(files: &Group) -> Result<Vec<Rc<Region>>, String> {
    let mut deps: Vec<Rc<Region>> = vec![];
    for (path, _) in files {
        deps.push(Rc::new(Region::open(path, deps.clone()).map_err(|e| format!("{path}: {e}"))?));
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
/// Each file takes as many as it has words.
pub fn files(groups: &[Vec<(String, String)>], ids: &mut u64, threads: usize) -> Result<Vec<Val>, String> {
    #[cfg(feature = "threads")]
    let opened = each(threads.min(8), groups.len(), |i| group(&groups[i]))?;
    #[cfg(not(feature = "threads"))]
    let opened = {
        let _ = threads;
        groups.iter().map(|g| group(g)).collect::<Vec<_>>()
    };
    let mut out = vec![];
    for (files, regions) in groups.iter().zip(opened) {
        for ((path, name), r) in files.iter().zip(regions?) {
            r.first.store(*ids, Relaxed);
            *ids += r.size.div_ceil(8) as u64;
            let root = r.value(&r, r.root, r.stop).map_err(|e| format!("{path}: {e}"))?;
            out.push(Val::plain(0, vec![Val::str(name.clone()), Val::Nat(r.size as u64), root]));
        }
    }
    Ok(out)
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
        let h = header(4, 0x1000, 50);
        assert_eq!(bounds(&h, 200), Ok((0x1000, 146)));
        assert_eq!(bounds(&h, 146), Ok((0x1000, 146)));
        assert_eq!(bounds(&h, 145), Err("the file is too short".into()));
        assert_eq!(bounds(&h[..START - 1], 200), Err("not a compiled Lean file".into()));
        let mut other = h.clone();
        other[..5].copy_from_slice(b"oleon");
        assert_eq!(bounds(&other, 200), Err("not a compiled Lean file".into()));
        assert_eq!(bounds(&header(3, 0, 0), 200), Err("unsupported file version 3".into()));
        // A length that overflows.
        assert!(bounds(&header(4, 0, u64::MAX), usize::MAX).is_err());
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
}
