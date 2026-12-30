//! Reads `.olean` and `.ir` files, as `LeanMachine/Olean.lean` does. As Lean's runtime does, the
//! files of each module are mapped into memory at the addresses they were written for, next to each
//! other, and their objects are used where they are: a value of one is a pointer to it, and its
//! tag, fields and scalars are read as those of any other object (`lean-machine-obj`). Nothing is
//! copied or made in advance. Programs that read the same files share their memory, and what a
//! program does not look at is never read. If the addresses are taken, the files are copied
//! elsewhere and what refers to their objects changed to match, as Lean's runtime does too.
//!
//! An object is checked when a value is first made to refer to it: the root of a file, or what a
//! field or an element of another refers to (`obj::Span`). So a damaged file stops the program at
//! the first bad object that it reaches.
//!
//! The program relies on the files staying as they are while it runs. Each is looked at when it is
//! opened, and again before the program's outputs are kept (`check`): if one has changed, they are
//! removed. A file that gets shorter in the meantime ends the program with the signal `SIGBUS`.

use crate::big;
use crate::val::*;
use obj::{Reach, Span};
use std::fs::File;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::sync::Mutex;

/// What says that a file is the same: where it is, its length and when it was changed.
#[derive(PartialEq)]
struct Stat([i64; 7]);

impl Stat {
    fn of(file: &File) -> std::io::Result<Stat> {
        let m = file.metadata()?;
        Ok(Stat([m.dev() as i64, m.ino() as i64, m.size() as i64, m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec()]))
    }
}

/// A file, in the span of its module. It stays until the program ends.
pub struct Region {
    path: String,
    /// Open from the start of the run, to look at it again at the end.
    file: Option<(File, Stat)>,
    span: Span,
    /// Where the file is in the span, and its size.
    at: usize,
    size: usize,
    /// Where its objects end in the span.
    stop: usize,
    /// The word of its root, as it is in the span.
    root: u64,
}

thread_local! {
    /// The large numbers of files, by address: a value refers to one as a value of its own. They
    /// are few.
    static BIGS: std::cell::RefCell<std::collections::HashMap<usize, &'static Val>> = Default::default();
}

/// All files that were opened, to look at again at the end.
static OPENED: Mutex<Vec<&'static Region>> = Mutex::new(vec![]);

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

/// What the first bytes `b` of a file of `size` bytes say: where its objects are in memory, where
/// they end in the file, and its root.
fn bounds(b: &[u8], size: usize) -> Result<(u64, usize, u64), String> {
    if b.len() < START || size < START || !b.starts_with(b"olean") {
        return Err("not a compiled Lean file".into());
    }
    if b[5] != 4 {
        return Err(format!("unsupported file version {}", b[5]));
    }
    // As Lean's runtime, only files whose large numbers are stored as GMP does.
    if b[6] & 1 != 1 {
        return Err("unsupported format of large numbers".into());
    }
    let stop = (word(b, 88)? as usize).checked_add(96).filter(|stop| *stop <= size);
    Ok((word(b, 80)?, stop.ok_or("the file is too short")?, word(b, 96)?))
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

/// A file being opened.
struct Part {
    path: String,
    file: File,
    stat: Stat,
    size: usize,
    base: u64,
    stop: usize,
    root: u64,
}

impl Part {
    fn open(path: &str) -> Result<Part, String> {
        let file = File::open(path).map_err(|e| e.to_string())?;
        let stat = Stat::of(&file).map_err(|e| e.to_string())?;
        let size = stat.0[2] as usize;
        if size > u32::MAX as usize {
            return Err("the file is too large".into());
        }
        let mut b = [0; START];
        let n = file.read_at(&mut b, 0).map_err(|e| e.to_string())?;
        let (base, stop, root) = bounds(&b[..n], size)?;
        Ok(Part { path: path.into(), file, stat, size, base, stop, root })
    }
}

/// A file that is copied to `to`, at `at` in `b`, from where it was written for, `from`.
struct Moved {
    from: u64,
    to: u64,
    at: usize,
    size: usize,
    stop: usize,
}

/// What a word of files that were copied refers to now. One that refers to none of them is a word
/// that is never a value.
fn moved(parts: &[Moved], w: u64) -> u64 {
    if w & 1 == 1 {
        return w;
    }
    match parts.iter().find(|m| w >= m.from && w - m.from < m.size as u64) {
        Some(m) => w - m.from + m.to,
        None => 8,
    }
}

/// Change what refers to objects of files that were copied, in `b`, to where they are now. Each
/// object is read in turn, so a file that is not a sequence of them is refused.
fn relocate(b: &mut [u8], parts: &[Moved]) -> Result<(), String> {
    for m in parts {
        let (mut q, end) = (m.at + START, m.at + m.stop);
        while q < end {
            let s = shape(&b[q..end], q - m.at, end - q)?;
            let (first, n) = match s.tag {
                0..=CTOR => (8, s.other),
                246 => (24, s.n),
                _ => (0, 0),
            };
            for i in 0..n {
                let at = q + first + 8 * i;
                let w = moved(parts, word(b, at)?);
                b[at..at + 8].copy_from_slice(&w.to_le_bytes());
            }
            q += s.length.next_multiple_of(8);
        }
    }
    Ok(())
}

/// The files of one module, which refer to each other, in one span.
fn group(files: &Group) -> Result<Vec<&'static Region>, String> {
    let parts = files.iter().map(|(path, _)| Part::open(path).map_err(|e| format!("{path}: {e}"))).collect::<Result<Vec<_>, _>>()?;
    let Some(first) = parts.first() else { return Ok(vec![]) };
    let align = Span::ALIGN as u64;
    // Where they were written for, if they are after the first in order, each at a multiple of
    // 64 KiB, as Lean writes them.
    let mut at = vec![];
    let mut end = 0;
    for p in &parts {
        match p.base.checked_sub(first.base) {
            Some(o) if first.base % align == 0 && o % align == 0 && o as usize >= end => {
                at.push(o as usize);
                end = o as usize + p.size;
            }
            _ => break,
        }
    }
    let total: usize = parts.iter().map(|p| p.size.next_multiple_of(Span::ALIGN)).sum();
    let mut placed = None;
    if at.len() == parts.len() && end <= total && std::env::var_os("LEAN_MACHINE_COPY_FILES").is_none() {
        if let Ok(mut s) = map::Space::at(first.base as usize, end) {
            for (p, o) in parts.iter().zip(&at) {
                s.map(*o, &p.file, p.size).map_err(|e| format!("{}: {e}", p.path))?;
            }
            placed = Some((s, at, parts.iter().map(|p| p.root).collect()));
        }
    }
    let (space, at, roots) = match placed {
        Some(p) => p,
        None => copied(&parts)?,
    };
    let span = Span::new(space.leak()).map_err(|e| format!("{}: {e}", first.path))?;
    Ok(parts
        .into_iter()
        .zip(at)
        .zip(roots)
        .map(|((p, at), root)| Region { path: p.path, file: Some((p.file, p.stat)), span, at, size: p.size, stop: at + p.stop, root }.keep())
        .collect())
}

/// The same files, copied next to each other where there is room, with where each is and the words
/// of their roots.
fn copied(parts: &[Part]) -> Result<(map::Space, Vec<usize>, Vec<u64>), String> {
    let mut at = vec![];
    let mut end = 0;
    for p in parts {
        at.push(end);
        end = (end + p.size).next_multiple_of(Span::ALIGN);
    }
    let mut space = map::Space::anywhere(end, Span::ALIGN).map_err(|e| e.to_string())?;
    let to = space.bytes_mut().as_ptr() as u64;
    let b = space.bytes_mut();
    for (p, o) in parts.iter().zip(&at) {
        p.file.read_exact_at(&mut b[*o..*o + p.size], 0).map_err(|e| format!("{}: {e}", p.path))?;
    }
    let moves: Vec<Moved> = parts.iter().zip(&at).map(|(p, o)| Moved { from: p.base, to: to + *o as u64, at: *o, size: p.size, stop: p.stop }).collect();
    relocate(b, &moves).map_err(|e| format!("{}: {e}", parts[0].path))?;
    let roots = parts.iter().map(|p| moved(&moves, p.root)).collect();
    Ok((space, at, roots))
}

impl Region {
    /// Kept until the program ends.
    fn keep(self) -> &'static Region {
        let r: &'static Region = Box::leak(Box::new(self));
        OPENED.lock().unwrap_or_else(|e| e.into_inner()).push(r);
        r
    }

    /// The value of its root.
    fn root(&'static self) -> Result<Val, String> {
        match self.span.reach::<Val>(self.root, self.stop) {
            Some(r) => Ok(reached(r).val()),
            None => Err(format!("reference to an unknown address {}", self.root)),
        }
    }
}

/// A value that a word of a file stands for.
#[inline]
pub fn reached(r: Reach<'static, Val>) -> B<'static> {
    match r {
        Reach::Word(w) => B::of_file(w),
        Reach::Big(b) => big_ref(b),
    }
}

/// A large number of a file, which is the whole object `b`.
#[cold]
pub fn big_ref(b: &'static [u8]) -> B<'static> {
    let key = b.as_ptr() as usize;
    let v: &'static Val = BIGS.with(|m| *m.borrow_mut().entry(key).or_insert_with(|| Box::leak(Box::new(big(b)))));
    B::R(v)
}

/// A number of more than 64 bits.
fn big(b: &'static [u8]) -> Val {
    let w = |at: usize| word(b, at).unwrap_or_else(|e| damaged(b.as_ptr() as usize, &e));
    let n = w(8);
    let negative = ((n >> 32) as i32) < 0;
    let digits = ((n >> 32) as i32).unsigned_abs() as usize;
    let m = big::norm((0..digits).map(|i| w(24 + 8 * i)).collect());
    // A small natural number is never stored like this, but an integer may be.
    if negative || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
        Val::big_int(negative, m)
    } else {
        Val::big_nat(m)
    }
}

/// The program can't go on: the file at `addr` is damaged.
#[cold]
pub fn damaged(addr: usize, e: &str) -> ! {
    let opened = OPENED.lock().unwrap_or_else(|e| e.into_inner());
    let at = |r: &Region| addr.checked_sub(r.span.addr() + r.at).filter(|o| *o < r.size);
    match opened.iter().find_map(|r| Some((r, at(r)?))) {
        Some((r, o)) => crate::fail(&format!("{}: {e} at {o}", r.path)),
        None => crate::fail(&format!("a damaged file: {e}")),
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

/// `f` of each number below `n`, on several threads.
#[cfg(feature = "threads")]
fn each<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Result<Vec<T>, String> {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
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

/// All files, as the array that the program expects.
pub fn files(groups: &[Vec<(String, String)>], threads: usize) -> Result<Vec<Val>, String> {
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
            let root = r.root().map_err(|e| format!("{path}: {e}"))?;
            out.push(Val::plain(0, vec![Val::str(name.clone()), Val::Nat(r.size as u64), root]));
        }
    }
    Ok(out)
}

/// A file with `v` in it, as Lean writes them, if all of it can be. This is for tests: of this
/// module, and of the operations with values of files (`lean-machine-interp --prims`).
pub fn written(v: &Val) -> Option<Val> {
    // A word is not an object of a file.
    if v.is_flat() {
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
    // Where it is in memory, as if it had been copied there.
    let size = b.len();
    let mut space = map::Space::anywhere(size, Span::ALIGN).ok()?;
    let to = space.bytes_mut().as_ptr() as u64;
    space.bytes_mut()[..size].copy_from_slice(&b);
    let moves = [Moved { from: base, to, at: 0, size, stop: size }];
    relocate(space.bytes_mut(), &moves).ok()?;
    let span = Span::new(space.leak()).ok()?;
    Region { path: "(written)".into(), file: None, span, at: 0, size, stop: size, root: moved(&moves, top) }.keep().root().ok()
}

/// Write `v` and what it refers to, and give the word that refers to it. A constructor in memory
/// is written once: `seen` has where.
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
            if let Some(w) = seen.get(&c.key()).filter(|_| c.key() != 0) {
                return Some(*w);
            }
            let words = (0..c.len()).map(|i| write(b, base, &c.get(i)?.val(), seen)).collect::<Option<Vec<_>>>()?;
            let length = 8 + 8 * words.len() + c.data().len();
            (c.tag() <= CTOR && words.len() < 256 && length < 1 << 16).then_some(())?;
            let header = (c.tag() as u64) << 56 | (words.len() as u64) << 48 | (length as u64) << 32;
            let w = object(b, header, &words, c.data());
            seen.insert(c.key(), w);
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
        b[6] = 1;
        b[80..88].copy_from_slice(&base.to_le_bytes());
        b[88..96].copy_from_slice(&objects.to_le_bytes());
        b
    }

    #[test]
    fn headers() {
        let h = header(4, 0x10000, 50);
        assert_eq!(bounds(&h, 200), Ok((0x10000, 146, 0)));
        assert_eq!(bounds(&h, 146), Ok((0x10000, 146, 0)));
        assert_eq!(bounds(&h, 145), Err("the file is too short".into()));
        assert_eq!(bounds(&h[..START - 1], 200), Err("not a compiled Lean file".into()));
        let mut other = h.clone();
        other[..5].copy_from_slice(b"oleon");
        assert_eq!(bounds(&other, 200), Err("not a compiled Lean file".into()));
        assert_eq!(bounds(&header(3, 0, 0), 200), Err("unsupported file version 3".into()));
        let mut other = h.clone();
        other[6] = 0;
        assert_eq!(bounds(&other, 200), Err("unsupported format of large numbers".into()));
        // A length that overflows.
        assert!(bounds(&header(4, 0, u64::MAX), 200).is_err());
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
        let missing = vec![vec![("/nonexistent/X.olean".to_string(), "lib/X.olean".to_string())]];
        let e = files(&missing, 1).err().unwrap();
        assert!(e.starts_with("/nonexistent/X.olean: "), "{e}");
        let path = std::env::temp_dir().join(format!("lean-machine-test-{}.olean", std::process::id()));
        std::fs::write(&path, b"#!/bin/sh\nnot a compiled file, but long enough to have a header at all, which is 104 bytes or more\n").unwrap();
        let p = path.to_string_lossy().into_owned();
        let e = files(&[vec![(p.clone(), "lib/X.olean".to_string())]], 1).err().unwrap();
        assert!(e.contains("not a compiled Lean file"), "{e}");
        std::fs::remove_file(&path).unwrap();
    }

    fn sample() -> Val {
        let name = Val::ctor(Head::new(1, Scalars::of(&7u64.to_le_bytes())), 2, |i| {
            if i == 0 { Val::Nat(0) } else { Val::str("héllo".into()) }
        });
        let big = Val::big_nat(vec![1, 2, 3]);
        let neg = Val::big_int(true, vec![5, 6]);
        Val::plain(3, vec![name, Val::array(vec![Val::Nat(4), big, neg]), Val::Bytes(vec![9, 8, 7]), Val::Enum(2)])
    }

    #[test]
    fn values_are_read_where_they_are() {
        let v = written(&sample()).unwrap();
        let V::Mapped(f) = v.v() else { panic!("not in the file") };
        let c = v.as_ctor().unwrap();
        assert_eq!((c.tag(), c.len(), c.key()), (3, 4, f.addr() as u64));
        assert!(v.as_obj().is_none());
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
    fn files_are_where_they_were_written_for_or_copied() {
        // Lean's own files, as a module of three.
        let lib = std::process::Command::new("lean").arg("--print-libdir").output();
        let Ok(lib) = lib else { return };
        let lib = String::from_utf8_lossy(&lib.stdout).trim().to_string();
        let group: Vec<(String, String)> = ["", ".server", ".private"].iter().map(|e| (format!("{lib}/Init/Prelude.olean{e}"), String::new())).collect();
        if !std::path::Path::new(&group[0].0).exists() {
            return;
        }
        let placed = group_of(&group);
        let (first, _) = Part::open(&group[0].0).map(|p| (p.base, p.size)).unwrap();
        assert_eq!(placed[0].span.addr() as u64, first, "where it was written for");
        // A copy reads the same.
        let moves = copy_of(&group);
        assert_ne!(moves[0].span.addr() as u64, first);
        for (a, b) in placed.iter().zip(&moves) {
            assert_eq!(a.stop - a.at, b.stop - b.at);
            let (x, y) = (a.root().unwrap(), b.root().unwrap());
            assert!(same(x.b(), y.b(), 4), "{}", a.path);
        }
    }

    fn group_of(g: &Group) -> Vec<&'static Region> {
        group(g).unwrap()
    }

    fn copy_of(g: &Group) -> Vec<&'static Region> {
        let parts: Vec<Part> = g.iter().map(|(p, _)| Part::open(p).unwrap()).collect();
        let (space, at, roots) = copied(&parts).unwrap();
        let span = Span::new(space.leak()).unwrap();
        parts.into_iter().zip(at).zip(roots).map(|((p, at), root)| Region { path: p.path, file: None, span, at, size: p.size, stop: at + p.stop, root }.keep()).collect()
    }

    /// Whether two values read the same, to depth `d`.
    fn same(a: B<'_>, b: B<'_>, d: usize) -> bool {
        if let (Some(x), Some(y)) = (a.as_ctor(), b.as_ctor()) {
            return x.tag() == y.tag() && x.data() == y.data() && x.len() == y.len() && (d == 0 || (0..x.len()).all(|i| same(x.field(i), y.field(i), d - 1)));
        }
        if let (Ok(x), Ok(y)) = (a.as_array(), b.as_array()) {
            return x.len() == y.len() && (d == 0 || x.iter().zip(y.iter()).take(50).all(|(p, q)| same(p, q, d - 1)));
        }
        if let (Some(x), Some(y)) = (a.str_bytes(), b.str_bytes()) {
            return x == y;
        }
        a.same(b) || (a.small_nat().ok() == b.small_nat().ok() && a.small_nat().is_ok())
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
