//! Reads `.olean` and `.ir` files into values, as `LeanMachine/Olean.lean` does and with the
//! same allocation numbers. Compiled programs read many files at the same time.

use crate::big;
use crate::val::*;

pub struct Region {
    base: u64,
    pub size: usize,
    /// For each multiple of eight bytes, which object starts there, counted from 1, or 0.
    places: Vec<u32>,
    objects: Vec<Val>,
    pub root: Val,
}

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

/// The object at an address, if it is in what has been read of this file. Only a bad file refers to
/// a place where no object starts.
#[inline(always)]
fn find(base: u64, places: &[u32], objects: &[Val], w: u64) -> Option<Val> {
    let place = *places.get((w.checked_sub(base)? / 8) as usize)?;
    Some(match objects.get((place as usize).wrapping_sub(1)) {
        Some(v) => v.clone(),
        None => Val::ERASED,
    })
}

#[inline(always)]
fn resolve(deps: &[Region], base: u64, places: &[u32], objects: &[Val], w: u64) -> Option<Val> {
    if w & 1 == 1 {
        return Some(Val::Nat(w >> 1));
    }
    find(base, places, objects, w).or_else(|| elsewhere(deps, w))
}

#[inline(never)]
fn elsewhere(deps: &[Region], w: u64) -> Option<Val> {
    deps.iter().filter(|d| w < d.base + d.size as u64).find_map(|d| find(d.base, &d.places, &d.objects, w))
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

/// How many allocation numbers `load` uses.
#[cfg(feature = "threads")]
fn count(b: &[u8]) -> Result<u64, String> {
    let (_, stop) = bounds(b)?;
    let (mut n, mut p) = (0, START);
    while p < stop {
        let s = shape(b, p, stop)?;
        n += (s.tag <= CTOR) as u64;
        p += s.length.div_ceil(8) * 8;
    }
    Ok(n)
}

pub fn load(b: &[u8], deps: &[Region], ids: &mut u64) -> Result<Region, String> {
    let (base, stop) = bounds(b)?;
    if stop > u32::MAX as usize {
        return Err("the file is too large".into());
    }
    let mut places: Vec<u32> = Vec::with_capacity(stop / 8);
    let mut objects: Vec<Val> = vec![];
    let mut p = START;
    while p < stop {
        // The space of the previous object, and the header, hold no values.
        places.resize(p / 8, 0);
        let Shape { tag, other, n, length } = shape(b, p, stop)?;
        let mut bad = None;
        let mut get = |i: usize| {
            let w = word(b, i).unwrap_or(0);
            resolve(deps, base, &places, &objects, w).unwrap_or_else(|| {
                bad.get_or_insert(w);
                Val::ERASED
            })
        };
        let v = match tag {
            0..=CTOR => {
                *ids += 1;
                let scalars = &b[p + 8 + 8 * other..p + length];
                let scalars = if scalars.is_empty() { Scalars::NONE } else { Scalars::of(scalars) };
                Val::ctor(Head::new(tag, *ids, scalars), other, |i| get(p + 8 + 8 * i))
            }
            246 => Val::array((0..n).map(|i| get(p + 24 + 8 * i)).collect()),
            248 => Val::Bytes(Rc::new(b[p + 24..p + length].to_vec())),
            249 => {
                if n == 0 {
                    return Err(format!("bad string at {p}"));
                }
                let s = std::str::from_utf8(&b[p + 32..p + length - 1]).map_err(|e| e.to_string())?;
                Val::str(s.to_string())
            }
            _ => {
                if b[6] & 1 == 0 {
                    return Err("unsupported format of large numbers".into());
                }
                let negative = ((n as u64 >> 32) as i32) < 0;
                let m: Result<Vec<u64>, String> = (p + 24..p + length).step_by(8).map(|i| word(b, i)).collect();
                let m = big::norm(m?);
                // A small natural number is never stored like this, but an integer may be.
                if negative || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
                    Val::big_int(negative, m)
                } else {
                    Val::big_nat(m)
                }
            }
        };
        if let Some(w) = bad {
            return Err(unknown(w));
        }
        objects.push(v);
        places.push(objects.len() as u32);
        p += length.div_ceil(8) * 8;
    }
    let w = word(b, 96)?;
    let root = resolve(deps, base, &places, &objects, w).ok_or_else(|| unknown(w))?;
    Ok(Region { base, size: b.len(), places, objects, root })
}

type Group = [(String, String)];

/// The files of one module, which refer to each other.
fn group(files: &Group, ids: &mut u64) -> Result<Vec<Val>, String> {
    let mut deps = vec![];
    for (path, _) in files {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        deps.push(load(&bytes, &deps, ids).map_err(|e| format!("{path}: {e}"))?);
    }
    let one = |((_, name), r): (&(String, String), &Region)| {
        Val::plain(0, vec![Val::str(name.clone()), Val::Nat(r.size as u64), r.root.clone()])
    };
    Ok(files.iter().zip(&deps).map(one).collect())
}

/// `f` of each number below `n`, on several threads.
#[cfg(feature = "threads")]
fn each<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Result<Vec<T>, String> {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    let next = AtomicUsize::new(0);
    let work = || std::iter::from_fn(|| Some(next.fetch_add(1, Relaxed)).filter(|i| *i < n)).map(|i| (i, f(i))).collect::<Vec<_>>();
    let mut all = std::thread::scope(|s| {
        // Freeing a long list recurses.
        let start = |_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, work).map_err(|e| e.to_string());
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

/// Like `files`, with the same allocation numbers: it first counts how many each module needs.
#[cfg(feature = "threads")]
fn parallel(groups: &[Vec<(String, String)>], ids: &mut u64, threads: usize) -> Result<Vec<Val>, String> {
    // If that fails, then so does reading the file, with the right message.
    let size = |path: &String| std::fs::read(path).ok().and_then(|b| count(&b).ok()).unwrap_or(0);
    let sizes = each(threads, groups.len(), |i| groups[i].iter().map(|(path, _)| size(path)).sum::<u64>())?;
    let mut starts = vec![*ids];
    for n in sizes {
        *ids += n;
        starts.push(*ids);
    }
    let parts = each(threads, groups.len(), |i| {
        let mut ids = starts[i];
        let part = group(&groups[i], &mut ids)?;
        if ids != starts[i + 1] {
            return Err(format!("{}: changed while it was read", groups[i].first().map_or("", |(path, _)| path)));
        }
        Ok(part)
    })?;
    Ok(parts.into_iter().collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect())
}

/// All files, as the array that the program expects. `ids` is the last allocation number in use.
pub fn files(groups: &[Vec<(String, String)>], ids: &mut u64, threads: usize) -> Result<Vec<Val>, String> {
    #[cfg(feature = "threads")]
    if threads > 1 {
        // With more, they mostly wait for each other to get memory.
        return parallel(groups, ids, threads.min(8));
    }
    let _ = threads;
    let mut out = vec![];
    for files in groups {
        out.extend(group(files, ids)?)
    }
    Ok(out)
}
