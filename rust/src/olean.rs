//! Reads `.olean` and `.ir` files into values, as `LeanMachine/Olean.lean` does and with the
//! same allocation numbers.

use crate::big;
use crate::val::*;
use std::rc::Rc;

pub struct Region {
    base: u64,
    pub size: usize,
    /// The value of the object at each multiple of eight bytes, if one starts there.
    objects: Vec<Val>,
    pub root: Val,
}

const START: usize = 104;

fn word(b: &[u8], at: usize) -> Result<u64, String> {
    read_bytes(b, at, 8).map_err(|_| "the file is too short".to_string())
}

fn resolve(deps: &[Region], base: u64, objects: &[Val], w: u64) -> Result<Val, String> {
    if w & 1 == 1 {
        return Ok(Val::Nat(w >> 1));
    }
    if w >= base {
        if let Some(v) = objects.get(((w - base) / 8) as usize) {
            return Ok(v.clone());
        }
    }
    for d in deps {
        if d.base <= w && w < d.base + d.size as u64 {
            if let Some(v) = d.objects.get(((w - d.base) / 8) as usize) {
                return Ok(v.clone());
            }
        }
    }
    Err(format!("reference to an unknown address {w}"))
}

pub fn load(b: &[u8], deps: &[Region], ids: &mut u64) -> Result<Region, String> {
    if b.len() < START || !b.starts_with(b"olean") {
        return Err("not a compiled Lean file".into());
    }
    if b[5] != 4 {
        return Err(format!("unsupported file version {}", b[5]));
    }
    let base = word(b, 80)?;
    let stop = 96 + word(b, 88)? as usize;
    if stop > b.len() {
        return Err("the file is too short".into());
    }
    let mut objects: Vec<Val> = Vec::with_capacity(stop / 8);
    let mut p = START;
    while p < stop {
        // The space of the previous object, and the header, hold no values.
        objects.resize(p / 8, Val::Erased);
        let header = word(b, p)?;
        let size = (header >> 32 & 0xffff) as usize;
        let other = (header >> 48 & 0xff) as usize;
        let tag = (header >> 56) as u32;
        let get = |i: usize| resolve(deps, base, &objects, word(b, i)?);
        let (v, length) = if tag <= 243 {
            let start = p + 8 + 8 * other;
            if size < 8 + 8 * other || p + size > stop {
                return Err(format!("bad constructor at {p}"));
            }
            *ids += 1;
            let head = Head::new(tag, *ids, Scalars::of(&b[start..p + size]));
            let mut bad = None;
            let v = Val::ctor(head, other, |i| {
                get(p + 8 + 8 * i).unwrap_or_else(|e| {
                    bad = Some(e);
                    Val::Erased
                })
            });
            if let Some(e) = bad {
                return Err(e);
            }
            (v, size)
        } else {
            let n = word(b, p + 8)? as usize;
            let check = |len: Option<usize>| match len {
                Some(len) if p + len <= stop => Ok(len),
                _ => Err(format!("bad object at {p}")),
            };
            match tag {
                246 => {
                    let len = check(n.checked_mul(8).and_then(|n| n.checked_add(24)))?;
                    let xs: Result<Vec<Val>, String> = (0..n).map(|i| get(p + 24 + 8 * i)).collect();
                    (Val::array(xs?), len)
                }
                248 => {
                    if other != 1 {
                        return Err("arrays of floating-point numbers are not supported".into());
                    }
                    let len = check(n.checked_add(24))?;
                    (Val::Bytes(Rc::new(b[p + 24..p + len].to_vec())), len)
                }
                249 => {
                    let len = check(n.checked_add(32))?;
                    if n == 0 {
                        return Err(format!("bad string at {p}"));
                    }
                    let s = std::str::from_utf8(&b[p + 32..p + len - 1]).map_err(|e| e.to_string())?;
                    (Val::str(s.to_string()), len)
                }
                250 => {
                    if b[6] & 1 == 0 {
                        return Err("unsupported format of large numbers".into());
                    }
                    // The sign is that of the number of 64-bit digits.
                    let digits = (n as u64 >> 32) as u32 as i32;
                    let count = digits.unsigned_abs() as usize;
                    let len = check(Some(24 + 8 * count))?;
                    let m: Result<Vec<u64>, String> = (0..count).map(|i| word(b, p + 24 + 8 * i)).collect();
                    let m = big::norm(m?);
                    // A small natural number is never stored like this, but an integer may be.
                    let v = if digits < 0 || m.is_empty() || (m.len() == 1 && m[0] < 1 << 63) {
                        Val::big_int(digits < 0, m)
                    } else {
                        Val::big_nat(m)
                    };
                    (v, len)
                }
                _ => return Err(format!("an object of kind {tag}, which is not plain data")),
            }
        };
        objects.push(v);
        p += length.div_ceil(8) * 8;
    }
    let root = resolve(deps, base, &objects, word(b, 96)?)?;
    Ok(Region { base, size: b.len(), objects, root })
}

/// All files, as the array that the program expects. `ids` is the last allocation number in use.
pub fn files(groups: &[Vec<(String, String)>], ids: &mut u64) -> Result<Vec<Val>, String> {
    let mut out = vec![];
    for group in groups {
        let mut deps = vec![];
        for (path, name) in group {
            let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            let r = load(&bytes, &deps, ids).map_err(|e| format!("{path}: {e}"))?;
            out.push(Val::plain(0, vec![Val::str(name.clone()), Val::Nat(r.size as u64), r.root.clone()]));
            deps.push(r);
        }
    }
    Ok(out)
}
