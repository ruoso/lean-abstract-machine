//! The table of a program's functions by name, which `LeanMachine/Functions.lean` writes and
//! describes. A compiled program has it in its binary, and reads it where it is: nothing is made of
//! it before a name is looked up, and a lookup only reads the entries with the same hash.

use crate::val::{Clo, Head, Res, Scalars, Val, B, V};

fn get32(b: &[u8], p: usize) -> Option<u64> {
    Some(u32::from_le_bytes(b.get(p..p.checked_add(4)?)?.try_into().ok()?) as u64)
}

fn get64(b: &[u8], p: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(p..p.checked_add(8)?)?.try_into().ok()?))
}

fn anonymous(v: B<'_>) -> bool {
    (matches!(v, B::N(0)) || matches!(v, B::R(x) if matches!(x.v(), V::Nat(0) | V::Enum(0)))) || matches!(v.as_ctor(), Some(c) if c.len() == 0 && c.tag == 0)
}

/// The hash of a name, which Lean keeps in it.
fn hash(v: B<'_>) -> Option<u64> {
    if anonymous(v) {
        return Some(1723);
    }
    let c = v.as_ctor()?;
    (matches!(c.tag, 1 | 2)).then_some(())?;
    get64(c.data, 0)
}

/// Whether the name at `p`, with `k` components left, is `v`.
fn same_name(b: &[u8], mut p: usize, k: u64, mut v: B<'_>) -> Option<bool> {
    for _ in 0..k {
        let Some(c) = v.as_ctor() else { return Some(false) };
        let Some([prefix, last]) = c.fields() else { return Some(false) };
        match (c.tag, *b.get(p)?) {
            (1, 1) => {
                let n = get32(b, p + 1)? as usize;
                let s = b.get(p + 5..(p + 5).checked_add(n)?)?;
                if last.str_bytes() != Some(s) {
                    return Some(false);
                }
                p += 5 + n;
            }
            (2, 2) => {
                if last.small_nat().ok().flatten() != Some(get64(b, p + 1)?) {
                    return Some(false);
                }
                p += 9;
            }
            _ => return Some(false),
        }
        v = prefix;
    }
    Some(anonymous(v))
}

fn has(set: &[u8], m: u64) -> bool {
    set.get((m / 8) as usize).is_some_and(|b| b >> (m % 8) & 1 == 1)
}

/// The number of arguments and the function of the name `v`, if one of the modules in `set` has it.
/// A damaged table finds nothing.
pub fn find(table: &[u8], set: &[u8], v: &Val) -> Option<(u64, u64)> {
    let v = B::R(v);
    let h = hash(v)?;
    let count = get32(table, 0)? as usize;
    let names = count.checked_mul(24)?.checked_add(4)?;
    let at = |i: usize| get64(table, 4 + 24 * i);
    // The first entry with this hash or a larger one.
    let (mut lo, mut hi) = (0, count);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if at(mid)? < h { lo = mid + 1 } else { hi = mid }
    }
    for i in lo..count {
        if at(i)? != h {
            break;
        }
        let r = 4 + 24 * i;
        if has(set, get32(table, r + 12)?) {
            let p = names.checked_add(get32(table, r + 8)? as usize)?;
            if same_name(table, p + 4, get32(table, p)?, v)? {
                return Some((get32(table, r + 16)?, get32(table, r + 20)?));
            }
        }
    }
    None
}

/// The result of `findFunction`: `some` of the name, its number of arguments and a closure of the
/// function, which `place` gives as the program numbers it, or `none`. The two objects take the
/// next allocation numbers, the outer one last.
pub fn found(table: &[u8], set: &Val, v: &Val, place: impl Fn(u64) -> u32, ids: &mut u64) -> Res<Val> {
    let Some((arity, f)) = find(table, set.as_bytes()?, v) else { return Ok(Val::Enum(0)) };
    let clo = Val::Clo(Clo { f: place(f), args: Default::default() });
    let mut fields = [v.clone(), Val::Nat(arity), clo].into_iter();
    *ids += 1;
    let one = Val::ctor(Head::new(0, *ids, Scalars::NONE), 3, |_| fields.next().unwrap_or_default());
    *ids += 1;
    let mut one = Some(one);
    Ok(Val::ctor(Head::new(1, *ids, Scalars::NONE), 1, |_| one.take().unwrap_or_default()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A component of a name: a string or a number.
    enum C {
        S(&'static str),
        N(u64),
    }

    /// A name as Lean's runtime has it, with any hash: the table is searched by the one given.
    fn name(cs: &[C], hash: u64) -> Val {
        cs.iter().fold(Val::Nat(0), |p, c| {
            let (tag, x) = match c {
                C::S(s) => (1, Val::str(s.to_string())),
                C::N(n) => (2, Val::Nat(*n)),
            };
            let mut fs = [p, x].into_iter();
            Val::ctor(Head::new(tag, 0, Scalars::of(&hash.to_le_bytes())), 2, |_| fs.next().unwrap_or_default())
        })
    }

    /// The table as `LeanMachine/Functions.lean` writes it: entries of a name, its hash, its module,
    /// number of arguments and function.
    fn table(entries: &mut [(&[C], u64, u32, u32, u32)]) -> Vec<u8> {
        entries.sort_by_key(|e| e.1);
        let (mut records, mut names) = ((entries.len() as u32).to_le_bytes().to_vec(), vec![]);
        for (cs, h, m, arity, f) in entries.iter() {
            records.extend(h.to_le_bytes());
            for x in [names.len() as u32, *m, *arity, *f] {
                records.extend(x.to_le_bytes());
            }
            names.extend((cs.len() as u32).to_le_bytes());
            for c in cs.iter().rev() {
                match c {
                    C::S(s) => {
                        names.push(1);
                        names.extend((s.len() as u32).to_le_bytes());
                        names.extend(s.as_bytes());
                    }
                    C::N(n) => {
                        names.push(2);
                        names.extend(n.to_le_bytes());
                    }
                }
            }
        }
        records.extend(names);
        records
    }

    use C::*;

    #[test]
    fn names_are_found_by_hash_and_components() {
        let t = table(&mut [
            (&[S("Lean"), S("foo")], 7, 0, 2, 100),
            // The same hash: only the components tell them apart.
            (&[S("Lean"), S("bar")], 7, 0, 1, 101),
            (&[S("Lean"), S("bar"), N(3)], 7, 1, 3, 102),
            (&[S("a.b")], 2, 1, 0, 103),
            (&[], 1723, 0, 0, 104),
        ]);
        let all = [3u8];
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("foo")], 7)), Some((2, 100)));
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("bar")], 7)), Some((1, 101)));
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("bar"), N(3)], 7)), Some((3, 102)));
        assert_eq!(find(&t, &all, &name(&[S("a.b")], 2)), Some((0, 103)));
        assert_eq!(find(&t, &all, &Val::Nat(0)), Some((0, 104)));
        // Other names, with the same hash or another one.
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("baz")], 7)), None);
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("bar"), N(4)], 7)), None);
        assert_eq!(find(&t, &all, &name(&[S("Lean"), S("foo")], 8)), None);
        assert_eq!(find(&t, &all, &name(&[S("a"), S("b")], 2)), None);
        assert_eq!(find(&t, &all, &name(&[S("Lean")], 7)), None);
    }

    #[test]
    fn only_the_given_modules_count() {
        let t = table(&mut [(&[S("f")], 5, 0, 1, 10), (&[S("g")], 6, 9, 1, 11)]);
        assert_eq!(find(&t, &[1], &name(&[S("f")], 5)), Some((1, 10)));
        assert_eq!(find(&t, &[2], &name(&[S("f")], 5)), None);
        assert_eq!(find(&t, &[1], &name(&[S("g")], 6)), None);
        assert_eq!(find(&t, &[0, 2], &name(&[S("g")], 6)), Some((1, 11)));
        assert_eq!(find(&t, &[], &name(&[S("f")], 5)), None);
    }

    #[test]
    fn a_damaged_table_finds_nothing() {
        let t = table(&mut [(&[S("Lean"), S("foo")], 7, 0, 2, 100)]);
        for n in 0..t.len() {
            assert_eq!(find(&t[..n], &[1], &name(&[S("Lean"), S("foo")], 7)), None, "{n}");
        }
        assert_eq!(find(&[], &[1], &Val::Nat(0)), None);
    }

    #[test]
    fn the_result_is_some_of_the_entry() {
        let t = table(&mut [(&[S("f")], 5, 0, 1, 10)]);
        let mut ids = 40;
        let v = found(&t, &Val::Bytes(vec![1]), &name(&[S("f")], 5), |f| f as u32 + 1, &mut ids).unwrap();
        assert_eq!(ids, 42);
        let c = v.as_ctor().unwrap();
        assert_eq!((c.tag, c.id, c.len()), (1, 42, 1));
        let b = c.field(0).as_ctor().unwrap();
        assert_eq!((b.tag, b.id, b.len()), (0, 41, 3));
        assert!(matches!(b.field(1), B::R(x) if x.as_nat() == Some(1)));
        assert!(matches!(b.field(2), B::R(x) if matches!(x.v(), V::Clo(c) if c.f == 11)));
        let none = found(&t, &Val::Bytes(vec![1]), &name(&[S("g")], 5), |f| f as u32, &mut ids).unwrap();
        assert!(matches!(none.v(), V::Enum(0)) && ids == 42);
    }
}
