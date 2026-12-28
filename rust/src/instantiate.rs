//! The machine's operation `instantiate`: Lean's `Expr.instantiate` and its variants, done by the
//! runtime as Lean's own runtime does in C++, instead of by `LeanMachine.Support.instantiateCore`.
//! The traversal, the cache, the results and the allocation numbers they get are those of
//! `instantiateCore`, as `Core.instantiate` in `LeanMachine/Core.lean` says: terms are the same
//! object when they have the same allocation number, as `ptrAddrUnsafe` tells them apart. Where
//! it would need anything else (a large number, too many bound variables, a term without an
//! allocation number) it gives up, and the program goes on with `instantiateCore`.

use crate::prim::{mix_hash, mix_hash32};
use crate::val::*;
use crate::image::{SpreadMap as HashMap, SpreadSet};

/// How the operation makes objects: each with the next allocation number.
pub(crate) trait Alloc {
    fn make<const N: usize>(&mut self, tag: u32, scalars: &[u8], fields: [Val; N]) -> Val;
    fn forget(&mut self, v: Val);
}

/// The interpreter's: its allocation numbers.
#[cfg(not(feature = "threads"))]
pub(crate) struct Ids<'a>(pub &'a mut u64);

#[cfg(not(feature = "threads"))]
impl Alloc for Ids<'_> {
    fn make<const N: usize>(&mut self, tag: u32, scalars: &[u8], fields: [Val; N]) -> Val {
        *self.0 += 1;
        let mut it = fields.into_iter();
        Val::ctor(Head::new(tag, *self.0, Scalars::of(scalars)), N, |_| it.next().unwrap_or_default())
    }
    fn forget(&mut self, v: Val) {
        drop(v)
    }
}

/// The tags of `Lean.Expr`'s constructors.
mod tag {
    pub const BVAR: u32 = 0;
    pub const APP: u32 = 5;
    pub const LAM: u32 = 6;
    pub const FORALL: u32 = 7;
    pub const LET: u32 = 8;
    pub const MDATA: u32 = 10;
    pub const PROJ: u32 = 11;
}

/// Gave up: the caller does it the other way.
struct Stop;
type R<T> = Result<T, Stop>;

fn data(c: &Ctor<'_>) -> R<u64> {
    read_bytes(c.data(), 0, 8).map_err(|_| Stop)
}
fn range(d: u64) -> u64 {
    d >> 44
}
fn depth(d: u64) -> u64 {
    d >> 32 & 255
}
fn flags(d: u64) -> u64 {
    d & 15 << 40
}

/// `Expr.mkData`, which panics in Lean for too many bound variables: here it gives up.
fn mk_data(h: u32, range: u64, depth: u64, flags: u64) -> R<u64> {
    if range > 1048575 {
        return Err(Stop);
    }
    Ok(h as u64 | depth.min(255) << 32 | flags | range << 44)
}

/// What to do at a bound variable: replace those from `o` to `o + n` by the substitution, lifted
/// by `o`, and lower the others by `n`; or lift those from `s + o` on by `d`.
#[derive(Clone, Copy)]
enum Leaf<'s> {
    Instantiate { subst: &'s [B<'s>], rev: bool },
    Lift { s: u64, d: u64 },
    /// Replace the constants and sorts with level parameters, in the order that `leaves` found
    /// them, by `rs`; skip the terms without level parameters.
    Given { rs: &'s [B<'s>] },
}

struct Run<'s> {
    leaf: Leaf<'s>,
    /// By the allocation number of a term and the number of binders crossed.
    cache: HashMap<(u64, u64), Val>,
    /// The next of the replacements `Given`.
    next: usize,
}

type Cache = HashMap<(u64, u64), Val>;

thread_local! {
    /// Caches emptied after use, which keep their room: most runs are small, and a new table would
    /// grow again each time.
    static CACHES: std::cell::RefCell<Vec<Cache>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn new_cache() -> Cache {
    CACHES.with(|c| c.borrow_mut().pop()).unwrap_or_default()
}

impl Drop for Run<'_> {
    fn drop(&mut self) {
        let mut c = std::mem::take(&mut self.cache);
        c.clear();
        if c.capacity() <= 1 << 16 {
            CACHES.with(|cs| cs.borrow_mut().push(c));
        }
    }
}

const BIT_LEVEL_PARAM: u64 = 1 << 43;
const SORT: u32 = 3;
const CONST: u32 = 4;

/// For `instantiateLevelParams`, the machine's operation `leaves`: the constants and sorts with level
/// parameters in `e`, once for each with each number of binders crossed, in the order that
/// `replace_leaves` meets them. `some` of them as an array, or `none` where it gives up.
pub(crate) fn leaves<A: Alloc>(m: &mut A, e: B<'_>) -> Res<Val> {
    let mut seen = SpreadSet::default();
    let mut out = vec![];
    Ok(match collect(e, 0, &mut seen, &mut out) {
        Ok(()) => m.make(1, &[], [Val::array(out)]),
        Err(Stop) => Val::Enum(0),
    })
}

fn collect(e: B<'_>, o: u64, seen: &mut SpreadSet<(u64, u64)>, out: &mut Vec<Val>) -> R<()> {
    let c = e.as_ctor().ok_or(Stop)?;
    if data(&c)? & BIT_LEVEL_PARAM == 0 {
        return Ok(());
    }
    if !seen.insert((id(&c)?, o)) {
        return Ok(());
    }
    let f = |i: usize| c.get(i).ok_or(Stop);
    match c.tag() {
        SORT | CONST => out.push(e.val()),
        tag::APP => {
            collect(f(0)?, o, seen, out)?;
            collect(f(1)?, o, seen, out)?;
        }
        tag::LAM | tag::FORALL => {
            collect(f(1)?, o, seen, out)?;
            collect(f(2)?, o + 1, seen, out)?;
        }
        tag::LET => {
            collect(f(1)?, o, seen, out)?;
            collect(f(2)?, o, seen, out)?;
            collect(f(3)?, o + 1, seen, out)?;
        }
        tag::MDATA => collect(f(1)?, o, seen, out)?,
        tag::PROJ => collect(f(2)?, o, seen, out)?,
        _ => {}
    }
    Ok(())
}

/// The machine's operation `replaceLeaves`: `e` with what `leaves` found replaced by `rs`, in
/// order. `some` of the result, or `none` where it gives up.
pub(crate) fn replace_leaves<A: Alloc>(m: &mut A, e: B<'_>, rs: B<'_>) -> Res<Val> {
    let arr = rs.as_array()?;
    let rs: Vec<B<'_>> = (0..arr.len()).map(|i| arr.get(i).unwrap_or(B::N(0))).collect();
    let mut run = Run { leaf: Leaf::Given { rs: &rs }, cache: new_cache(), next: 0 };
    Ok(match run.go(m, e, 0) {
        Ok(r) => m.make(1, &[], [r]),
        Err(Stop) => Val::Enum(0),
    })
}

/// `instantiate` with `vs` as the substitution, from the last if `rev`: `some` of the result, or
/// `none` where it gives up.
pub(crate) fn run<A: Alloc>(m: &mut A, e: B<'_>, vs: B<'_>, rev: bool) -> Res<Val> {
    let arr = vs.as_array()?;
    let subst: Vec<B<'_>> = (0..arr.len()).map(|i| arr.get(i).unwrap_or(B::N(0))).collect();
    Ok(match instantiate(m, e, &subst, rev) {
        Ok(r) => m.make(1, &[], [r]),
        Err(Stop) => Val::Enum(0),
    })
}

/// The allocation number of a term, which is what tells it apart.
fn id(c: &Ctor<'_>) -> R<u64> {
    if c.id() == 0 { Err(Stop) } else { Ok(c.id()) }
}
/// Whether `x` is the same term as `y`.
fn same(x: &Val, y: &Ctor<'_>) -> R<bool> {
    Ok(id(&x.as_ctor().ok_or(Stop)?)? == id(y)?)
}

fn instantiate<A: Alloc>(m: &mut A, e: B<'_>, subst: &[B<'_>], rev: bool) -> R<Val> {
    let c = e.as_ctor().ok_or(Stop)?;
    if subst.is_empty() || range(data(&c)?) == 0 {
        return Ok(e.val());
    }
    let mut run = Run { leaf: Leaf::Instantiate { subst, rev }, cache: new_cache(), next: 0 };
    run.go(m, e, 0)
}

fn lift<A: Alloc>(m: &mut A, e: B<'_>, s: u64, d: u64) -> R<Val> {
    let c = e.as_ctor().ok_or(Stop)?;
    if d == 0 || s >= range(data(&c)?) {
        return Ok(e.val());
    }
    let mut run = Run { leaf: Leaf::Lift { s, d }, cache: new_cache(), next: 0 };
    run.go(m, e, 0)
}

fn bvar<A: Alloc>(m: &mut A, i: u64) -> R<Val> {
    if i >= 1 << 62 {
        return Err(Stop);
    }
    let h = mix_hash(7, i) as u32;
    let d = mk_data(h, i + 1, 0, 0)?;
    Ok(m.make(tag::BVAR, &d.to_le_bytes(), [Val::Nat(i)]))
}

impl Run<'_> {
    fn skip(&self, d: u64, o: u64) -> bool {
        match self.leaf {
            Leaf::Instantiate { .. } => o >= range(d),
            Leaf::Lift { s, .. } => s + o >= range(d),
            Leaf::Given { .. } => d & BIT_LEVEL_PARAM == 0,
        }
    }

    fn go<A: Alloc>(&mut self, m: &mut A, e: B<'_>, o: u64) -> R<Val> {
        let c = e.as_ctor().ok_or(Stop)?;
        let d = data(&c)?;
        if self.skip(d, o) {
            return Ok(e.val());
        }
        let key = (id(&c)?, o);
        if let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = self.node(m, e, &c, o)?;
        self.cache.insert(key, r.clone());
        Ok(r)
    }

    fn field<'a>(c: &Ctor<'a>, i: usize) -> R<B<'a>> {
        c.get(i).ok_or(Stop)
    }

    fn node<A: Alloc>(&mut self, m: &mut A, e: B<'_>, c: &Ctor<'_>, o: u64) -> R<Val> {
        match c.tag() {
            SORT | CONST if matches!(self.leaf, Leaf::Given { .. }) => {
                let Leaf::Given { rs } = self.leaf else { return Err(Stop) };
                let r = rs.get(self.next).ok_or(Stop)?.val();
                self.next += 1;
                Ok(r)
            }
            tag::BVAR if matches!(self.leaf, Leaf::Given { .. }) => Ok(e.val()),
            tag::BVAR => {
                let i = Self::field(c, 0)?.small_nat().ok().flatten().ok_or(Stop)?;
                match self.leaf {
                    Leaf::Instantiate { subst, rev } => {
                        let n = subst.len() as u64;
                        if i < o {
                            Ok(e.val())
                        } else if i < o + n {
                            let k = (i - o) as usize;
                            let v = if rev { subst[subst.len() - 1 - k] } else { subst[k] };
                            lift(m, v, 0, o)
                        } else {
                            bvar(m, i - n)
                        }
                    }
                    Leaf::Lift { s, d } => {
                        if i >= s + o {
                            bvar(m, i + d)
                        } else {
                            Ok(e.val())
                        }
                    }
                    Leaf::Given { .. } => Ok(e.val()),
                }
            }
            tag::APP => {
                let (f, a) = (Self::field(c, 0)?, Self::field(c, 1)?);
                let (fc, ac) = (f.as_ctor().ok_or(Stop)?, a.as_ctor().ok_or(Stop)?);
                let f2 = self.go(m, f, o)?;
                let a2 = self.go(m, a, o)?;
                if same(&f2, &fc)? && same(&a2, &ac)? {
                    m.forget(f2);
                    m.forget(a2);
                    return Ok(e.val());
                }
                let (df, da) = (data(&f2.as_ctor().ok_or(Stop)?)?, data(&a2.as_ctor().ok_or(Stop)?)?);
                let dep = depth(df).max(depth(da)) + 1;
                let r = range(df).max(range(da));
                let h = mix_hash32(df as u32, da as u32);
                let nd = flags(df | da) | h as u64 | dep.min(255) << 32 | r << 44;
                Ok(m.make(tag::APP, &nd.to_le_bytes(), [f2, a2]))
            }
            tag::LAM | tag::FORALL => {
                let (n, t, b) = (Self::field(c, 0)?, Self::field(c, 1)?, Self::field(c, 2)?);
                let (tc, bc) = (t.as_ctor().ok_or(Stop)?, b.as_ctor().ok_or(Stop)?);
                let t2 = self.go(m, t, o)?;
                let b2 = self.go(m, b, o + 1)?;
                if same(&t2, &tc)? && same(&b2, &bc)? {
                    m.forget(t2);
                    m.forget(b2);
                    return Ok(e.val());
                }
                let (dt, db) = (data(&t2.as_ctor().ok_or(Stop)?)?, data(&b2.as_ctor().ok_or(Stop)?)?);
                let seed = if c.tag() == tag::LAM { 29 } else { 31 };
                let h = mix_hash32(mix_hash32(seed, dt as u32), db as u32);
                let nd = mk_data(h, range(dt).max(range(db).saturating_sub(1)), depth(dt).max(depth(db)) + 1, flags(dt | db))?;
                let bi = *c.data().get(8).ok_or(Stop)?;
                let mut s = nd.to_le_bytes().to_vec();
                s.push(bi);
                Ok(m.make(c.tag(), &s, [n.val(), t2, b2]))
            }
            tag::LET => {
                let (n, t, v, b) = (Self::field(c, 0)?, Self::field(c, 1)?, Self::field(c, 2)?, Self::field(c, 3)?);
                let (tc, vc, bc) = (t.as_ctor().ok_or(Stop)?, v.as_ctor().ok_or(Stop)?, b.as_ctor().ok_or(Stop)?);
                let t2 = self.go(m, t, o)?;
                let v2 = self.go(m, v, o)?;
                let b2 = self.go(m, b, o + 1)?;
                if same(&t2, &tc)? && same(&v2, &vc)? && same(&b2, &bc)? {
                    m.forget(t2);
                    m.forget(v2);
                    m.forget(b2);
                    return Ok(e.val());
                }
                let dt = data(&t2.as_ctor().ok_or(Stop)?)?;
                let dv = data(&v2.as_ctor().ok_or(Stop)?)?;
                let db = data(&b2.as_ctor().ok_or(Stop)?)?;
                let nondep = *c.data().get(8).ok_or(Stop)?;
                let seed = if nondep != 0 { 41 } else { 37 };
                let h = mix_hash32(mix_hash32(mix_hash32(seed, dt as u32), dv as u32), db as u32);
                let r = range(dt).max(range(dv)).max(range(db).saturating_sub(1));
                let nd = mk_data(h, r, depth(dt).max(depth(dv)).max(depth(db)) + 1, flags(dt | dv | db))?;
                let mut s = nd.to_le_bytes().to_vec();
                s.push(nondep);
                Ok(m.make(tag::LET, &s, [n.val(), t2, v2, b2]))
            }
            tag::MDATA => {
                let (k, b) = (Self::field(c, 0)?, Self::field(c, 1)?);
                let bc = b.as_ctor().ok_or(Stop)?;
                let b2 = self.go(m, b, o)?;
                if same(&b2, &bc)? {
                    m.forget(b2);
                    return Ok(e.val());
                }
                let db = data(&b2.as_ctor().ok_or(Stop)?)?;
                let nd = mk_data(mix_hash32(19, db as u32), range(db), depth(db) + 1, flags(db))?;
                Ok(m.make(tag::MDATA, &nd.to_le_bytes(), [k.val(), b2]))
            }
            tag::PROJ => {
                let (s, i, b) = (Self::field(c, 0)?, Self::field(c, 1)?, Self::field(c, 2)?);
                let bc = b.as_ctor().ok_or(Stop)?;
                let b2 = self.go(m, b, o)?;
                if same(&b2, &bc)? {
                    m.forget(b2);
                    return Ok(e.val());
                }
                let db = data(&b2.as_ctor().ok_or(Stop)?)?;
                let hs = name_hash(s)?;
                let hi = i.small_nat().ok().flatten().ok_or(Stop)?;
                let h = mix_hash32(mix_hash(23, mix_hash(hs, hi)) as u32, db as u32);
                let nd = mk_data(h, range(db), depth(db) + 1, flags(db))?;
                Ok(m.make(tag::PROJ, &nd.to_le_bytes(), [s.val(), i.val(), b2]))
            }
            _ => Ok(e.val()),
        }
    }
}

/// `Name.hash`: kept in the name, except for the anonymous one.
fn name_hash(n: B<'_>) -> R<u64> {
    if n.as_enum() == Some(0) || n.as_nat() == Some(0) {
        return Ok(1723);
    }
    let c = n.as_ctor().ok_or(Stop)?;
    if c.len() == 0 {
        return Ok(1723);
    }
    read_bytes(c.data(), 0, 8).map_err(|_| Stop)
}
