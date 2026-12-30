//! Reads what `LeanMachine/Image.lean` writes, and turns each function into a flat list of
//! instructions.
//!
//! A step of the machine is one instruction, except where `run.rs` says otherwise, so both
//! implementations count the same number of steps. All that can be checked before running is
//! checked here: variables, join points, known functions and their number of parameters.

use crate::prim::{self, Prim};
use crate::val::*;
use std::collections::HashMap;

/// A use of a binding: its number within the function times two, plus one for the last use.
pub type Use = u32;

/// `args` and `n` are a range of `Program::uses`.
#[derive(Clone, Copy, Debug)]
pub enum Instr {
    Lit(u32),
    /// The literals that need no memory.
    Nat(u64),
    UInt(Ty, u64),
    Enum(u32),
    Erased,
    Ctor { tag: u16, n: u16, scalars: u16, args: u32 },
    Proj { i: u32, x: Use },
    GetScalar { ty: Ty, word: u16, offset: u16, x: Use },
    GetFloat { word: u16, offset: u16, x: Use },
    Prim1(Prim, Use),
    Prim2(Prim, Use, Use),
    Prim3(Prim, Use, Use, Use),
    PrimN { p: Prim, n: u16, args: u32 },
    Consume { p: Prim, n: u16, args: u32 },
    ArrGetD(Use, Use, Use),
    Unbox(Ty, Use),
    Call { tail: bool, n: u16, f: u32, args: u32 },
    Pap { n: u16, f: u32, args: u32 },
    Apply { tail: bool, n: u16, x: Use, args: u32 },
    Const { tail: bool, f: u32 },
    SetConst { f: u32, x: Use },
    Sys { op: Sys, n: u16, args: u32 },
    Force { tail: bool, x: Use },
    Wait { tail: bool, x: Use },
    Thread,
    Ret(Use),
    Drop(u32),
    SetField { x: u32, i: u32, y: Use },
    SetScalar { width: u8, word: u16, offset: u16, x: u32, y: Use },
    SetTag { x: u32, tag: u16 },
    /// Declares a join point: goes past its code.
    Join(u32),
    Jmp { n: u16, depth: u32, target: u32, args: u32 },
    /// `table` is a position in `Program::tables`: the number of entries, the default, and then
    /// the target for each tag.
    Case { x: u32, table: u32 },
    Trap(u32),
}

const _: () = assert!(std::mem::size_of::<Instr>() == 16);
pub const NOWHERE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Sys {
    MkRef,
    GetRef,
    SetRef,
    TakeRef,
    SwapRef,
    MkThunk,
    ThunkPure,
    Addr,
    ThreadSpawn,
    ThreadPure,
    ThreadMap,
    ThreadBind,
    ThreadMapIO,
    ThreadBindIO,
    ThreadState,
    NewCell,
    ResolveCell,
    Output,
    Panic,
    Initializing,
    EndInit,
    MkCtor,
    WriteFile,
    AskFile,
    FindFunction,
    Instantiate,
    Leaves,
    ReplaceLeaves,
    CacheFind,
    CacheAdd,
}

const SYS: [Sys; 30] = {
    use Sys::*;
    [
        MkRef, GetRef, SetRef, TakeRef, SwapRef, MkThunk, ThunkPure, Addr, ThreadSpawn, ThreadPure, ThreadMap,
        ThreadBind, ThreadMapIO, ThreadBindIO, ThreadState, NewCell, ResolveCell, Output, Panic, Initializing,
        EndInit, MkCtor, WriteFile, AskFile, FindFunction, Instantiate, Leaves, ReplaceLeaves, CacheFind, CacheAdd,
    ]
};

#[derive(Default)]
pub struct Program {
    pub code: Vec<Instr>,
    pub uses: Vec<Use>,
    pub lits: Vec<Val>,
    pub tables: Vec<u32>,
    pub traps: Vec<Trap>,
    /// Where each function starts, and how many parameters it has.
    pub fns: Vec<(u32, u32)>,
    pub names: Vec<Rc<str>>,
    /// The functions by name: see `functions.rs`.
    pub functions: Vec<u8>,
}

pub struct Image {
    pub program: Program,
    pub start: u32,
    /// Where each file is, and what the program calls it.
    pub files: Vec<Vec<(String, String)>>,
    /// How many allocation numbers `args` uses.
    pub ids: u64,
    /// The arguments, still encoded.
    pub args: Vec<u8>,
}

/// The positions of functions by their numbers.
pub type Index = HashMap<u32, u32, std::hash::BuildHasherDefault<Spread>>;

/// For numbers that come from hashes already, or allocation numbers, which nobody outside chooses:
/// this only has to spread them over all the bits.
#[derive(Default)]
pub struct Spread(u64);

/// Maps and sets keyed by such numbers.
pub(crate) type SpreadMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<Spread>>;
pub(crate) type SpreadSet<K> = std::collections::HashSet<K, std::hash::BuildHasherDefault<Spread>>;

impl std::hash::Hasher for Spread {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u32(b as u32)
        }
    }
    fn write_u32(&mut self, n: u32) {
        self.0 = (self.0 ^ n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(26) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
}

pub struct Reader<'a> {
    pub b: &'a [u8],
    pub p: usize,
    /// Objects already read, by allocation number.
    pub seen: HashMap<u64, Val>,
    /// Added to allocation numbers.
    pub ids: u64,
    /// The position of each function, if the image has them by another number.
    pub fns: Option<&'a Index>,
}

pub type Read<T> = Result<T, String>;

impl<'a> Reader<'a> {
    pub fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b, p: 0, seen: HashMap::new(), ids: 0, fns: None }
    }
    pub fn byte(&mut self) -> Read<u8> {
        let b = *self.b.get(self.p).ok_or("the image ends too early")?;
        self.p += 1;
        Ok(b)
    }
    pub fn nat(&mut self) -> Read<Val> {
        // Numbers of up to 63 bits, which is nearly all of them, without allocating.
        let (start, mut x) = (self.p, 0u64);
        for k in 0..9 {
            let b = self.byte()?;
            x |= ((b & 127) as u64) << (7 * k);
            if b < 128 {
                return Ok(Val::Nat(x));
            }
        }
        self.p = start;
        let (mut digits, mut bit) = (vec![0u64], 0usize);
        loop {
            let b = self.byte()?;
            let x = (b & 127) as u64;
            if digits.len() <= bit / 64 {
                digits.push(0);
            }
            digits[bit / 64] |= x << (bit % 64);
            if bit % 64 > 57 {
                digits.push(x >> (64 - bit % 64));
            }
            bit += 7;
            if b < 128 {
                return Ok(Val::big_nat(crate::big::norm(digits)));
            }
        }
    }
    pub fn u64(&mut self) -> Read<u64> {
        let b = self.byte()?;
        if b < 128 {
            return Ok(b as u64);
        }
        self.p -= 1;
        match self.nat()?.v() {
            V::Nat(n) => Ok(n),
            _ => Err("a number is too large".into()),
        }
    }
    fn small<T: TryFrom<u64>>(&mut self) -> Read<T> {
        T::try_from(self.u64()?).map_err(|_| "a number is too large".into())
    }
    fn raw(&mut self) -> Read<&'a [u8]> {
        let n: usize = self.small()?;
        let end = self.p.checked_add(n).ok_or("bad length")?;
        let b = self.b.get(self.p..end).ok_or("the image ends too early")?;
        self.p = end;
        Ok(b)
    }
    pub fn str(&mut self) -> Read<&'a str> {
        std::str::from_utf8(self.raw()?).map_err(|e| e.to_string())
    }
    fn all<T>(&mut self, f: impl Fn(&mut Self) -> Read<T>) -> Read<Vec<T>> {
        let n: usize = self.small()?;
        (0..n).map(|_| f(self)).collect()
    }
    fn ty(&mut self) -> Read<Ty> {
        prim::ty(self.byte()?).ok_or("unknown type".into())
    }
    pub fn prim(&mut self) -> Read<Prim> {
        let (n, a, b) = (self.byte()?, self.byte()?, self.byte()?);
        Prim::decode(n, a, b).ok_or(format!("unknown operation {n} {a} {b}"))
    }
    pub fn val(&mut self) -> Read<Val> {
        Ok(match self.byte()? {
            0 => self.nat()?,
            1 => {
                let neg = self.byte()? == 1;
                match self.nat()?.v() {
                    V::Nat(n) => Val::big_int(neg, crate::big::norm(vec![n])),
                    V::BigNat(b) => Val::big_int(neg, b.clone()),
                    _ => return Err("bad integer".into()),
                }
            }
            2 => {
                let ty = self.ty()?;
                Val::num(ty, self.u64()?)
            }
            3 => Val::Float(self.u64()?),
            4 => Val::Float32(self.small::<u32>()? as u64),
            5 => {
                let tag: u16 = self.small()?;
                let id = self.u64()?;
                // Up to 8 fields, which `Val::ctor` keeps in place, are read without a vector.
                let n: usize = self.small()?;
                let mut few: [Val; 8] = Default::default();
                let mut many = vec![];
                for i in 0..n {
                    let v = self.val()?;
                    if n <= few.len() { few[i] = v } else { many.push(v) }
                }
                let scalars = self.raw()?;
                if n == 0 && scalars.is_empty() && id == 0 {
                    return Ok(Val::Enum(tag as u64));
                }
                // As in Lean's runtime, which has no larger objects of constructors.
                if tag as u32 > crate::val::PROMISE || n > 255 {
                    return Err(format!("a constructor with tag {tag} and {n} fields"));
                }
                let number = if id == 0 { 0 } else { id + self.ids };
                let head = Head::new(tag as u32, number, Scalars::of(scalars));
                let mut many = many.into_iter();
                let v = Val::ctor(head, n, |i| if n <= few.len() { std::mem::take(&mut few[i]) } else { many.next().unwrap_or_default() });
                if id != 0 {
                    self.seen.insert(id, v.clone());
                }
                v
            }
            6 => {
                let f: u32 = self.small()?;
                let f = match self.fns {
                    Some(fns) => *fns.get(&f).ok_or("a closure of an unknown function")?,
                    None => f,
                };
                Val::Clo(Clo { f, args: self.all(Self::val)?.into() })
            }
            7 => Val::ERASED,
            8 => Val::str(self.str()?.to_string()),
            9 => Val::array(self.all(Self::val)?),
            10 => Val::Bytes(self.raw()?.to_vec()),
            11 => {
                let id = self.u64()?;
                self.seen.get(&id).cloned().ok_or("unknown object")?
            }
            k => return Err(format!("unknown kind of value {k}")),
        })
    }

    pub fn image(mut self) -> Read<Image> {
        const MAGIC: &[u8] = b"LEANMACHINE 1\n";
        if !self.b.starts_with(MAGIC) {
            return Err("not an image".into());
        }
        self.p = MAGIC.len();
        let mut p = Program { fns: self.all(|r| Ok((0, r.small()?)))?, ..Program::default() };
        for f in 0..p.fns.len() {
            p.fns[f].0 = p.code.len() as u32;
            let depth = p.fns[f].1;
            self.body(&mut p, depth, &mut vec![])?;
        }
        p.names = self.all(|r| Ok(Rc::from(r.str()?)))?;
        let start = self.small()?;
        let files = self.all(|r| r.all(|r| Ok((r.str()?.to_string(), r.str()?.to_string()))))?;
        let ids = self.u64()?;
        p.functions = self.raw()?.to_vec();
        Ok(Image { program: p, start, files, ids, args: self.b[self.p..].to_vec() })
    }

    /// Uses of variables below `depth`, in the order in which they are read. If one is used
    /// several times, only the last of those may take its value.
    fn uses(&mut self, n: usize, depth: u32) -> Read<Option<Vec<Use>>> {
        let mut xs: Vec<Use> = (0..n).map(|_| self.small()).collect::<Read<_>>()?;
        for i in 0..n {
            if xs[i + 1..].iter().any(|y| y >> 1 == xs[i] >> 1) {
                for j in i + 1..n {
                    if xs[j] >> 1 == xs[i] >> 1 {
                        xs[j] |= xs[i] & 1;
                    }
                }
                xs[i] &= !1;
            }
        }
        Ok(xs.iter().all(|x| x >> 1 < depth).then_some(xs))
    }

    /// The code of a body with `depth` bindings, where `joins` are the join points in scope: how
    /// many bindings and parameters each has, and where it starts.
    fn body(&mut self, p: &mut Program, mut depth: u32, joins: &mut Vec<(u32, u32, u32)>) -> Read<()> {
        fn trap(p: &mut Program, t: Trap) -> Instr {
            p.traps.push(t);
            Instr::Trap(p.traps.len() as u32 - 1)
        }
        fn list(p: &mut Program, xs: &[Use]) -> Read<(u16, u32)> {
            p.uses.extend(xs);
            let n = u16::try_from(xs.len()).map_err(|_| "too many arguments")?;
            Ok((n, (p.uses.len() - xs.len()) as u32))
        }
        loop {
            match self.byte()? {
                0 => {
                    let i = match self.uses(1, depth)? {
                        Some(x) => Instr::Ret(x[0]),
                        None => trap(p, Trap::unboundVar),
                    };
                    p.code.push(i);
                    return Ok(());
                }
                1 => {
                    let at = p.code.len();
                    let i = self.expr(p, depth)?;
                    let i = i.unwrap_or_else(|t| trap(p, t));
                    p.code.push(i);
                    // Is the result what the function returns?
                    if self.b.get(self.p) == Some(&0) {
                        let here = self.p;
                        self.p += 1;
                        let x: Use = self.small()?;
                        self.p = here;
                        if x >> 1 == depth {
                            match &mut p.code[at] {
                                Instr::Call { tail, .. }
                                | Instr::Apply { tail, .. }
                                | Instr::Const { tail, .. }
                                | Instr::Force { tail, .. }
                                | Instr::Wait { tail, .. } => *tail = true,
                                _ => {}
                            }
                        }
                    }
                    depth += 1;
                }
                2 => {
                    let x: u32 = self.small()?;
                    p.code.push(Instr::Drop(x));
                    if x >= depth {
                        return Err("a variable to drop is not bound".into());
                    }
                }
                3 => {
                    let (x, i) = (self.small()?, self.small()?);
                    let y = self.uses(1, depth)?;
                    let i = match y {
                        Some(y) if x < depth => Instr::SetField { x, i, y: y[0] },
                        _ => trap(p, Trap::unboundVar),
                    };
                    p.code.push(i);
                }
                4 => {
                    let (x, word, offset, width) = (self.small()?, self.small()?, self.small()?, self.small()?);
                    let y = self.uses(1, depth)?;
                    let i = match y {
                        Some(y) if x < depth => Instr::SetScalar { width, word, offset, x, y: y[0] },
                        _ => trap(p, Trap::unboundVar),
                    };
                    p.code.push(i);
                }
                5 => {
                    let (x, tag) = (self.small()?, self.small()?);
                    let i = if x < depth { Instr::SetTag { x, tag } } else { trap(p, Trap::unboundVar) };
                    p.code.push(i);
                }
                6 => {
                    let n: u32 = self.small()?;
                    let at = p.code.len();
                    p.code.push(Instr::Join(0));
                    self.body(p, depth + n, joins)?;
                    p.code[at] = Instr::Join(p.code.len() as u32);
                    joins.push((depth, n, at as u32 + 1));
                    let r = self.body(p, depth, joins);
                    joins.pop();
                    return r;
                }
                7 => {
                    let j: usize = self.small()?;
                    let n = self.small()?;
                    let ys = self.uses(n, depth)?;
                    let i = match (joins.iter().rev().nth(j), ys) {
                        (None, _) => trap(p, Trap::unknownJoin),
                        (_, None) => trap(p, Trap::unboundVar),
                        (Some((_, k, _)), Some(_)) if *k as usize != n => trap(p, Trap::arityMismatch),
                        (Some((depth, _, target)), Some(ys)) => {
                            let (n, args) = list(p, &ys)?;
                            Instr::Jmp { n, depth: *depth, target: *target, args }
                        }
                    };
                    p.code.push(i);
                    return Ok(());
                }
                8 => {
                    let x: u32 = self.small()?;
                    let at = p.code.len();
                    p.code.push(Instr::Case { x, table: 0 });
                    if x >= depth {
                        return Err("a variable to branch on is not bound".into());
                    }
                    let mut alts = vec![];
                    for _ in 0..self.small::<usize>()? {
                        alts.push((self.small::<u16>()?, p.code.len() as u32));
                        self.body(p, depth, joins)?;
                    }
                    let default = if self.byte()? == 1 {
                        let here = p.code.len() as u32;
                        self.body(p, depth, joins)?;
                        here
                    } else {
                        NOWHERE
                    };
                    let table = p.tables.len() as u32;
                    let n = alts.iter().map(|a| a.0 as usize + 1).max().unwrap_or(0);
                    p.tables.extend([n as u32, default]);
                    p.tables.resize(p.tables.len() + n, default);
                    for (tag, to) in alts.iter().rev() {
                        p.tables[table as usize + 2 + *tag as usize] = *to;
                    }
                    p.code[at] = Instr::Case { x, table };
                    return Ok(());
                }
                9 => {
                    let i = trap(p, Trap::unreachable);
                    p.code.push(i);
                    return Ok(());
                }
                10 => {
                    let s = self.str()?;
                    let i = trap(p, Trap::missing(Rc::from(s)));
                    p.code.push(i);
                    return Ok(());
                }
                k => return Err(format!("unknown instruction {k}")),
            }
        }
    }

    /// The instruction that evaluates an expression, or the trap it always ends in.
    fn expr(&mut self, p: &mut Program, depth: u32) -> Read<Res<Instr>> {
        macro_rules! uses {
            ($n:expr) => {{
                let n = $n;
                match self.uses(n, depth)? {
                    Some(xs) => xs,
                    None => return Ok(Err(Trap::unboundVar)),
                }
            }};
        }
        fn list(p: &mut Program, xs: &[Use]) -> Read<(u16, u32)> {
            p.uses.extend(xs);
            let n = u16::try_from(xs.len()).map_err(|_| "too many arguments")?;
            Ok((n, (p.uses.len() - xs.len()) as u32))
        }
        let fns = p.fns.len();
        Ok(Ok(match self.byte()? {
            0 => match self.val()? {
                v if let V::Nat(n) = v.v() => Instr::Nat(n),
                v if let V::Erased(_) = v.v() => Instr::Erased,
                v if let V::Enum(tag) = v.v() => Instr::Enum(tag as u32),
                v if v.as_num().is_some() => {
                    let (ty, n) = v.as_num().ok_or("not a number")?;
                    Instr::UInt(ty, n)
                }
                v => {
                    p.lits.push(v);
                    Instr::Lit(p.lits.len() as u32 - 1)
                }
            },
            1 => {
                let (tag, scalars) = (self.small()?, self.small()?);
                let xs = uses!(self.small()?);
                let (n, args) = list(p, &xs)?;
                Instr::Ctor { tag, n, scalars, args }
            }
            2 => {
                let i = self.small()?;
                Instr::Proj { i, x: uses!(1)[0] }
            }
            3 => {
                let (ty, word, offset) = (self.ty()?, self.small()?, self.small()?);
                Instr::GetScalar { ty, word, offset, x: uses!(1)[0] }
            }
            4 => {
                let (word, offset) = (self.small()?, self.small()?);
                Instr::GetFloat { word, offset, x: uses!(1)[0] }
            }
            5 => {
                let q = self.prim()?;
                let xs = uses!(self.small()?);
                if q.consumes() {
                    let (n, args) = list(p, &xs)?;
                    if n > 6 {
                        return Ok(Err(Trap::primArity));
                    }
                    return Ok(Ok(Instr::Consume { p: q, n, args }));
                }
                match xs[..] {
                    [x] => Instr::Prim1(q, x),
                    [x, y] => Instr::Prim2(q, x, y),
                    [x, y, z] => Instr::Prim3(q, x, y, z),
                    _ => {
                        let (n, args) = list(p, &xs)?;
                        Instr::PrimN { p: q, n, args }
                    }
                }
            }
            6 => {
                let xs = uses!(3);
                Instr::ArrGetD(xs[0], xs[1], xs[2])
            }
            7 => {
                let ty = self.ty()?;
                Instr::Unbox(ty, uses!(1)[0])
            }
            8 => {
                let f: u32 = self.small()?;
                let xs = uses!(self.small()?);
                match p.fns.get(f as usize) {
                    None => return Ok(Err(Trap::unknownFn)),
                    Some(d) if d.1 as usize != xs.len() => return Ok(Err(Trap::arityMismatch)),
                    _ => {}
                }
                let (n, args) = list(p, &xs)?;
                Instr::Call { tail: false, n, f, args }
            }
            9 => {
                let f: u32 = self.small()?;
                let xs = uses!(self.small()?);
                match p.fns.get(f as usize) {
                    None => return Ok(Err(Trap::unknownFn)),
                    Some(d) if d.1 as usize <= xs.len() => return Ok(Err(Trap::arityMismatch)),
                    _ => {}
                }
                let (n, args) = list(p, &xs)?;
                Instr::Pap { n, f, args }
            }
            10 => {
                // The function is read before the arguments.
                let x: Use = self.small()?;
                let here = self.p;
                let n: usize = self.small()?;
                let mut ys = uses!(n);
                let mut x = x;
                if x >> 1 >= depth {
                    return Ok(Err(Trap::unboundVar));
                }
                if let Some(y) = ys.iter_mut().rev().find(|y| **y >> 1 == x >> 1) {
                    *y |= x & 1;
                    x &= !1;
                }
                debug_assert!(here < self.p);
                let (n, args) = list(p, &ys)?;
                Instr::Apply { tail: false, n, x, args }
            }
            11 => {
                let f: u32 = self.small()?;
                match p.fns.get(f as usize) {
                    None => return Ok(Err(Trap::unknownFn)),
                    // It may still be given a value, as any function that an initializer sets.
                    Some(_) => Instr::Const { tail: false, f },
                }
            }
            12 => {
                let f: u32 = self.small()?;
                let x = uses!(1)[0];
                if f as usize >= fns {
                    return Err("an unknown constant is set".into());
                }
                Instr::SetConst { f, x }
            }
            13 => {
                let op = *SYS.get(self.byte()? as usize).ok_or("unknown operation on state")?;
                let xs = uses!(self.small()?);
                let (n, args) = list(p, &xs)?;
                if n > 3 {
                    return Ok(Err(Trap::primArity));
                }
                Instr::Sys { op, n, args }
            }
            14 => Instr::Force { tail: false, x: uses!(1)[0] },
            15 => Instr::Wait { tail: false, x: uses!(1)[0] },
            16 => Instr::Thread,
            17 => return Ok(Err(Trap::unsupported)),
            k => return Err(format!("unknown expression {k}")),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A natural number as the image writes it: 7 bits a byte, lowest first, with the top bit set
    /// on all but the last byte.
    fn enc(mut digits: Vec<u64>) -> Vec<u8> {
        let mut out = vec![];
        loop {
            let low = (digits.first().copied().unwrap_or(0) & 127) as u8;
            digits = crate::big::shr(&digits, 7);
            if digits.is_empty() {
                out.push(low);
                return out;
            }
            out.push(low | 128);
        }
    }

    fn nat(b: &[u8]) -> Read<Vec<u64>> {
        let v = Reader::new(b).nat()?;
        let mut small = [0];
        Ok(v.nat_digits(&mut small).map_err(|e| format!("{e:?}"))?.to_vec())
    }

    #[test]
    fn numbers_round_trip() {
        for digits in [vec![], vec![1], vec![127], vec![128], vec![300], vec![u64::MAX], vec![0, 1], vec![5, u64::MAX, 7],
            vec![(1 << 62) - 1], vec![1 << 62], vec![(1 << 63) - 1], vec![1 << 63]] {
            assert_eq!(nat(&enc(digits.clone())), Ok(digits.clone()), "{digits:?}");
        }
        for n in [0u64, 1, 127, 128, 16383, 16384, 1 << 40, u64::MAX] {
            assert_eq!(Reader::new(&enc(vec![n])).u64(), Ok(n));
        }
    }

    #[test]
    fn numbers_written_with_more_bytes_than_needed() {
        // Zeros in the high digits, past the bytes that small numbers take, and before.
        let mut long = vec![0x85];
        long.extend([0x80; 10]);
        long.push(0);
        for (b, n) in [(&[0x80, 0][..], vec![]), (&[0x81, 0x80, 0], vec![1]), (&long, vec![5])] {
            assert_eq!(nat(b), Ok(n.clone()), "{b:?}");
        }
    }

    #[test]
    fn a_number_too_large_for_u64_is_refused() {
        assert!(Reader::new(&enc(vec![0, 1])).u64().is_err());
    }

    #[test]
    fn truncated_input_is_refused() {
        assert!(Reader::new(&[]).byte().is_err());
        assert!(Reader::new(&[0x80]).nat().is_err());
        assert!(Reader::new(&[0xff, 0xff]).u64().is_err());
        // A string of 5 bytes, of which there are 3.
        assert!(Reader::new(&[5, b'a', b'b', b'c']).str().is_err());
        // A length that does not fit.
        assert!(Reader::new(&enc(vec![u64::MAX])).str().is_err());
    }

    #[test]
    fn strings() {
        let mut r = Reader::new(&[2, b'h', b'i', 0, 3, 0xe2, 0x82, 0xac]);
        assert_eq!(r.str(), Ok("hi"));
        assert_eq!(r.str(), Ok(""));
        assert_eq!(r.str(), Ok("€"));
        assert!(r.byte().is_err(), "all is read");
        assert!(Reader::new(&[2, 0xc3, 0x28]).str().is_err(), "not UTF-8");
    }

    #[test]
    fn an_empty_image_is_refused() {
        assert!(Reader::new(&[]).image().is_err());
    }
}
