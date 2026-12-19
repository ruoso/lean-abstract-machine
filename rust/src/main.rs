//! A second implementation of the abstract machine, to run the same programs faster.
//!
//! The program is an image, which `leanmachine --image=PATH` writes. It can print, and has no
//! other contact with the outside: the files it imports are read before it starts.

#![forbid(unsafe_code)]

mod big;
mod image;
mod olean;
mod prim;
mod run;
mod val;

use image::Reader;
use run::{Cell, Machine, Stop};
use std::time::Instant;
use val::{Trap, Val};

const USAGE: &str = "usage: lean-machine IMAGE [FILE [MODULE]] [--trace] [--at=N]
       lean-machine --prims PATH";

/// Enough for the recursion that frees a list of tens of millions of elements. Only what is
/// used takes memory.
const STACK: usize = 4 << 30;

fn main() {
    let run = std::thread::Builder::new().stack_size(STACK).spawn(|| {
        let args: Vec<String> = std::env::args().skip(1).collect();
        let code = match command(&args) {
            Ok(code) => code,
            Err(e) => {
                eprintln!("{e}");
                2
            }
        };
        // Without freeing what the program left.
        std::process::exit(code)
    });
    match run {
        Ok(t) => drop(t.join()),
        Err(e) => eprintln!("cannot start: {e}"),
    }
    std::process::exit(2)
}

fn command(args: &[String]) -> Result<i32, String> {
    let read = |p: &str| std::fs::read(p).map_err(|e| format!("{p}: {e}"));
    if let [flag, path] = args {
        if flag == "--prims" {
            return prims(&read(path)?);
        }
    }
    let trace = args.iter().any(|a| a == "--trace");
    let mut stops = vec![];
    for a in args {
        if let Some(n) = a.strip_prefix("--at=") {
            stops.push(n.parse::<u64>().map_err(|e| format!("{a}: {e}"))?);
        } else if a.starts_with("--") && a != "--trace" {
            return Err(USAGE.into());
        }
    }
    stops.sort();
    let names: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    let (path, input) = match names[..] {
        [p] => (p, String::new()),
        [p, f] => (p, text(read(f)?)?),
        [p, f, m] => (p, format!("{m}\n{}", text(read(f)?)?)),
        _ => return Err(USAGE.into()),
    };

    let t = Instant::now();
    let bytes = read(path)?;
    let mut image = Reader::new(&bytes).image().map_err(|e| format!("{path}: {e}"))?;
    let prog = std::mem::take(&mut image.program);
    eprintln!("{} functions, {} instructions in {} ms", prog.fns.len(), prog.code.len(), t.elapsed().as_millis());
    let t = Instant::now();
    let mut ids = 0;
    let files = olean::files(&image.files, &mut ids)?;
    let mut args = vec![Val::str(input)];
    let mut reader = Reader::new(&image.args);
    reader.ids = ids;
    let n = reader.u64()?;
    if !files.is_empty() || n > 0 {
        args.push(Val::array(files));
    }
    for _ in 0..n {
        args.push(reader.val()?);
    }
    drop(reader);
    ids += image.ids;
    eprintln!("{ids} objects loaded in {} ms", t.elapsed().as_millis());

    let t = Instant::now();
    let mut m = Machine::new(&prog, ids);
    let mut stop = m.start(image.start, args).err();
    for n in stops.iter() {
        if stop.is_none() {
            stop = match m.run(*n) {
                Stop::Limit => None,
                s => Some(s),
            };
            eprintln!("--- after {} steps, {} allocations", m.steps, m.ids);
            m.trace(&m.thread, Some(m.pc));
        }
    }
    if !stops.is_empty() {
        return Ok(0);
    }
    let stop = stop.unwrap_or_else(|| m.run(u64::MAX));
    m.flush();
    // The last step, which ends the run, is not counted.
    let (steps, ms) = (m.steps - 1, t.elapsed().as_millis());
    match stop {
        Stop::Finish(v) => {
            eprintln!("finished after {steps} steps, {ms} ms: {}", m.show(&v, 3));
            // The result of an `IO` action: the first constructor means success.
            Ok(if v.branch() == Ok(0) { 0 } else { 1 })
        }
        Stop::Trap(e) => {
            eprintln!("trap after {steps} steps, {ms} ms: {e:?}");
            if trace && e == Trap::deadlock {
                for (i, c) in m.cells.iter().enumerate() {
                    if let Cell::Pending(ws) = c {
                        for w in ws {
                            eprintln!("--- waiting for cell {i}:");
                            m.trace(w, None);
                        }
                    }
                }
            } else if trace {
                m.trace(&m.thread, Some(m.pc - 1));
            }
            Ok(1)
        }
        Stop::Limit => Err("too many steps".into()),
    }
}

fn text(b: Vec<u8>) -> Result<String, String> {
    String::from_utf8(b).map_err(|e| e.to_string())
}

/// Whether two results are the same, including their allocation numbers.
fn same(a: &Val, b: &Val) -> bool {
    let all = |a: &[Val], b: &[Val]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b));
    match (a, b) {
        (Val::Erased, Val::Erased) => true,
        (Val::Nat(a), Val::Nat(b)) => a == b,
        (Val::BigNat(a), Val::BigNat(b)) => a == b,
        (Val::Int(a), Val::Int(b)) => a == b,
        (Val::BigInt(a), Val::BigInt(b)) => a == b,
        (Val::UInt(s, a), Val::UInt(t, b)) => s == t && a == b,
        (Val::Float(a), Val::Float(b)) => a == b,
        (Val::Float32(a), Val::Float32(b)) => a == b,
        (Val::Enum(a), Val::Enum(b)) => a == b,
        (Val::Str(a), Val::Str(b)) => a == b,
        (Val::Array(a), Val::Array(b)) => all(a, b),
        (Val::Bytes(a), Val::Bytes(b)) => a == b,
        _ => match (a.parts(), b.parts()) {
            (Some((h, fs)), Some((k, gs))) => {
                h.tag() == k.tag() && h.id() == k.id() && h.scalars.bytes() == k.scalars.bytes() && all(fs, gs)
            }
            _ => false,
        },
    }
}

/// Do the operations give the results that Lean wrote?
fn prims(bytes: &[u8]) -> Result<i32, String> {
    let prog = image::Program::default();
    let m = Machine::new(&prog, 0);
    let mut r = Reader::new(bytes);
    let (mut n, mut bad) = (0, 0);
    while r.byte()? == 1 {
        r.seen.clear();
        let p = r.prim()?;
        let args = (0..r.u64()?).map(|_| r.val()).collect::<Result<Vec<_>, _>>()?;
        r.seen.clear();
        let want = if r.byte()? == 1 { Ok(r.val()?) } else { Err(r.str()?.to_string()) };
        let got = if p.consumes() {
            prim::consume(p, &mut args.clone())
        } else {
            prim::look(p, &args.iter().collect::<Vec<_>>())
        };
        n += 1;
        let ok = match (&got, &want) {
            (Ok(a), Ok(b)) => same(a, b),
            (Err(a), Err(b)) => &format!("{a:?}") == b,
            _ => false,
        };
        if !ok {
            bad += 1;
            if bad <= 40 {
                let show = |v: &Val| m.show(v, 3);
                let args: Vec<String> = args.iter().map(show).collect();
                eprintln!("{p:?} {}: {:?}, but Lean has {:?}", args.join(", "), got.as_ref().map(show), want.as_ref().map(show));
            }
        }
    }
    println!("{n} cases, {bad} different");
    Ok((bad > 0) as i32)
}
