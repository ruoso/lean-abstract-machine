//! A second implementation of the abstract machine, to run the same programs faster.
//!
//! The program is an image, which `lean-machine-dev --image=PATH` writes. It can print, and write the
//! files that `--olean=PATH` and the like open for it. It has no other contact with the outside, except that the
//! files it imports are read when it first uses what is in them.

#![forbid(unsafe_code)]

use lean_machine_runtime::image::{self, Reader};
use lean_machine_runtime::run::{Cell, Machine, Stop};
use lean_machine_runtime::val::{Ctor, Trap, Val};
use lean_machine_runtime::{arguments, fail, olean, input, prim, with_stack, Outputs};
use std::time::Instant;

const USAGE: &str = "usage: lean-machine-interp IMAGE [FILE [MODULE]] [--olean=PATH] [--ilean=PATH] [--c=PATH] [--export=PATH] [--ask] [--sandbox=MODE] [--trace] [--at=N]
       lean-machine-interp --prims PATH
       lean-machine-interp --sandbox=MODE --sandbox-test=open|socket|exec|fork";

fn main() {
    with_stack(None, || {
        let args: Vec<String> = std::env::args().skip(1).collect();
        command(&args).unwrap_or_else(|e| fail(&e))
    })
}

fn command(args: &[String]) -> Result<i32, String> {
    let read = |p: &str| std::fs::read(p).map_err(|e| format!("{p}: {e}"));
    if let [flag, path] = args {
        if flag == "--prims" {
            return prims(&read(path)?);
        }
    }
    // The sandbox must end the program when it tries this.
    if let Some(call) = args.iter().find_map(|a| a.strip_prefix("--sandbox-test=")) {
        lean_machine_runtime::lock();
        println!("{}", sandbox::forbidden(call));
        return Ok(1);
    }
    let trace = args.iter().any(|a| a == "--trace");
    let mut stops = vec![];
    for a in args {
        if let Some(n) = a.strip_prefix("--at=") {
            stops.push(n.parse::<u64>().map_err(|e| format!("{a}: {e}"))?);
        } else if a.starts_with("--") && a != "--trace" && !Outputs::is_option(a) && !lean_machine_runtime::ask_option(a) && lean_machine_runtime::sandbox_option(a).transpose()?.is_none() {
            return Err(USAGE.into());
        }
    }
    stops.sort();
    let names: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    let (path, rest) = names.split_first().ok_or(USAGE)?;
    let input = input(rest)?.ok_or(USAGE)?;

    let t = Instant::now();
    let bytes = read(path)?;
    let mut image = Reader::new(&bytes).image().map_err(|e| format!("{path}: {e}"))?;
    let prog = std::mem::take(&mut image.program);
    eprintln!("{} functions, {} instructions in {} ms", prog.fns.len(), prog.code.len(), t.elapsed().as_millis());
    let t = Instant::now();
    let (files, outputs) = Outputs::open(args)?;
    let (args, ids) = arguments(&image, input, None, 1, &outputs)?;
    eprintln!("files opened in {} ms", t.elapsed().as_millis());
    lean_machine_runtime::lock();

    let t = Instant::now();
    let mut m = Machine::new(&prog, ids);
    m.files = files;
    let mut stop = m.start(image.start, args).err();
    for n in stops.iter() {
        if stop.is_none() {
            stop = match m.run(*n) {
                Stop::Limit => None,
                s => Some(s),
            };
            eprintln!("--- after {} steps, {} allocations", m.steps, m.ids - ids);
            m.trace(&m.thread, Some(m.pc));
        }
    }
    if !stops.is_empty() {
        m.files.finish(false)?;
        return Ok(0);
    }
    let stop = stop.unwrap_or_else(|| m.run(u64::MAX));
    m.flush();
    m.write_count();
    m.files.finish(matches!(&stop, Stop::Finish(v) if v.branch() == Ok(0)))?;
    // The last step, which ends the run, is not counted.
    let (steps, ms) = (m.steps - 1, t.elapsed().as_millis());
    match stop {
        Stop::Finish(v) => {
            eprintln!("finished after {steps} steps, {ms} ms: {}", m.show(&v, 3));
            // Those that the program made, not those of its arguments.
            eprintln!("finished, {} allocations", m.ids - ids);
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

/// Whether two results are the same, including their allocation numbers if `exact`. Objects of a
/// file have the allocation numbers of their places in it, and the constructors without fields in it
/// are natural numbers.
fn same(a: &Val, b: &Val, exact: bool) -> bool {
    let (a, b) = (&*a.view(), &*b.view());
    let all = |a: &[Val], b: &[Val]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b, exact));
    if let (Some(a), Some(b)) = (a.as_num(), b.as_num()) {
        return a == b;
    }
    match (a, b) {
        (Val::Erased(_), Val::Erased(_)) => true,
        (Val::Nat(a), Val::Nat(b)) => a == b,
        (Val::Enum(a), Val::Nat(b)) | (Val::Nat(a), Val::Enum(b)) => !exact && a == b,
        (Val::BigNat(a), Val::BigNat(b)) => a == b,
        (Val::Int(a), Val::Int(b)) => a == b,
        (Val::BigInt(a), Val::BigInt(b)) => a == b,
        (Val::Float(a), Val::Float(b)) => a == b,
        (Val::Float32(a), Val::Float32(b)) => a == b,
        (Val::Enum(a), Val::Enum(b)) => a == b,
        (Val::Str(a), Val::Str(b)) => a == b,
        (Val::Array(a), Val::Array(b)) => all(a, b),
        (Val::Bytes(a), Val::Bytes(b)) => a == b,
        _ => match (a.as_ctor(), b.as_ctor()) {
            (Some(h), Some(k)) => {
                let fields = |c: Ctor| (0..c.len()).map(|i| c.field(i).val()).collect::<Vec<_>>();
                h.tag == k.tag && (!exact || h.id == k.id) && h.data == k.data && all(&fields(h), &fields(k))
            }
            _ => false,
        },
    }
}

/// The same values in a file, as Lean writes them, those that can be. What they share, they share there.
fn later(vs: &[Val]) -> Vec<Val> {
    let Some(file) = olean::written(&Val::array(vs.to_vec())) else { return vs.to_vec() };
    let Ok(xs) = file.as_array() else { return vs.to_vec() };
    // Words stay as they are: in a file they would be natural numbers.
    vs.iter().zip(xs.iter()).map(|(v, x)| if v.is_flat() { v.clone() } else { x.val() }).collect()
}

/// Do the operations give the results that Lean wrote? Also for arguments from a file.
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
        let run = |args: &[Val]| {
            if p.consumes() {
                prim::consume(p, &mut args.to_vec())
            } else {
                prim::look(p, &args.iter().collect::<Vec<_>>())
            }
        };
        let right = |got: &Result<Val, Trap>, exact: bool| match (got, &want) {
            (Ok(a), Ok(b)) => same(a, b, exact),
            (Err(a), Err(b)) => &format!("{a:?}") == b,
            _ => false,
        };
        n += 1;
        let mut got = run(&args);
        let mut ok = right(&got, true);
        if ok {
            got = run(&later(&args));
            ok = right(&got, false);
        }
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
