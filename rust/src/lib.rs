//! The parts of the machine that its interpreter and compiled programs share.

#![forbid(unsafe_code)]

pub mod big;
pub mod image;
pub mod olean;
pub mod prim;
#[cfg(feature = "threads")]
pub mod rt;
#[cfg(feature = "threads")]
mod threads;
#[cfg(not(feature = "threads"))]
pub mod run;
pub mod val;

use val::Val;

/// Enough for the recursion that frees a list of tens of millions of elements. Only what is
/// used takes memory.
const STACK: usize = 4 << 30;

/// The files that a program can write. The host opens them before the run, and the program can only
/// name them by number. Those that it never writes are removed at the end.
#[derive(Default)]
pub struct Outputs {
    files: Vec<(String, std::fs::File, bool)>,
    /// The first write that failed. That is not the program's doing, so it doesn't stop it.
    failed: Option<String>,
}

/// What the program calls the files of a compiled module, which Lean writes for `out.olean`.
pub const OLEAN_PARTS: [&str; 5] = ["out.olean", "out.olean.server", "out.olean.private", "out.ir.sig", "out.ir"];

/// The other files that a compiler can write, as `lean -i` and `lean -c` do, and the export for
/// proof checkers, which goes to the standard output without this. The same as `outputNames` in
/// `LeanMachine/Compile.lean`.
pub const OTHER_OUTPUTS: [(&str, &str); 3] = [("--ilean=", "out.ilean"), ("--c=", "out.c"), ("--export=", "out.export")];

/// How much of a sandbox to run in, which `--sandbox=MODE` says.
static SANDBOX: std::sync::Mutex<Option<sandbox::Mode>> = std::sync::Mutex::new(None);
/// Whether the program is in its sandbox, and cannot remove files.
static LOCKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// What `enter` did, for `lock` to report.
static ENTERED: std::sync::Mutex<Option<Result<(), String>>> = std::sync::Mutex::new(None);

/// The mode of `--sandbox=MODE`, if `a` is that option.
pub fn sandbox_option(a: &str) -> Option<Result<sandbox::Mode, String>> {
    let m = a.strip_prefix("--sandbox=")?;
    Some(sandbox::Mode::parse(m).ok_or_else(|| format!("{a}: off, best or require")))
}

fn sandbox_mode() -> sandbox::Mode {
    *SANDBOX.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(|| {
        let modes = std::env::args().filter_map(|a| sandbox_option(&a)?.ok());
        modes.last().unwrap_or(sandbox::Mode::Off)
    })
}

/// The first step into the sandbox, while there is only one thread: see `rust/sandbox`.
fn enter_sandbox() {
    let mode = sandbox_mode();
    if mode == sandbox::Mode::Off {
        return;
    }
    let r = sandbox::enter();
    if let (Err(e), sandbox::Mode::Require) = (&r, mode) {
        fail(&format!("no sandbox: {e}"))
    }
    *ENTERED.lock().unwrap_or_else(|e| e.into_inner()) = Some(r);
}

/// The last step, once all that the program reads and writes is open. Says what it is in.
pub fn lock() {
    let mode = sandbox_mode();
    if mode == sandbox::Mode::Off {
        return;
    }
    let require = |r: Result<(), String>| match r {
        Err(e) if mode == sandbox::Mode::Require => fail(&format!("no sandbox: {e}")),
        r => r,
    };
    let entered = ENTERED.lock().unwrap_or_else(|e| e.into_inner()).take().unwrap_or(Err("not entered".into()));
    let root = match entered {
        Ok(()) => require(sandbox::empty_root()),
        Err(e) => Err(e),
    };
    let filter = require(sandbox::seccomp());
    LOCKED.store(filter.is_ok() || root.is_ok(), std::sync::atomic::Ordering::Relaxed);
    let say = |r: &Result<(), String>, what: &str| match r {
        Ok(()) => what.to_string(),
        Err(e) => format!("no {what} ({e})"),
    };
    eprintln!("sandbox: {}, {}", say(&root, "namespaces and an empty root"), say(&filter, "system calls filtered"));
}

/// Remove an output. In the sandbox, the host does it, when the program says so.
fn remove(path: &str) {
    use std::io::Write;
    if LOCKED.load(std::sync::atomic::Ordering::Relaxed) {
        let mut e = std::io::stderr().lock();
        let _ = write!(e, "\x01remove {}\n", path.len()).and_then(|_| e.write_all(path.as_bytes())).and_then(|_| e.flush());
    } else {
        let _ = std::fs::remove_file(path);
    }
}

/// The outputs of a run that has not ended.
static OPEN: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(vec![]);

/// Whether to ask the host for files, which `--ask` says. The program then writes each request to
/// the standard error, and reads the answer from the standard input. Without it, nothing is asked,
/// and there is no file to answer for.
static ASK: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Held from a request until its answer is read, so that threads take turns.
static ASKING: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Whether `a` is the option `--ask`, and if so, start asking.
pub fn ask_option(a: &str) -> bool {
    let is = a == "--ask";
    if is {
        ASK.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    is
}

/// What the host answers for a file: 0 for none, 1 for a directory, or 2 and the bytes of the file.
///
/// A request is the line `\x01ask N` and the N bytes of the path. An answer is a line with a number
/// N, and N bytes. A host that does not answer ends the program.
pub fn ask_file(path: &str) -> Vec<u8> {
    use std::io::{BufRead, Read, Write};
    if !ASK.load(std::sync::atomic::Ordering::Relaxed) {
        return vec![0];
    }
    let _turn = ASKING.lock().unwrap_or_else(|e| e.into_inner());
    let asked = {
        let mut e = std::io::stderr().lock();
        write!(e, "\x01ask {}\n", path.len()).and_then(|_| e.write_all(path.as_bytes())).and_then(|_| e.flush())
    };
    let mut input = std::io::stdin().lock();
    let mut line = vec![];
    let answer = asked.and_then(|_| input.read_until(b'\n', &mut line)).ok().and_then(|_| {
        let n: usize = std::str::from_utf8(line.strip_suffix(b"\n")?).ok()?.parse().ok()?;
        let mut b = vec![0; n];
        input.read_exact(&mut b).ok()?;
        Some(b).filter(|b| matches!(b.first(), Some(0 | 1)) && b.len() == 1 || b.first() == Some(&2))
    });
    answer.unwrap_or_else(|| fail(&format!("{path}: the host gave no answer")))
}

/// End the program because of something outside of it, such as a bad file, and leave no outputs.
pub fn fail(message: &str) -> ! {
    for path in OPEN.lock().unwrap_or_else(|e| e.into_inner()).drain(..) {
        remove(&path);
    }
    eprintln!("{message}");
    std::process::exit(2)
}

impl Outputs {
    /// Open the files that the options `--olean=PATH`, `--ilean=PATH`, `--c=PATH` and
    /// `--export=PATH` name, and say whether `a` is one of them. With `--olean`, also the other
    /// files that Lean writes with a compiled module. Also the names by which the program knows them.
    pub fn open(args: &[String]) -> Result<(Outputs, Vec<String>), String> {
        let mut files = vec![];
        let mut names = vec![];
        let mut add = |name: &str, p: String| -> Result<(), String> {
            let f = std::fs::File::create(&p).map_err(|e| format!("{p}: {e}"))?;
            OPEN.lock().unwrap_or_else(|e| e.into_inner()).push(p.clone());
            files.push((p, f, false));
            names.push(name.to_string());
            Ok(())
        };
        for a in args {
            if let Some(path) = a.strip_prefix("--olean=") {
                let stem = path.strip_suffix(".olean").ok_or_else(|| format!("{path}: not the name of an .olean file"))?;
                for name in OLEAN_PARTS {
                    add(name, format!("{stem}{}", &name[3..]))?;
                }
            }
        }
        for (option, name) in OTHER_OUTPUTS {
            for a in args {
                if let Some(path) = a.strip_prefix(option) {
                    add(name, path.to_string())?;
                }
            }
        }
        Ok((Outputs { files, failed: None }, names))
    }

    /// Whether `a` is an option of `open`.
    pub fn is_option(a: &str) -> bool {
        a.starts_with("--olean=") || OTHER_OUTPUTS.iter().any(|(o, _)| a.starts_with(o))
    }

    /// Write `bytes` at position `pos` of file `k`.
    pub fn write(&mut self, k: &Val, pos: &Val, bytes: &Val) -> val::Res<()> {
        use std::io::{Seek, SeekFrom, Write};
        let k = k.small_nat()?.filter(|k| (*k as usize) < self.files.len()).ok_or(val::Trap::outOfRange)?;
        let pos = pos.small_nat()?.ok_or(val::Trap::outOfRange)?;
        let bytes = bytes.as_bytes()?;
        let (path, f, written) = &mut self.files[k as usize];
        *written = true;
        if let Err(e) = f.seek(SeekFrom::Start(pos)).and_then(|_| f.write_all(bytes)) {
            self.failed.get_or_insert(format!("{path}: {e}"));
        }
        Ok(())
    }

    /// Remove the files that were not written, or all if the program did not succeed. Say whether
    /// all writes worked.
    pub fn finish(&mut self, success: bool) -> Result<(), String> {
        OPEN.lock().unwrap_or_else(|e| e.into_inner()).clear();
        for (path, _, written) in self.files.drain(..) {
            if !written || !success {
                remove(&path);
            }
        }
        self.failed.take().map_or(Ok(()), Err)
    }
}

/// The arguments that a program gets: the text `input`, and what the image has, if anything. Also
/// the last allocation number in them. `fns` is for `Reader`. Reading files may take several threads.
/// A compiler also gets the names of the files that it can write.
pub fn arguments(
    image: &image::Image,
    input: String,
    fns: Option<image::Index>,
    threads: usize,
    outputs: &[String],
) -> Result<(Vec<Val>, u64), String> {
    let mut ids = 0;
    let files = olean::files(&image.files, &mut ids, threads)?;
    let mut args = vec![Val::str(input)];
    let mut reader = image::Reader::new(&image.args);
    reader.ids = ids;
    reader.fns = fns;
    let n = reader.u64()?;
    if !files.is_empty() || n > 0 {
        args.push(Val::array(files));
    }
    for _ in 0..n {
        args.push(reader.val()?);
    }
    if n > 0 {
        args.push(Val::array(outputs.iter().map(|s| Val::str(s.clone())).collect()));
    }
    Ok((args, ids + image.ids))
}

/// The text for a program to work on: a file, after a line with the name of its module if given.
pub fn input(names: &[&String]) -> Result<Option<String>, String> {
    let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
    Ok(match names {
        [] => Some(String::new()),
        [f] => Some(read(f)?),
        [f, m] => Some(format!("{m}\n{}", read(f)?)),
        _ => None,
    })
}

/// How glibc should allocate, for a program that runs this many threads at the same time.
fn malloc(threads: usize) -> [(&'static str, String); 2] {
    // With as many heaps as threads, these still wait for each other sometimes.
    let heaps = if threads == 1 { 1 } else { 8 * threads };
    [("MALLOC_ARENA_MAX", heaps.to_string()), ("MALLOC_TOP_PAD_", "67108864".into())]
}

/// The processor that this program runs on.
#[cfg(target_os = "linux")]
fn processor() -> Option<String> {
    let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
    // The name of the program comes second, and may have spaces.
    stat.rsplit_once(')')?.1.split_whitespace().nth(36).map(String::from)
}

/// Start this program again with the settings in `malloc`, which are only read at the start.
/// If that fails, go on without.
///
/// A compiled program has many system threads, even if only one runs at a time. Then they all
/// run on the same processor. Otherwise the next one often starts on another, which takes longer
/// to wake up and has nothing in its cache.
#[cfg(target_os = "linux")]
fn restart(threads: Option<usize>) {
    use std::os::unix::process::CommandExt;
    let mut settings = malloc(threads.unwrap_or(1)).to_vec();
    settings.retain(|(k, _)| std::env::var_os(k).is_none());
    if !settings.is_empty() {
        if let Ok(exe) = std::env::current_exe() {
            let settings = || settings.iter().map(|(k, v)| (k, v));
            if let (Some(1), Some(p)) = (threads, processor()) {
                let mut taskset = std::process::Command::new("taskset");
                let _ = taskset.args(["-c", &p]).arg(&exe).args(std::env::args_os().skip(1)).envs(settings()).exec();
            }
            let _ = std::process::Command::new(exe).args(std::env::args_os().skip(1)).envs(settings()).exec();
        }
    }
}
#[cfg(not(target_os = "linux"))]
fn restart(_: Option<usize>) {}

/// Run `f` with a very large stack, and exit with the code it gives. A compiled program says how
/// many threads it runs at the same time.
pub fn with_stack(threads: Option<usize>, f: impl FnOnce() -> i32 + Send + 'static) -> ! {
    restart(threads);
    enter_sandbox();
    // Exit at once, without freeing what the program left.
    match std::thread::Builder::new().stack_size(STACK).spawn(move || std::process::exit(f())) {
        Ok(t) => drop(t.join()),
        Err(e) => eprintln!("cannot start: {e}"),
    }
    std::process::exit(2)
}
