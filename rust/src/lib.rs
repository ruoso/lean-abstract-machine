//! The parts of the machine that its interpreter and compiled programs share.

#![forbid(unsafe_code)]

/// Small objects in lists of free blocks of each thread: see `lean-machine-alloc`.
#[global_allocator]
static ALLOC: alloc::Small = alloc::Small;

pub mod big;
mod cache;
pub mod functions;
pub mod image;
mod instantiate;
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

/// What else can be done, when the system does not allow all of the sandbox.
const WITHOUT: &str = "\nOr run with less: --sandbox=best has what the system allows, which \
    can be the filter of system calls alone, and says what it has; --sandbox=off has no sandbox. For Lake, give \
    the same to scripts/sysroot.sh.";

/// The first step into the sandbox, while there is only one thread: see `rust/sandbox`.
fn enter_sandbox() {
    let mode = sandbox_mode();
    if mode == sandbox::Mode::Off {
        return;
    }
    let r = sandbox::enter();
    if let (Err(e), sandbox::Mode::Require) = (&r, mode) {
        fail(&format!("no sandbox: {e}{WITHOUT}"))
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
        Err(e) if mode == sandbox::Mode::Require => fail(&format!("no sandbox: {e}{WITHOUT}")),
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
        // Only the error: the advice is for a run that cannot start.
        Err(e) => format!("no {what} ({})", e.lines().next().unwrap_or_default()),
    };
    eprintln!("sandbox: {}, {}", say(&root, "namespaces and an empty root"), say(&filter, "system calls filtered"));
}

/// Remove an output. In the sandbox, the host does it, when the program says so.
fn remove(path: &str) {
    use std::io::Write;
    if LOCKED.load(std::sync::atomic::Ordering::Relaxed) {
        let mut e = std::io::stderr().lock();
        let _ = e.write_all(&frame("remove", path)).and_then(|_| e.flush());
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

/// Whether `a` is the option `--trust-files`, and if so, trust the compiled files that the program
/// reads: what their objects refer to is then not checked (`lean-machine-trust`). This has to be
/// before they are opened.
pub fn trust_option(a: &str) -> bool {
    let is = a == "--trust-files";
    if is {
        trust::files();
    }
    is
}

/// What the host answers for a file: 0 for none, 1 for a directory, or 2 and the bytes of the file.
///
/// A request is the line `\x01ask N` and the N bytes of the path. An answer is a line with a number
/// N, and N bytes. A host that does not answer ends the program.
pub fn ask_file(path: &str) -> Vec<u8> {
    use std::io::Write;
    if !ASK.load(std::sync::atomic::Ordering::Relaxed) {
        return vec![0];
    }
    let _turn = ASKING.lock().unwrap_or_else(|e| e.into_inner());
    let asked = {
        let mut e = std::io::stderr().lock();
        e.write_all(&frame("ask", path)).and_then(|_| e.flush())
    };
    let answer = asked.ok().and_then(|_| read_answer(&mut std::io::stdin().lock()));
    answer.unwrap_or_else(|| fail(&format!("{path}: the host gave no answer")))
}

/// What the program writes to the host: the line `\x01WHAT N`, then the N bytes of `path`.
fn frame(what: &str, path: &str) -> Vec<u8> {
    let mut b = format!("\x01{what} {}\n", path.len()).into_bytes();
    b.extend_from_slice(path.as_bytes());
    b
}

/// An answer of the host, if it is one: a line with a number N, then N bytes, the first of which is 0
/// or 1 alone, or 2 before the bytes of a file. It reads no more than N says, however large.
fn read_answer(input: &mut impl std::io::BufRead) -> Option<Vec<u8>> {
    use std::io::Read;
    let mut line = vec![];
    input.read_until(b'\n', &mut line).ok()?;
    let n: u64 = std::str::from_utf8(line.strip_suffix(b"\n")?).ok()?.parse().ok()?;
    let mut b = vec![];
    input.take(n).read_to_end(&mut b).ok()?;
    match b.first() {
        _ if b.len() as u64 != n => None,
        Some(0 | 1) if n == 1 => Some(b),
        Some(2) => Some(b),
        _ => None,
    }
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
    /// The outputs are kept only if the compiled files that the program read are still the same.
    pub fn finish(&mut self, success: bool) -> Result<(), String> {
        let changed = if success { olean::check().err() } else { None };
        let success = success && changed.is_none();
        OPEN.lock().unwrap_or_else(|e| e.into_inner()).clear();
        for (path, _, written) in self.files.drain(..) {
            if !written || !success {
                remove(&path);
            }
        }
        changed.or(self.failed.take()).map_or(Ok(()), Err)
    }
}

/// The arguments that a program gets: the text `input`, and what the image has, if anything.
/// `fns` is for `Reader`. Reading files may take several threads.
/// A compiler also gets the names of the files that it can write.
pub fn arguments(
    image: &image::Image,
    input: String,
    fns: Option<&image::Index>,
    threads: usize,
    outputs: &[String],
) -> Result<Vec<Val>, String> {
    let files = olean::files(&image.files, threads)?;
    let mut args = vec![Val::str(input)];
    let mut reader = image::Reader::new(&image.args);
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
    Ok(args)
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
fn malloc(threads: usize) -> [(&'static str, String); 3] {
    // With as many heaps as threads, these still wait for each other sometimes.
    let heaps = if threads == 1 { 1 } else { 8 * threads };
    [
        ("MALLOC_ARENA_MAX", heaps.to_string()),
        ("MALLOC_TOP_PAD_", "67108864".into()),
        // Each thread keeps up to 200 freed blocks of each size up to 512 bytes, instead of 7 up to
        // 1 KiB: almost every object is that small, and most are freed soon after they are made.
        ("GLIBC_TUNABLES", "glibc.malloc.tcache_count=200:glibc.malloc.tcache_max=512".into()),
    ]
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn requests_are_framed() {
        assert_eq!(frame("ask", "a/b.txt"), b"\x01ask 7\na/b.txt");
        assert_eq!(frame("remove", ""), b"\x01remove 0\n");
        // The length is in bytes, not characters, and a line break in a path is only data.
        assert_eq!(frame("ask", "é\nx"), "\x01ask 4\né\nx".as_bytes());
    }

    fn answer(b: &[u8]) -> Option<Vec<u8>> {
        read_answer(&mut Cursor::new(b))
    }

    #[test]
    fn answers_are_read() {
        assert_eq!(answer(b"1\n\x00"), Some(vec![0]));
        assert_eq!(answer(b"1\n\x01"), Some(vec![1]));
        assert_eq!(answer(b"4\n\x02a\nb"), Some(b"\x02a\nb".to_vec()));
        assert_eq!(answer(b"1\n\x02"), Some(vec![2]));
        // What follows is the next answer's.
        let mut two = Cursor::new(&b"1\n\x002\n\x02z"[..]);
        assert_eq!(read_answer(&mut two), Some(vec![0]));
        assert_eq!(read_answer(&mut two), Some(b"\x02z".to_vec()));
    }

    #[test]
    fn bad_answers_are_refused() {
        for bad in [
            &b""[..],
            b"\n",
            b"1",
            b"x\n\x00",
            b"-1\n\x00",
            b"0\n",
            b"2\n\x00\x00",
            b"2\n\x01\x01",
            b"1\n\x03",
            b"3\n\x02a",
            b"99999999999999999999\n\x02",
            b"18446744073709551615\n\x02abc",
        ] {
            assert_eq!(answer(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn without_ask_there_is_no_file() {
        // `ask_option` is never given `--ask` in these tests.
        assert!(!ask_option("--asks"));
        assert_eq!(ask_file("/etc/passwd"), vec![0]);
    }

    #[test]
    fn sandbox_options() {
        assert_eq!(sandbox_option("--sandbox=best"), Some(Ok(sandbox::Mode::Best)));
        assert_eq!(sandbox_option("--sandbox=require"), Some(Ok(sandbox::Mode::Require)));
        assert_eq!(sandbox_option("--sandbox=off"), Some(Ok(sandbox::Mode::Off)));
        assert!(matches!(sandbox_option("--sandbox=on"), Some(Err(_))));
        assert_eq!(sandbox_option("--sandbox"), None);
        assert_eq!(sandbox_option("--threads=2"), None);
    }

    #[test]
    fn output_options() {
        for a in ["--olean=x.olean", "--ilean=x", "--c=x.c", "--export=x.ndjson"] {
            assert!(Outputs::is_option(a), "{a}");
        }
        for a in ["--olean", "--ask", "--args=x", "x.olean"] {
            assert!(!Outputs::is_option(a), "{a}");
        }
    }

    #[test]
    fn outputs_are_written_and_the_rest_removed() {
        let dir = std::env::temp_dir().join(format!("lean-machine-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |f: &str| dir.join(f).to_string_lossy().into_owned();
        let args = [format!("--olean={}", at("M.olean")), format!("--export={}", at("M.ndjson"))];
        let (mut out, names) = Outputs::open(&args).unwrap();
        let mut expected: Vec<String> = OLEAN_PARTS.iter().map(|s| s.to_string()).collect();
        expected.push("out.export".into());
        assert_eq!(names, expected);
        for p in ["M.olean", "M.olean.server", "M.olean.private", "M.ir.sig", "M.ir", "M.ndjson"] {
            assert!(dir.join(p).exists(), "{p} is opened at the start");
        }
        let bytes = |b: &[u8]| Val::Bytes(b.to_vec());
        // The export is the last name; writes may come out of order.
        out.write(&Val::Nat(5), &Val::Nat(3), &bytes(b"def")).unwrap();
        out.write(&Val::Nat(5), &Val::Nat(0), &bytes(b"abc")).unwrap();
        out.write(&Val::Nat(0), &Val::Nat(0), &bytes(b"olean")).unwrap();
        assert!(out.write(&Val::Nat(6), &Val::Nat(0), &bytes(b"x")).is_err(), "there is no output 6");
        out.finish(true).unwrap();
        assert_eq!(std::fs::read(dir.join("M.ndjson")).unwrap(), b"abcdef");
        assert_eq!(std::fs::read(dir.join("M.olean")).unwrap(), b"olean");
        for p in ["M.olean.server", "M.olean.private", "M.ir.sig", "M.ir"] {
            assert!(!dir.join(p).exists(), "{p} was not written, so it is removed");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_run_that_fails_leaves_no_outputs() {
        let dir = std::env::temp_dir().join(format!("lean-machine-test-fail-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("x.ilean").to_string_lossy().into_owned();
        let (mut out, _) = Outputs::open(&[format!("--ilean={path}")]).unwrap();
        out.write(&Val::Nat(0), &Val::Nat(0), &Val::Bytes(b"{}".to_vec())).unwrap();
        out.finish(false).unwrap();
        assert!(!dir.join("x.ilean").exists());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn an_olean_name_must_end_in_olean() {
        assert!(Outputs::open(&["--olean=/nonexistent/x.oleans".to_string()]).is_err());
    }
}
