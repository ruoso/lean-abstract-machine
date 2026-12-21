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

/// The outputs of a run that has not ended.
static OPEN: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(vec![]);

/// End the program because of something outside of it, such as a bad file, and leave no outputs.
pub fn fail(message: &str) -> ! {
    for path in OPEN.lock().unwrap_or_else(|e| e.into_inner()).drain(..) {
        let _ = std::fs::remove_file(path);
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
                let _ = std::fs::remove_file(path);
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
    // Exit at once, without freeing what the program left.
    match std::thread::Builder::new().stack_size(STACK).spawn(move || std::process::exit(f())) {
        Ok(t) => drop(t.join()),
        Err(e) => eprintln!("cannot start: {e}"),
    }
    std::process::exit(2)
}
