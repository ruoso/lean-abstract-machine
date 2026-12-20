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

/// The arguments that a program gets: the text `input`, and what the image has, if anything. Also
/// the last allocation number in them. `fns` is for `Reader`. Reading files may take several threads.
pub fn arguments(image: &image::Image, input: String, fns: Option<image::Index>, threads: usize) -> Result<(Vec<Val>, u64), String> {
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
