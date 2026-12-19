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
pub mod run;
pub mod val;

use val::Val;

/// Enough for the recursion that frees a list of tens of millions of elements. Only what is
/// used takes memory.
const STACK: usize = 4 << 30;

/// The arguments that a program gets: the text `input`, and what the image has, if anything. Also
/// the last allocation number in them.
pub fn arguments(image: &image::Image, input: String) -> Result<(Vec<Val>, u64), String> {
    let mut ids = 0;
    let files = olean::files(&image.files, &mut ids)?;
    let mut args = vec![Val::str(input)];
    let mut reader = image::Reader::new(&image.args);
    reader.ids = ids;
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

/// How glibc should allocate. By default, a thread other than the first gets a heap that grows by
/// one page at a time, with a system call for each.
const MALLOC: [(&str, &str); 2] = [("MALLOC_ARENA_MAX", "1"), ("MALLOC_TOP_PAD_", "67108864")];

/// Start this program again with the settings in `MALLOC`, which are only read at the start.
/// If that fails, go on without.
#[cfg(target_os = "linux")]
fn set_malloc() {
    use std::os::unix::process::CommandExt;
    if MALLOC.iter().any(|(k, _)| std::env::var_os(k).is_none()) {
        if let Ok(exe) = std::env::current_exe() {
            let _ = std::process::Command::new(exe).args(std::env::args_os().skip(1)).envs(MALLOC).exec();
        }
    }
}
#[cfg(not(target_os = "linux"))]
fn set_malloc() {}

/// Run `f` with a very large stack, and exit with the code it gives.
pub fn with_stack(f: impl FnOnce() -> i32 + Send + 'static) -> ! {
    set_malloc();
    // Exit at once, without freeing what the program left.
    match std::thread::Builder::new().stack_size(STACK).spawn(move || std::process::exit(f())) {
        Ok(t) => drop(t.join()),
        Err(e) => eprintln!("cannot start: {e}"),
    }
    std::process::exit(2)
}
