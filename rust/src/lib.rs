//! The parts of the machine that its interpreter and compiled programs share.

#![forbid(unsafe_code)]

pub mod big;
pub mod image;
pub mod olean;
pub mod prim;
pub mod rt;
pub mod run;
pub mod val;

/// Enough for the recursion that frees a list of tens of millions of elements. Only what is
/// used takes memory.
const STACK: usize = 4 << 30;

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
