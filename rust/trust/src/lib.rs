//! The only unsafe code for choosing to trust the compiled files that a program reads: what the
//! option `--trust-files` does. As `lean-machine-sandbox` is for the system and
//! `lean-machine-obj` for values, it is kept apart, so that it is plain where the program relies
//! on something that it does not check.
//!
//! Without it, each object of a file is checked when a value is first made to refer to it
//! (`obj::Span`), and a damaged file stops the program with an error. With it, as in Lean's
//! runtime, what an object of a file refers to is not checked, which is faster, and a damaged file
//! is undefined behaviour: the program may do anything. It is for files that come from a build
//! that the person running the program trusts, such as their own.

/// Trust the files from now on.
pub fn files() {
    // SAFETY: whoever runs the program says, with `--trust-files`, that the files it reads are as
    // Lean writes them. That is the condition of `trust_files`.
    unsafe { obj::trust_files() }
}
