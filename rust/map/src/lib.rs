//! A file mapped into memory, read-only: the only unsafe code for reading compiled files, as
//! `lean-machine-sandbox` is for the system. It has no dependencies: it calls the C library that
//! every Rust program on Linux is linked with.
//!
//! The bytes are those of the file, shared with every other program that maps it, and are never
//! copied. They can only be read: the mapping is read-only, and this gives out nothing but `&[u8]`.
//!
//! What the program relies on is that nobody changes the file while it runs. The program checks at
//! the end that the file is the one it mapped, with the same size and times (`olean.rs`), and
//! refuses its outputs if not. If the file gets shorter in the meantime, reading past its new end
//! ends the program with the signal `SIGBUS`.

use std::ffi::{c_int, c_void};
use std::fs::File;
use std::os::fd::AsRawFd;

extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, offset: i64) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
}

const PROT_READ: c_int = 1;
const MAP_PRIVATE: c_int = 2;

/// The first bytes of a file, mapped read-only.
pub struct Map {
    ptr: *const u8,
    len: usize,
}

// The bytes are never written, so threads can share them.
unsafe impl Send for Map {}
unsafe impl Sync for Map {}

impl Map {
    /// The first `len` bytes of `file`, which must have at least that many. The file may be closed
    /// afterwards: the mapping stays.
    pub fn new(file: &File, len: usize) -> std::io::Result<Map> {
        if len == 0 {
            return Ok(Map { ptr: std::ptr::NonNull::dangling().as_ptr(), len: 0 });
        }
        let p = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
        if p as isize == -1 {
            return Err(std::io::Error::last_os_error());
        }
        Ok(Map { ptr: p as *const u8, len })
    }

    #[inline(always)]
    pub fn bytes(&self) -> &[u8] {
        // The mapping has `len` bytes, which stay until it is dropped, and nothing writes to them.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl Drop for Map {
    fn drop(&mut self) {
        if self.len > 0 {
            unsafe { munmap(self.ptr as *mut c_void, self.len) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn file(name: &str, bytes: &[u8]) -> (std::path::PathBuf, File) {
        let path = std::env::temp_dir().join(format!("lean-machine-map-{}-{name}", std::process::id()));
        File::create(&path).and_then(|mut f| f.write_all(bytes)).unwrap();
        let f = File::open(&path).unwrap();
        (path, f)
    }

    #[test]
    fn the_bytes_are_those_of_the_file() {
        let bytes: Vec<u8> = (0..20000u32).map(|i| (i * 7 % 251) as u8).collect();
        let (path, f) = file("bytes", &bytes);
        let m = Map::new(&f, bytes.len()).unwrap();
        drop(f);
        assert_eq!(m.bytes(), &bytes[..]);
        // Only the first bytes, if asked.
        let f = File::open(&path).unwrap();
        assert_eq!(Map::new(&f, 10).unwrap().bytes(), &bytes[..10]);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn an_empty_file_has_no_bytes() {
        let (path, f) = file("empty", b"");
        assert!(Map::new(&f, 0).unwrap().bytes().is_empty());
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_file_that_cannot_be_mapped_is_an_error() {
        let dir = File::open(std::env::temp_dir()).unwrap();
        assert!(Map::new(&dir, 4096).is_err());
    }
}
