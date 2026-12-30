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
    fn sysconf(name: c_int) -> std::ffi::c_long;
}

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const MAP_PRIVATE: c_int = 2;
const MAP_FIXED: c_int = 0x10;
const MAP_ANONYMOUS: c_int = 0x20;
const MAP_NORESERVE: c_int = 0x4000;
const MAP_FIXED_NOREPLACE: c_int = 0x100000;
const SC_PAGESIZE: c_int = 30;

fn page() -> usize {
    // SAFETY: it only reads a setting.
    match unsafe { sysconf(SC_PAGESIZE) } {
        n if n > 0 && (n as usize).is_power_of_two() => n as usize,
        _ => 4096,
    }
}

/// Memory of its own, zeroed at first, into which files can be mapped where they are wanted: as Lean's
/// runtime does, a module's files are put at the addresses they were written for, so that what
/// refers to an object in them is its address. Their bytes are still shared with every other program
/// that maps them, until something writes to them, which nothing does here (`lean-machine-obj`).
pub struct Space {
    ptr: *mut u8,
    len: usize,
}

// Nothing else refers to the memory.
unsafe impl Send for Space {}
unsafe impl Sync for Space {}

impl Space {
    fn anonymous(addr: usize, len: usize, flags: c_int) -> std::io::Result<*mut u8> {
        // SAFETY: new memory, which is not anything's, unless `MAP_FIXED_NOREPLACE` finds that it is
        // and then fails.
        let p = unsafe { mmap(addr as *mut c_void, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | flags, -1, 0) };
        if p as isize == -1 {
            return Err(std::io::Error::last_os_error());
        }
        Ok(p as *mut u8)
    }

    /// At least `len` bytes at `addr`, if nothing is there; whole pages.
    pub fn at(addr: usize, len: usize) -> std::io::Result<Space> {
        let len = len.max(1).next_multiple_of(page());
        if addr % page() != 0 {
            return Err(std::io::ErrorKind::InvalidInput.into());
        }
        let p = Space::anonymous(addr, len, MAP_FIXED_NOREPLACE)?;
        let s = Space { ptr: p, len };
        // Kernels before 4.17 take the address only as a hint.
        if p as usize != addr {
            return Err(std::io::ErrorKind::AddrInUse.into());
        }
        Ok(s)
    }

    /// At least `len` bytes anywhere, starting at a multiple of `align`, which is a power of 2.
    pub fn anywhere(len: usize, align: usize) -> std::io::Result<Space> {
        let (page, len) = (page(), len.max(1).next_multiple_of(page()));
        let align = align.max(page);
        let more = len.checked_add(align).ok_or(std::io::ErrorKind::OutOfMemory)?;
        let p = Space::anonymous(0, more, 0)? as usize;
        let start = p.next_multiple_of(align);
        // SAFETY: the parts before and after are of this mapping, and nothing refers to them.
        unsafe {
            if start > p {
                munmap(p as *mut c_void, start - p);
            }
            if p + more > start + len {
                munmap((start + len) as *mut c_void, p + more - start - len);
            }
        }
        Ok(Space { ptr: start as *mut u8, len })
    }

    /// Put the first `len` bytes of `file`, which must have at least that many, at `offset`, a
    /// multiple of the size of a page, in place of what is there.
    pub fn map(&mut self, offset: usize, file: &File, len: usize) -> std::io::Result<()> {
        if len == 0 {
            return Ok(());
        }
        let end = len.next_multiple_of(page()).checked_add(offset);
        if offset % page() != 0 || end.is_none_or(|e| e > self.len) {
            return Err(std::io::ErrorKind::InvalidInput.into());
        }
        // SAFETY: the pages are of this space, which nothing else refers to while it is borrowed.
        let p = unsafe { mmap(self.ptr.add(offset) as *mut c_void, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, file.as_raw_fd(), 0) };
        if p as isize == -1 {
            return Err(std::io::Error::last_os_error());
        }
        Ok(())
    }

    #[inline]
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: the mapping has `len` bytes, which nothing else refers to.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }

    /// Kept until the program ends.
    pub fn leak(self) -> &'static mut [u8] {
        let s = std::mem::ManuallyDrop::new(self);
        // SAFETY: the mapping is never given back, and this is the only reference to it.
        unsafe { std::slice::from_raw_parts_mut(s.ptr, s.len) }
    }
}

impl Drop for Space {
    fn drop(&mut self) {
        // SAFETY: nothing refers to it any more.
        unsafe { munmap(self.ptr as *mut c_void, self.len) };
    }
}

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
    fn files_where_they_are_wanted() {
        let bytes: Vec<u8> = (0..10000u32).map(|i| (i * 3 % 251) as u8).collect();
        let (path, f) = file("space", &bytes);
        let mut s = Space::anywhere(1 << 20, 1 << 16).unwrap();
        let at = s.bytes_mut().as_ptr() as usize;
        assert_eq!(at % (1 << 16), 0);
        s.map(1 << 16, &f, bytes.len()).unwrap();
        assert!(s.map(100, &f, 10).is_err(), "not at a page");
        assert!(s.map((1 << 20) - 4096, &f, bytes.len()).is_err(), "beyond the end");
        let b = s.leak();
        assert_eq!(&b[1 << 16..(1 << 16) + bytes.len()], &bytes[..]);
        assert!(b[..1 << 16].iter().all(|x| *x == 0));
        // Memory that is taken cannot be had again.
        assert!(Space::at(at, 4096).is_err());
        drop(f);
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
