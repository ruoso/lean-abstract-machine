//! What keeps a program of the machine from the rest of the computer, on Linux: the only code of
//! the machine that is not safe Rust, since it calls the system. It has no dependencies: it calls
//! the C library that every Rust program on Linux is linked with.
//!
//! There are two steps. `enter` must come first, while the program has one thread: it gives the
//! program namespaces of its own, for users, mounts, the network, IPC and the host name. The program
//! then opens what it needs. `lock` then replaces what it sees of the file system with an empty
//! one, and allows from then on only the system calls in `ALLOWED`: those that compute, allocate
//! memory, run threads and use the files that are already open. Any other call ends the program.

use std::ffi::{c_char, c_int, c_long, c_uint, c_ulong, c_void, CStr};

extern "C" {
    fn unshare(flags: c_int) -> c_int;
    fn mount(src: *const c_char, target: *const c_char, fs: *const c_char, flags: c_ulong, data: *const c_void) -> c_int;
    fn umount2(target: *const c_char, flags: c_int) -> c_int;
    fn chdir(path: *const c_char) -> c_int;
    fn prctl(option: c_int, a: c_ulong, b: c_ulong, c: c_ulong, d: c_ulong) -> c_int;
    fn syscall(n: c_long, ...) -> c_long;
    fn getuid() -> c_uint;
    fn getgid() -> c_uint;
    fn setrlimit(resource: c_int, limit: *const [u64; 2]) -> c_int;
}

const CLONE_NEWNS: c_int = 0x20000;
const CLONE_NEWUTS: c_int = 0x4000000;
const CLONE_NEWIPC: c_int = 0x8000000;
const CLONE_NEWUSER: c_int = 0x10000000;
const CLONE_NEWNET: c_int = 0x40000000;
const CLONE_THREAD: u32 = 0x10000;
const MS_RDONLY: c_ulong = 1;
const MS_NOSUID: c_ulong = 2;
const MS_NODEV: c_ulong = 4;
const MS_NOEXEC: c_ulong = 8;
const MS_REMOUNT: c_ulong = 32;
const MS_BIND: c_ulong = 4096;
const MS_REC: c_ulong = 16384;
const MS_PRIVATE: c_ulong = 1 << 18;
const MNT_DETACH: c_int = 2;
const PR_SET_DUMPABLE: c_int = 4;
const PR_SET_NO_NEW_PRIVS: c_int = 38;
const RLIMIT_CORE: c_int = 4;
const SYS_PIVOT_ROOT: c_long = 155;
const SYS_SECCOMP: c_long = 317;
const SECCOMP_SET_MODE_FILTER: c_ulong = 1;
const SECCOMP_FILTER_FLAG_TSYNC: c_ulong = 1;

/// How much of it to have.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    /// None.
    Off,
    /// What the system allows, which may be only the filter of system calls, or nothing.
    Best,
    /// All of it, or the program does not run.
    Require,
}

impl Mode {
    pub fn parse(s: &str) -> Option<Mode> {
        match s {
            "off" => Some(Mode::Off),
            "best" => Some(Mode::Best),
            "require" => Some(Mode::Require),
            _ => None,
        }
    }
}

fn error(what: &str) -> String {
    format!("{what}: {}", std::io::Error::last_os_error())
}

fn check(what: &str, r: c_int) -> Result<(), String> {
    if r == 0 { Ok(()) } else { Err(error(what)) }
}

/// Give the program namespaces of its own. It must have only one thread. It keeps its user and
/// group, as the only ones there are. Says whether that worked, and if not, why not.
pub fn enter() -> Result<(), String> {
    namespaces().map_err(|e| format!("{e}{}", why(&setting)))
}

fn namespaces() -> Result<(), String> {
    // SAFETY: these take only flags, and change only this process.
    let (uid, gid) = unsafe { (getuid(), getgid()) };
    let flags = CLONE_NEWUSER | CLONE_NEWNS | CLONE_NEWNET | CLONE_NEWIPC | CLONE_NEWUTS;
    check("unshare", unsafe { unshare(flags) })?;
    let write = |p: &str, s: String| std::fs::write(p, s).map_err(|e| format!("{p}: {e}"));
    write("/proc/self/setgroups", "deny".into())?;
    write("/proc/self/uid_map", format!("{uid} {uid} 1"))?;
    write("/proc/self/gid_map", format!("{gid} {gid} 1"))?;
    Ok(())
}

/// A setting of the kernel, from `/proc/sys`.
fn setting(name: &str) -> Option<String> {
    std::fs::read_to_string(format!("/proc/sys/{name}")).ok().map(|s| s.trim().to_string())
}

/// What in the system's settings keeps the program from having namespaces, if anything does.
fn why(setting: &dyn Fn(&str) -> Option<String>) -> String {
    if setting("kernel/apparmor_restrict_unprivileged_userns").as_deref() == Some("1") {
        return "\nThis system allows user namespaces only to programs that an AppArmor profile lets have \
            them (kernel.apparmor_restrict_unprivileged_userns is 1), as Ubuntu does since 23.10. \
            To have all of the sandbox, install one for these programs, which needs root:\n  \
            scripts/apparmor.sh | sudo tee /etc/apparmor.d/lean-machine && \
            sudo apparmor_parser -r /etc/apparmor.d/lean-machine"
            .into();
    }
    if setting("user/max_user_namespaces").as_deref() == Some("0") {
        return "\nThis system allows no user namespaces (user.max_user_namespaces is 0).".into();
    }
    if setting("kernel/unprivileged_userns_clone").as_deref() == Some("0") {
        return "\nThis system allows user namespaces only to root (kernel.unprivileged_userns_clone is 0).".into();
    }
    String::new()
}

fn c(s: &CStr) -> *const c_char {
    s.as_ptr()
}

/// Replace the file system that the program sees with an empty directory, which it cannot write.
/// Only after `enter`. The files that are open stay open.
pub fn empty_root() -> Result<(), String> {
    let none = std::ptr::null();
    // SAFETY: the strings end in zero and live until the calls return.
    unsafe {
        check("making mounts private", mount(none, c(c"/"), none, MS_REC | MS_PRIVATE, std::ptr::null()))?;
        let opts = c"size=4k,nr_inodes=2,mode=0555";
        let flags = MS_NOSUID | MS_NODEV | MS_NOEXEC;
        check("mounting tmpfs", mount(c(c"none"), c(c"/tmp"), c(c"tmpfs"), flags, opts.as_ptr().cast()))?;
        check("chdir", chdir(c(c"/tmp")))?;
        // The old root goes on top of the new one, and is then removed.
        if syscall(SYS_PIVOT_ROOT, c(c"."), c(c".")) != 0 {
            return Err(error("pivot_root"));
        }
        check("unmounting the old root", umount2(c(c"."), MNT_DETACH))?;
        check("chdir", chdir(c(c"/")))?;
        let ro = MS_REMOUNT | MS_BIND | MS_RDONLY | flags;
        check("making the root read-only", mount(none, c(c"/"), none, ro, std::ptr::null()))?;
    }
    Ok(())
}

/// System calls, by their numbers on x86-64.
#[cfg(target_arch = "x86_64")]
mod nr {
    pub const READ: u32 = 0;
    pub const WRITE: u32 = 1;
    pub const CLOSE: u32 = 3;
    pub const FSTAT: u32 = 5;
    pub const LSEEK: u32 = 8;
    pub const MMAP: u32 = 9;
    pub const MPROTECT: u32 = 10;
    pub const MUNMAP: u32 = 11;
    pub const BRK: u32 = 12;
    pub const RT_SIGACTION: u32 = 13;
    pub const RT_SIGPROCMASK: u32 = 14;
    pub const PREAD64: u32 = 17;
    pub const PWRITE64: u32 = 18;
    pub const SCHED_YIELD: u32 = 24;
    pub const MREMAP: u32 = 25;
    pub const MADVISE: u32 = 28;
    pub const NANOSLEEP: u32 = 35;
    pub const GETPID: u32 = 39;
    pub const CLONE: u32 = 56;
    pub const EXIT: u32 = 60;
    pub const SIGALTSTACK: u32 = 131;
    pub const GETTID: u32 = 186;
    pub const FUTEX: u32 = 202;
    pub const SCHED_GETAFFINITY: u32 = 204;
    pub const CLOCK_GETTIME: u32 = 228;
    pub const CLOCK_NANOSLEEP: u32 = 230;
    pub const EXIT_GROUP: u32 = 231;
    pub const TGKILL: u32 = 234;
    pub const SET_ROBUST_LIST: u32 = 273;
    pub const GETRANDOM: u32 = 318;
    pub const NEWFSTATAT: u32 = 262;
    pub const STATX: u32 = 332;
    pub const RSEQ: u32 = 334;
    pub const CLONE3: u32 = 435;
    pub const ARCH: u32 = 0xc000003e;
}

/// The calls that the program can make after `lock`. Opening files, starting programs and
/// connecting to anything are not among them. `tgkill` is how `abort` ends the program, with a
/// signal that it sends itself; `getpid` comes with it.
#[cfg(target_arch = "x86_64")]
pub const ALLOWED: &[u32] = {
    use nr::*;
    &[
        READ, WRITE, PREAD64, PWRITE64, LSEEK, CLOSE, FSTAT, MMAP, MPROTECT, MUNMAP, MREMAP, MADVISE, BRK, FUTEX,
        SCHED_YIELD, NANOSLEEP, CLOCK_NANOSLEEP, CLOCK_GETTIME, SET_ROBUST_LIST, RSEQ, GETTID, GETPID, TGKILL,
        SCHED_GETAFFINITY, GETRANDOM, RT_SIGACTION, RT_SIGPROCMASK, SIGALTSTACK, EXIT, EXIT_GROUP,
    ]
};

#[repr(C)]
struct Filter {
    code: u16,
    jt: u8,
    jf: u8,
    k: u32,
}

#[repr(C)]
struct Program {
    len: u16,
    filter: *const Filter,
}

const LD_W_ABS: u16 = 0x20;
const JEQ_K: u16 = 0x15;
const JGE_K: u16 = 0x35;
const JSET_K: u16 = 0x45;
const RET_K: u16 = 0x06;
const KILL: u32 = 0x8000_0000;
const ALLOW: u32 = 0x7fff_0000;
const ERRNO: u32 = 0x0005_0000;
const ENOSYS: u32 = 38;
const AT_EMPTY_PATH: u32 = 0x1000;

/// The filter: the program must be for this processor, and make an allowed call. `clone` may only
/// start a thread, and `fstatat` only look at an open file. `clone3`, whose arguments it cannot see, and `statx` fail as they would on an
/// older system, which makes the C library and Rust's use `clone` and `fstat` instead.
#[cfg(target_arch = "x86_64")]
fn filter() -> Vec<Filter> {
    let ins = |code, jt, jf, k| Filter { code, jt, jf, k };
    // A jump goes forward by `jt` or `jf` instructions, past the next one.
    let n = ALLOWED.len() as u8;
    let mut f = vec![
        // The architecture, at offset 4 of `seccomp_data`.
        ins(LD_W_ABS, 0, 0, 4),
        ins(JEQ_K, 1, 0, nr::ARCH),
        ins(RET_K, 0, 0, KILL),
        // The number of the call, at offset 0. Those of the x32 interface have bit 30 set.
        ins(LD_W_ABS, 0, 0, 0),
        ins(JGE_K, 0, 1, 0x4000_0000),
        ins(RET_K, 0, 0, KILL),
        ins(JEQ_K, 0, 1, nr::CLONE3),
        ins(RET_K, 0, 0, ERRNO | ENOSYS),
        ins(JEQ_K, 0, 1, nr::STATX),
        ins(RET_K, 0, 0, ERRNO | ENOSYS),
        // `fstatat` only as the C library's `fstat`: its flags, the low half of its fourth argument,
        // at offset 40, must be AT_EMPTY_PATH alone. In the empty root, a path names nothing.
        ins(JEQ_K, 0, 4, nr::NEWFSTATAT),
        ins(LD_W_ABS, 0, 0, 40),
        ins(JEQ_K, 0, 1, AT_EMPTY_PATH),
        ins(RET_K, 0, 0, ALLOW),
        ins(RET_K, 0, 0, KILL),
        // `clone` only with CLONE_THREAD in its flags: the low half of its first argument, at
        // offset 16. Any other call goes to the list.
        ins(JEQ_K, 0, 4, nr::CLONE),
        ins(LD_W_ABS, 0, 0, 16),
        ins(JSET_K, 0, 1, CLONE_THREAD),
        ins(RET_K, 0, 0, ALLOW),
        ins(RET_K, 0, 0, KILL),
    ];
    for (i, call) in ALLOWED.iter().enumerate() {
        // To the last instruction.
        f.push(ins(JEQ_K, n - i as u8, 0, *call));
    }
    f.push(ins(RET_K, 0, 0, KILL));
    f.push(ins(RET_K, 0, 0, ALLOW));
    f
}

/// From now on, allow only the calls in `ALLOWED`, in all of the program's threads, and its
/// children's. The program also can no longer be inspected by other programs of the same user.
#[cfg(target_arch = "x86_64")]
pub fn seccomp() -> Result<(), String> {
    let f = filter();
    let prog = Program { len: f.len() as u16, filter: f.as_ptr() };
    // SAFETY: `prog` and the filter live until the call returns; the kernel copies them.
    unsafe {
        let no_core = [0u64, 0u64];
        check("setrlimit", setrlimit(RLIMIT_CORE, &no_core))?;
        check("PR_SET_DUMPABLE", prctl(PR_SET_DUMPABLE, 0, 0, 0, 0))?;
        check("PR_SET_NO_NEW_PRIVS", prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0))?;
        let r = syscall(SYS_SECCOMP, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC, &prog as *const Program);
        if r != 0 {
            return Err(if r > 0 { format!("seccomp: thread {r} could not be synchronized") } else { error("seccomp") });
        }
    }
    Ok(())
}

#[cfg(not(target_arch = "x86_64"))]
pub fn seccomp() -> Result<(), String> {
    Err("seccomp: no filter for this processor".into())
}

/// For the self-test: try one of the calls that must end the program, and say what happened if it
/// did not. `open` opens a file, `socket` makes one, and `exec` starts a program.
pub fn forbidden(what: &str) -> String {
    let r: std::io::Result<()> = match what {
        "open" => std::fs::File::open("/etc/passwd").map(drop),
        "socket" => std::net::UdpSocket::bind("127.0.0.1:0").map(drop),
        "exec" => std::process::Command::new("/bin/true").status().map(drop),
        // A call that is allowed, with an argument that is not: `clone` without CLONE_THREAD.
        "fork" => {
            // SAFETY: if this succeeds, the child exits at once.
            let r = unsafe { syscall(56, 17 as c_long, 0 as c_long, 0 as c_long, 0 as c_long, 0 as c_long) };
            if r == 0 {
                // SAFETY: only the child gets here.
                unsafe { syscall(60, 0 as c_long) };
            }
            if r < 0 { Err(std::io::Error::last_os_error()) } else { Ok(()) }
        }
        _ => return format!("{what}: no such test"),
    };
    match r {
        Ok(()) => format!("{what}: allowed"),
        Err(e) => format!("{what}: failed, but the program goes on: {e}"),
    }
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    use super::*;

    /// The verdict of the filter for a call, as the kernel would compute it: `seccomp_data` is the
    /// number of the call, the architecture, the address of the instruction, and six arguments.
    fn verdict(f: &[Filter], arch: u32, call: u32, args: [u64; 6]) -> u32 {
        let mut data = vec![];
        data.extend_from_slice(&call.to_le_bytes());
        data.extend_from_slice(&arch.to_le_bytes());
        data.extend_from_slice(&0u64.to_le_bytes());
        for a in args {
            data.extend_from_slice(&a.to_le_bytes());
        }
        let (mut pc, mut acc) = (0usize, 0u32);
        loop {
            let i = f.get(pc).expect("the filter runs off its end");
            pc += 1;
            let jump = |taken: bool| if taken { i.jt as usize } else { i.jf as usize };
            match i.code {
                LD_W_ABS => {
                    let k = i.k as usize;
                    acc = u32::from_le_bytes(data[k..k + 4].try_into().unwrap());
                }
                JEQ_K => pc += jump(acc == i.k),
                JGE_K => pc += jump(acc >= i.k),
                JSET_K => pc += jump(acc & i.k != 0),
                RET_K => return i.k,
                c => panic!("unknown instruction {c}"),
            }
        }
    }

    fn call(n: u32, args: [u64; 6]) -> u32 {
        verdict(&filter(), nr::ARCH, n, args)
    }

    const OPENAT: u32 = 257;
    const SOCKET: u32 = 41;
    const EXECVE: u32 = 59;
    const CONNECT: u32 = 42;
    const PTRACE: u32 = 101;
    const UNLINK: u32 = 87;
    const PRCTL: u32 = 157;

    #[test]
    fn allowed_calls_are_allowed() {
        for &n in ALLOWED {
            assert_eq!(call(n, [0; 6]), ALLOW, "call {n}");
        }
    }

    #[test]
    fn other_calls_end_the_program() {
        for n in [OPENAT, SOCKET, EXECVE, CONNECT, PTRACE, UNLINK, PRCTL, 2, 200, 400, 0x3fff_ffff] {
            assert_eq!(call(n, [0; 6]), KILL, "call {n}");
        }
    }

    #[test]
    fn clone_only_starts_threads() {
        // As glibc starts a thread, and as `fork` calls it.
        let thread = 0x3d0f00u64;
        assert_eq!(call(nr::CLONE, [thread, 1, 2, 3, 4, 5]), ALLOW);
        assert_eq!(call(nr::CLONE, [17, 0, 0, 0, 0, 0]), KILL);
        assert_eq!(call(nr::CLONE, [0, 0, 0, 0, 0, 0]), KILL);
        // Only the low half of the flags is looked at, where CLONE_THREAD is.
        assert_eq!(call(nr::CLONE, [1 << 40 | 17, 0, 0, 0, 0, 0]), KILL);
    }

    #[test]
    fn fstatat_only_as_fstat() {
        assert_eq!(call(nr::NEWFSTATAT, [3, 0, 0, AT_EMPTY_PATH as u64, 0, 0]), ALLOW);
        assert_eq!(call(nr::NEWFSTATAT, [3, 0, 0, 0, 0, 0]), KILL);
        assert_eq!(call(nr::NEWFSTATAT, [3, 0, 0, AT_EMPTY_PATH as u64 | 0x100, 0, 0]), KILL);
    }

    #[test]
    fn newer_calls_fail_as_on_an_older_system() {
        assert_eq!(call(nr::CLONE3, [0; 6]), ERRNO | ENOSYS);
        assert_eq!(call(nr::STATX, [0; 6]), ERRNO | ENOSYS);
    }

    #[test]
    fn other_architectures_and_x32_end_the_program() {
        let f = filter();
        // i386, where the numbers mean other calls, and AArch64.
        assert_eq!(verdict(&f, 0x4000_0003, nr::READ, [0; 6]), KILL);
        assert_eq!(verdict(&f, 0xc000_00b7, nr::READ, [0; 6]), KILL);
        assert_eq!(verdict(&f, nr::ARCH, 0x4000_0000 | nr::READ, [0; 6]), KILL);
    }

    #[test]
    fn every_jump_lands_in_the_filter() {
        let f = filter();
        assert!(f.len() <= u16::MAX as usize && ALLOWED.len() < 256);
        for (i, ins) in f.iter().enumerate() {
            if ins.code != RET_K && ins.code != LD_W_ABS {
                assert!(i + 1 + (ins.jt.max(ins.jf) as usize) < f.len(), "jump at {i}");
            }
        }
        assert_eq!(f.last().map(|i| (i.code, i.k)), Some((RET_K, ALLOW)));
    }

    #[test]
    fn the_reason_is_given() {
        let ubuntu = |n: &str| (n == "kernel/apparmor_restrict_unprivileged_userns").then(|| "1".to_string());
        assert!(why(&ubuntu).contains("scripts/apparmor.sh"));
        let none = |n: &str| (n == "user/max_user_namespaces").then(|| "0".to_string());
        assert!(why(&none).contains("max_user_namespaces"));
        let open = |_: &str| Some("1".to_string());
        let open_ = |n: &str| if n.starts_with("kernel/apparmor") { Some("0".into()) } else { open(n) };
        assert_eq!(why(&open_), "");
        assert_eq!(why(&|_| None), "");
    }

    #[test]
    fn modes() {
        assert_eq!(Mode::parse("off"), Some(Mode::Off));
        assert_eq!(Mode::parse("best"), Some(Mode::Best));
        assert_eq!(Mode::parse("require"), Some(Mode::Require));
        assert_eq!(Mode::parse("on"), None);
        assert_eq!(Mode::parse(""), None);
    }

    #[test]
    fn unknown_self_tests_are_reported() {
        assert_eq!(forbidden("nothing"), "nothing: no such test");
    }
}
