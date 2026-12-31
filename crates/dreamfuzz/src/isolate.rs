use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::panic::PanicHookInfo;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{Duration, Instant};

pub const PROCESSOR_TIME: u64 = 60;
const TIME_TO_VALIDATE: u64 = 120;
const MOST_PROCESSOR_TIME: u64 = 600;
const WAIT_AT_MOST: Duration = Duration::from_secs(900);
const MEMORY: u64 = 3 << 30;
const PANICKED: i32 = 70;

const SIGKILL: i32 = 9;
const SIGXCPU: i32 = 24;
pub const SIGXFSZ: i32 = 25;
const CLOSE_ON_EXEC: i32 = 0o2000000;
const READABLE: i16 = 1;
pub const LIMIT_CPU: i32 = 0;
pub const LIMIT_FILE: i32 = 1;
const LIMIT_CORE: i32 = 4;
const LIMIT_MEMORY: i32 = 9;

#[repr(C)]
pub struct Limit {
    pub soft: u64,
    pub hard: u64,
}
#[repr(C)]
struct Poll {
    file: i32,
    wanted: i16,
    got: i16,
}

unsafe extern "C" {
    fn _exit(status: i32) -> !;
    fn pipe2(ends: *mut i32, flags: i32) -> i32;
    fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
    fn setpgid(process: i32, group: i32) -> i32;
    fn kill(process: i32, signal: i32) -> i32;
    fn poll(files: *mut Poll, count: u64, milliseconds: i32) -> i32;
    fn setrlimit(what: i32, limit: *const Limit) -> i32;
    pub fn prlimit(process: i32, what: i32, new: *const Limit, old: *mut Limit) -> i32;
    fn dup2(from: i32, to: i32) -> i32;
    fn syscall(number: i64, ...) -> i64;
    fn memfd_create(name: *const std::ffi::c_char, flags: u32) -> i32;
    fn write(file: i32, bytes: *const std::ffi::c_void, count: usize) -> isize;
}

pub fn memory_file() -> File {
    let file = unsafe { memfd_create(c"dreamfuzz".as_ptr(), 1) };
    assert!(file >= 0, "cannot make a file in memory: {}", std::io::Error::last_os_error());
    unsafe { File::from_raw_fd(file) }
}

const PIDFD_OPEN: i64 = 434;

pub fn ends_within(process: u32, most: Duration) -> bool {
    let file = unsafe { syscall(PIDFD_OPEN, process as i64, 0i64) } as i32;
    assert!(file >= 0, "cannot watch a process: {}", std::io::Error::last_os_error());
    let watched = unsafe { OwnedFd::from_raw_fd(file) };
    unsafe { poll(&mut Poll { file: watched.as_raw_fd(), wanted: READABLE, got: 0 }, 1, most.as_millis() as i32) != 0 }
}

pub enum Ending {
    Done(String),
    Panicked(String),
    Crashed(String),
    Hung,
    Slow,
}

pub const MAY_BE_SLOW: u8 = b'C';
pub const PROGRAM: u8 = b'c';

static REPORT: AtomicI32 = AtomicI32::new(-1);
static ERRORS: OnceLock<File> = OnceLock::new();

pub fn mark(phase: u8) {
    if REPORT.load(Ordering::Relaxed) >= 0 {
        send(phase, "");
    }
}

fn send(kind: u8, text: &str) {
    let mut all = vec![kind];
    all.extend(text.as_bytes());
    let mut left = &all[..];
    while !left.is_empty() {
        let n = unsafe { write(REPORT.load(Ordering::Relaxed), left.as_ptr().cast(), left.len()) };
        if n <= 0 {
            return;
        }
        left = &left[n as usize..];
    }
}

fn panicked(info: &PanicHookInfo) {
    if cfg!(panic = "unwind") && dream_base::crash::note(info) {
        return;
    }
    let message = info.payload_as_str().unwrap_or("no message").trim().replace('\n', " | ");
    let at = info.location().map(|l| format!("{}:{}", l.file(), l.line())).unwrap_or_default();
    if REPORT.load(Ordering::Relaxed) < 0 {
        println!("dreamfuzz itself panics at {at}: {message}");
        std::process::exit(PANICKED);
    }
    send(b'P', &format!("{at} {message}"));
    unsafe { _exit(PANICKED) }
}

pub fn take_time_to_validate() {
    if REPORT.load(Ordering::Relaxed) < 0 {
        return;
    }
    let mut now = Limit { soft: 0, hard: 0 };
    if unsafe { prlimit(0, LIMIT_CPU, std::ptr::null(), &mut now) } == 0 {
        let more = Limit { soft: (now.soft + TIME_TO_VALIDATE).min(now.hard), hard: now.hard };
        unsafe { prlimit(0, LIMIT_CPU, &more, std::ptr::null_mut()) };
    }
}

pub fn prepare() {
    dream_base::system::grow_heaps_in_large_steps();
    dream_base::par::set_threads(1);
    std::panic::set_hook(Box::new(panicked));
    let file = memory_file();
    unsafe { dup2(file.as_raw_fd(), 2) };
    let _ = ERRORS.set(file);
}

fn mapped_already() -> u64 {
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
    statm.split(' ').next().and_then(|n| n.parse::<u64>().ok()).unwrap_or(0) * 4096
}

pub fn run(work: impl FnOnce() -> String) -> Ending {
    let mut ends = [0; 2];
    assert_eq!(unsafe { pipe2(ends.as_mut_ptr(), CLOSE_ON_EXEC) }, 0, "cannot make a pipe");
    let (from, to) = unsafe { (OwnedFd::from_raw_fd(ends[0]), OwnedFd::from_raw_fd(ends[1])) };
    let mut errors = ERRORS.get().expect("this process is prepared");
    errors.set_len(0).and_then(|_| errors.seek(SeekFrom::Start(0))).expect("the error output can be emptied");
    let child = dream_base::par::fork();
    assert!(child >= 0, "cannot start a process: {}", std::io::Error::last_os_error());
    if child == 0 {
        drop(from);
        REPORT.store(to.as_raw_fd(), Ordering::Relaxed);
        let memory = mapped_already() + MEMORY;
        for (what, soft, hard) in [(LIMIT_CPU, PROCESSOR_TIME, MOST_PROCESSOR_TIME), (LIMIT_MEMORY, memory, memory + 1), (LIMIT_CORE, 0, 1)] {
            unsafe { setrlimit(what, &Limit { soft, hard }) };
        }
        unsafe { setpgid(0, 0) };
        send(b'D', &work());
        unsafe { _exit(0) }
    }
    drop(to);
    let mut report = vec![];
    let finished = collect(File::from(from), &mut report);
    if !finished {
        unsafe { kill(-child, SIGKILL) };
        unsafe { kill(child, SIGKILL) };
    }
    let mut status = 0;
    unsafe { waitpid(child, &mut status, 0) };
    let marks = report.iter().take_while(|b| matches!(**b, MAY_BE_SLOW | PROGRAM)).count();
    let hung = if marks > 0 && report[marks - 1] == MAY_BE_SLOW { Ending::Slow } else { Ending::Hung };
    let report = report.split_off(marks);
    if !finished {
        return hung;
    }
    let text = || String::from_utf8_lossy(&report[1..]).into_owned();
    match (status, report.first()) {
        (0, Some(b'D')) => Ending::Done(text()),
        (_, Some(b'P')) => Ending::Panicked(text()),
        (s, _) if s & 127 == SIGXCPU || s & 127 == SIGKILL => hung,
        (s, _) => {
            let mut said = String::new();
            let _ = errors.seek(SeekFrom::Start(0)).and_then(|_| errors.read_to_string(&mut said));
            let said = said.lines().find(|l| !l.trim().is_empty()).unwrap_or("nothing said").to_owned();
            Ending::Crashed(format!("signal {} status {}: {said}", s & 127, s >> 8))
        }
    }
}

fn collect(mut from: File, all: &mut Vec<u8>) -> bool {
    let until = Instant::now() + WAIT_AT_MOST;
    let mut part = [0; 1 << 14];
    loop {
        let left = until.saturating_duration_since(Instant::now());
        let mut file = Poll { file: from.as_raw_fd(), wanted: READABLE, got: 0 };
        if left.is_zero() || unsafe { poll(&mut file, 1, left.as_millis() as i32 + 1) } == 0 {
            return false;
        }
        match from.read(&mut part) {
            Ok(0) | Err(_) => return true,
            Ok(n) => all.extend(&part[..n]),
        }
    }
}

pub fn say(line: &str) {
    let mut out = std::io::stdout().lock();
    if writeln!(out, "{line}").and_then(|_| out.flush()).is_err() {
        std::process::exit(0);
    }
}
