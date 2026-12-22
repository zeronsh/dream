use std::ffi::OsString;
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::sync::atomic::{AtomicI32, Ordering};

unsafe extern "C" {
    fn ptrace(request: i32, pid: i32, address: usize, data: usize) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn kill(pid: i32, signal: i32) -> i32;
    fn getpid() -> i32;
    fn sigaction(signal: i32, new: *const Handler, old: *mut Handler) -> i32;
}

#[repr(C)]
struct Handler {
    function: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

const TRACE_ME: i32 = 0;
const CONTINUE: i32 = 7;
const STEP: i32 = 9;
const GET_REGISTERS: i32 = 12;
const SET_REGISTERS: i32 = 13;
const DETACH: i32 = 17;
const SET_OPTIONS: i32 = 0x4200;
const EVENT_MESSAGE: i32 = 0x4201;
const FOLLOW_FORKS: usize = 2 | 4;
const FOLLOW_THREADS: usize = 8;
const NOTICE_EXEC: usize = 16;
const NOTICE_EXIT: usize = 64;
const DIE_WITH_US: usize = 0x10_0000;
const EVENT_EXEC: i32 = 4;
const EVENT_EXIT: i32 = 6;
const ANY_KIND: i32 = 0x4000_0000;
const TRAP: i32 = 5;
const STOP: i32 = 19;
const SA_SIGINFO: i32 = 4;
const FORWARDED: [i32; 6] = [1, 2, 3, 10, 12, 15];

pub const CRASHES: [i32; 4] = [4, 7, 8, 11];

static PROGRAM: AtomicI32 = AtomicI32::new(0);

extern "C" fn forward(signal: i32, info: *const i32, _: *const u8) {
    let (code, sender) = unsafe { (*info.add(2), *info.add(4)) };
    let program = PROGRAM.load(Ordering::Relaxed);
    if program > 0 && code <= 0 && sender != program {
        unsafe { kill(program, signal) };
    }
}

fn set_handler(signal: i32, function: usize, flags: i32) {
    let new = Handler { function, mask: [0; 16], flags, restorer: 0 };
    unsafe { sigaction(signal, &new, std::ptr::null_mut()) };
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Registers(pub [u64; 27]);

const ORDER: [usize; 16] = [10, 11, 12, 5, 19, 4, 13, 14, 9, 8, 7, 6, 3, 2, 1, 0];
const RIP: usize = 16;

impl Registers {
    pub fn get(&self, r: u8) -> u64 {
        self.0[ORDER[r as usize]]
    }
    pub fn set(&mut self, r: u8, v: u64) {
        self.0[ORDER[r as usize]] = v;
    }
    pub fn sp(&self) -> u64 {
        self.get(4)
    }
    pub fn pc(&self) -> u64 {
        self.0[RIP]
    }
    pub fn set_pc(&mut self, at: u64) {
        self.0[RIP] = at;
    }
}

pub struct Memory {
    file: File,
}
impl Memory {
    pub fn of(pid: i32) -> Option<Memory> {
        let file = File::options().read(true).write(true).open(format!("/proc/{pid}/mem")).ok()?;
        Some(Memory { file })
    }
    pub fn write(&self, at: u64, bytes: &[u8]) -> bool {
        self.file.write_all_at(bytes, at).is_ok()
    }
    pub fn word(&self, at: u64) -> Option<u64> {
        let mut b = [0; 8];
        dream_lower::Memory::read(self, at, &mut b).then(|| u64::from_le_bytes(b))
    }
}
impl dream_lower::Memory for Memory {
    fn read(&self, at: u64, into: &mut [u8]) -> bool {
        self.file.read_exact_at(into, at).is_ok()
    }
}

pub fn registers(pid: i32) -> Registers {
    let mut r = Registers::default();
    unsafe { ptrace(GET_REGISTERS, pid, 0, &raw mut r as usize) };
    r
}
pub fn set_registers(pid: i32, r: &Registers) {
    unsafe { ptrace(SET_REGISTERS, pid, 0, r as *const Registers as usize) };
}

fn resume(how: i32, pid: i32, signal: i32) {
    unsafe { ptrace(how, pid, 0, signal as usize) };
}

pub enum Stepped {
    Done(Option<i32>),
    Crashed(i32),
    Gone(i32),
}

pub fn step(pid: i32) -> Stepped {
    let mut later = None;
    resume(STEP, pid, 0);
    let mut status = 0;
    loop {
        let n = unsafe { waitpid(pid, &mut status, ANY_KIND) };
        if n < 0 && std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            return Stepped::Gone(0);
        }
        if n != pid {
            continue;
        }
        if status & 0xff != 0x7f {
            return Stepped::Gone(status);
        }
        let signal = status >> 8 & 0xff;
        if signal == TRAP {
            return Stepped::Done(later);
        }
        if CRASHES.contains(&signal) {
            return Stepped::Crashed(signal);
        }
        later = Some(signal);
        resume(STEP, pid, 0);
    }
}

pub trait Watcher {
    fn started(&mut self, _pid: i32) {}
    fn crashed(&mut self, _pid: i32, _signal: i32) {}
    fn trapped(&mut self, _pid: i32) -> Option<Stepped> {
        None
    }
    fn leaving(&mut self, _pid: i32) {}
}

pub enum End {
    Exit(u8),
    Signal(i32),
}

impl End {
    pub fn finish(self) -> std::process::ExitCode {
        match self {
            End::Exit(code) => code.into(),
            End::Signal(signal) => {
                set_handler(signal, 0, 0);
                unsafe { kill(getpid(), signal) };
                ((128 + signal) as u8).into()
            }
        }
    }
}

pub fn watch(program: &Path, args: &[OsString], watcher: &mut dyn Watcher) -> Option<End> {
    let mut command = crate::process::command(program, args);
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    for s in FORWARDED {
        set_handler(s, forward as *const () as usize, SA_SIGINFO);
    }
    let Ok(child) = command.spawn() else {
        FORWARDED.iter().for_each(|s| set_handler(*s, 0, 0));
        return None;
    };
    let main = child.id() as i32;
    PROGRAM.store(main, Ordering::Relaxed);
    let mut known = vec![];
    let mut children = vec![];
    let mut gone = None;
    loop {
        let mut status = 0;
        let pid = match gone.take() {
            Some((pid, how)) => {
                status = how;
                pid
            }
            None => unsafe { waitpid(-1, &mut status, ANY_KIND) },
        };
        if pid < 0 {
            if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Some(End::Exit(0));
        }
        if status & 0xff != 0x7f {
            known.retain(|p| *p != pid);
            children.retain(|p| *p != pid);
            if pid != main {
                continue;
            }
            PROGRAM.store(0, Ordering::Relaxed);
            for p in children {
                unsafe { kill(p, STOP) };
                unsafe { waitpid(p, &mut status, ANY_KIND) };
                resume(DETACH, p, 0);
                unsafe { kill(p, 18) };
            }
            return Some(match status & 0x7f {
                0 => End::Exit((status >> 8) as u8),
                signal => End::Signal(signal),
            });
        }
        let (mut signal, event) = (status >> 8 & 0xff, status >> 16);
        if !known.contains(&pid) {
            known.push(pid);
            let die = if pid == main { DIE_WITH_US } else { 0 };
            unsafe { ptrace(SET_OPTIONS, pid, 0, FOLLOW_FORKS | FOLLOW_THREADS | NOTICE_EXEC | NOTICE_EXIT | die) };
            if pid == main {
                watcher.started(pid);
            }
            resume(CONTINUE, pid, 0);
            continue;
        }
        if event == EVENT_EXEC {
            known.retain(|p| *p != pid);
            children.retain(|p| *p != pid);
            resume(DETACH, pid, 0);
            continue;
        }
        if event == EVENT_EXIT {
            watcher.leaving(pid);
        }
        if event == 1 || event == 2 {
            let mut new = 0u64;
            unsafe { ptrace(EVENT_MESSAGE, pid, 0, &raw mut new as usize) };
            children.push(new as i32);
        }
        if event != 0 {
            resume(CONTINUE, pid, 0);
            continue;
        }
        if signal == TRAP
            && let Some(stepped) = watcher.trapped(pid)
        {
            match stepped {
                Stepped::Done(later) => {
                    resume(CONTINUE, pid, later.unwrap_or(0));
                    continue;
                }
                Stepped::Crashed(s) => signal = s,
                Stepped::Gone(status) => {
                    gone = Some((pid, status));
                    continue;
                }
            }
        }
        if CRASHES.contains(&signal) {
            watcher.crashed(pid, signal);
        }
        resume(CONTINUE, pid, signal);
    }
}
