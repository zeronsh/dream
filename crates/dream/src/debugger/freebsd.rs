pub use super::elf::symbols;
use super::machine::{Registers, TRAP_SIGNAL};
use super::tracee::{End, Stepped, Watcher, kill};
use std::ffi::OsString;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{Duration, Instant};

unsafe extern "C" {
    fn ptrace(request: i32, pid: i32, address: usize, data: i32) -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn sigaction(signal: i32, new: *const Handler, old: *mut Handler) -> i32;
}

#[repr(C)]
struct Handler {
    function: usize,
    flags: i32,
    mask: [u32; 4],
}

const TRACE_ME: i32 = 0;
const CONTINUE: i32 = 7;
const STEP: i32 = 9;
const DETACH: i32 = 11;
const MOVE_BYTES: i32 = 12;
const ABOUT_THREAD: i32 = 13;
const COUNT_THREADS: i32 = 14;
const LIST_THREADS: i32 = 15;
const HOLD_THREAD: i32 = 18;
const LET_THREAD_GO: i32 = 19;
const FOLLOW_FORKS: i32 = 23;
const SET_NOTICES: i32 = 26;
const GET_REGISTERS: i32 = 33;
const SET_REGISTERS: i32 = 34;
const CALL_THERE: i32 = 44;

const NOTICE_EXEC: i32 = 1;
const NOTICE_CALL: i32 = 2;
const NOTICE_RETURN: i32 = 4;
const NOTICE_FORK: i32 = 8;

const AT_CALL: i32 = 4;
const AT_RETURN: i32 = 8;
const AT_EXEC: i32 = 0x10;
const IS_NEW: i32 = 0x80;
const AT_ANY_NOTICE: i32 = 0xfdc;

const READ: i32 = 1;
const WRITE: i32 = 2;
const HERE: usize = 1;
const NO_WAIT: i32 = 1;
pub const TRAP: i32 = 5;
const STOP: i32 = 17;
const GO_ON: i32 = 19;
const LONGEST_GOODBYE: Duration = Duration::from_secs(1);
const SA_SIGINFO: i32 = 0x40;
const SENT_BY_A_PROCESS: i32 = 0x10001;
const FORWARDED: [i32; 6] = [1, 2, 3, 30, 31, 15];
const CRASHES: [i32; 5] = [4, 10, 8, 11, TRAP_SIGNAL];

const EXIT: u64 = 1;
const WRITE_FILE: u32 = 4;
const PROCESS_NUMBER: u64 = 20;
const UNMAP: u32 = 73;
const MAP: u32 = 477;
const BYTES_OF_SYSCALL: u64 = 2;
const ERROR_STREAM: u64 = 2;

static PROGRAM: AtomicI32 = AtomicI32::new(0);
static STOPPED: AtomicI32 = AtomicI32::new(0);

extern "C" fn forward(signal: i32, info: *const i32, _: *const u8) {
    let (code, sender) = unsafe { (*info.add(2), *info.add(3)) };
    let program = PROGRAM.load(Ordering::Relaxed);
    if program > 0 && code == SENT_BY_A_PROCESS && sender != program {
        kill(program, signal);
    }
}

pub fn set_handler(signal: i32, function: usize, flags: i32) {
    let new = Handler { function, flags, mask: [0; 4] };
    unsafe { sigaction(signal, &new, std::ptr::null_mut()) };
}

pub struct Memory {
    pid: i32,
}
impl Memory {
    pub fn of(pid: i32) -> Option<Memory> {
        Some(Memory { pid })
    }
    fn moved(&self, how: i32, at: u64, here: usize, len: usize) -> bool {
        let order = [how as usize, at as usize, here, len];
        len == 0 || unsafe { ptrace(MOVE_BYTES, self.pid, order.as_ptr() as usize, 0) } == 0 && order_is_done(&order, len)
    }
    pub fn write(&self, at: u64, bytes: &[u8]) -> bool {
        self.moved(WRITE, at, bytes.as_ptr() as usize, bytes.len())
    }
    pub fn word(&self, at: u64) -> Option<u64> {
        let mut b = [0; 8];
        dream_lower::Memory::read(self, at, &mut b).then(|| u64::from_le_bytes(b))
    }
}
impl dream_lower::Memory for Memory {
    fn read(&self, at: u64, into: &mut [u8]) -> bool {
        self.moved(READ, at, into.as_mut_ptr() as usize, into.len())
    }
}
fn order_is_done(order: &[usize; 4], len: usize) -> bool {
    unsafe { (&raw const order[3]).read_volatile() == len }
}

pub fn registers(pid: i32) -> Registers {
    let mut r = Registers::default();
    unsafe { ptrace(GET_REGISTERS, pid, &raw mut r as usize, 0) };
    r
}
pub fn set_registers(pid: i32, r: &Registers) {
    unsafe { ptrace(SET_REGISTERS, pid, std::ptr::from_ref(r) as usize, 0) };
}

pub fn slide() -> u64 {
    0
}

#[repr(C)]
struct Call {
    results: [u64; 2],
    error: u64,
    number: u32,
    count: u32,
    arguments: *const u64,
}

fn call_there(thread: i32, number: u32, arguments: &[u64]) -> Option<u64> {
    let mut call = Call { results: [0; 2], error: 0, number, count: arguments.len() as u32, arguments: arguments.as_ptr() };
    let made = unsafe { ptrace(CALL_THERE, thread, &raw mut call as usize, size_of::<Call>() as i32) } == 0;
    unsafe { waitpid(STOPPED.load(Ordering::Relaxed), &mut 0, NO_WAIT) };
    (made && call.error == 0).then_some(call.results[0])
}

fn tell_there(thread: i32, text: &str) -> Option<()> {
    const READ_WRITE: u64 = 3;
    const PRIVATE_MEMORY: u64 = 0x1002;
    let len = text.len() as u64;
    let room = call_there(thread, MAP, &[0, len, READ_WRITE, PRIVATE_MEMORY, u64::MAX, 0])?;
    let is_there = Memory { pid: thread }.write(room, text.as_bytes());
    let written = if is_there { call_there(thread, WRITE_FILE, &[ERROR_STREAM, room, len]) } else { None };
    call_there(thread, UNMAP, &[room, len]);
    written.map(|_| ())
}

pub fn tell(pid: i32, text: &str, itself: bool) {
    if !itself || tell_there(pid, text).is_none() {
        super::say(text);
    }
}

#[repr(C)]
struct About {
    thread: i32,
    event: i32,
    flags: i32,
    rest: [i32; 34],
    child: i32,
    call: u32,
    arguments: u32,
}
fn about(pid: i32) -> About {
    let mut a = About { thread: pid, event: 0, flags: 0, rest: [0; 34], child: 0, call: 0, arguments: 0 };
    unsafe { ptrace(ABOUT_THREAD, pid, &raw mut a as usize, size_of::<About>() as i32) };
    a
}

fn resume(how: i32, pid: i32, signal: i32) {
    unsafe { ptrace(how, pid, HERE, signal) };
}

fn notice(pid: i32, what: i32) {
    unsafe { ptrace(SET_NOTICES, pid, &raw const what as usize, size_of::<i32>() as i32) };
}

fn others(pid: i32, thread: i32) -> Vec<i32> {
    let count = unsafe { ptrace(COUNT_THREADS, pid, 0, 0) }.max(1);
    let mut all = vec![0i32; count as usize];
    let listed = unsafe { ptrace(LIST_THREADS, pid, all.as_mut_ptr() as usize, count) };
    all.truncate(listed.max(0) as usize);
    all.retain(|t| *t != thread);
    all
}

fn wait_for(pid: i32, status: &mut i32) -> i32 {
    loop {
        let n = unsafe { waitpid(pid, status, 0) };
        if n >= 0 || std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            STOPPED.store(n, Ordering::Relaxed);
            return n;
        }
    }
}

pub fn step(thread: i32) -> Stepped {
    let pid = STOPPED.load(Ordering::Relaxed);
    let others = others(pid, thread);
    others.iter().for_each(|t| resume(HOLD_THREAD, *t, 0));
    let stepped = step_alone(pid, thread);
    others.iter().for_each(|t| resume(LET_THREAD_GO, *t, 0));
    stepped
}

fn step_alone(pid: i32, thread: i32) -> Stepped {
    let mut later = None;
    loop {
        resume(STEP, thread, 0);
        let mut status = 0;
        if wait_for(pid, &mut status) != pid {
            return Stepped::Gone(0);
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
    }
}

fn let_go(mut children: Vec<i32>) {
    children.iter().for_each(|p| drop(kill(*p, STOP)));
    let end = Instant::now() + LONGEST_GOODBYE;
    while !children.is_empty() && Instant::now() < end {
        let mut status = 0;
        match unsafe { waitpid(-1, &mut status, NO_WAIT) } {
            0 => std::thread::sleep(Duration::from_millis(1)),
            p if p > 0 => {
                children.retain(|c| *c != p);
                if status & 0xff == 0x7f {
                    resume(DETACH, p, 0);
                    kill(p, GO_ON);
                }
            }
            _ if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted => {}
            _ => return,
        }
    }
    children.into_iter().for_each(|p| drop(kill(p, GO_ON)));
}

struct Crashed {
    pid: i32,
    threads: Vec<i32>,
    held: Option<(i32, Registers)>,
}

pub fn watch(program: &Path, args: &[OsString], watcher: &mut dyn Watcher) -> Option<End> {
    let mut command = crate::process::command(program, args);
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    for s in FORWARDED {
        set_handler(s, forward as *const () as usize, SA_SIGINFO);
    }
    let Ok(child) = crate::process::start(&mut command) else {
        FORWARDED.iter().for_each(|s| set_handler(*s, 0, 0));
        return None;
    };
    let main = child.id() as i32;
    PROGRAM.store(main, Ordering::Relaxed);
    let mut children = vec![];
    let mut is_started = false;
    let mut crashed: Vec<Crashed> = vec![];
    let mut gone = None;
    loop {
        let mut status = 0;
        let pid = match gone.take() {
            Some((pid, how)) => {
                status = how;
                pid
            }
            None => wait_for(-1, &mut status),
        };
        if pid < 0 {
            return Some(End::Exit(0));
        }
        if status & 0xff != 0x7f {
            children.retain(|p| *p != pid);
            for thread in crashed.extract_if(.., |c| c.pid == pid).flat_map(|c| c.threads) {
                watcher.leaving(thread);
            }
            if pid != main {
                continue;
            }
            PROGRAM.store(0, Ordering::Relaxed);
            let_go(children);
            return Some(match status & 0x7f {
                0 => End::Exit(status >> 8 & 0xff),
                signal => End::Signal(signal),
            });
        }
        let mut signal = status >> 8 & 0xff;
        let About { thread, flags, call, .. } = about(pid);
        if pid == main && !is_started {
            is_started = true;
            unsafe { ptrace(FOLLOW_FORKS, pid, 0, 1) };
            notice(pid, NOTICE_EXEC | NOTICE_FORK);
            watcher.started(thread);
            resume(CONTINUE, pid, 0);
            continue;
        }
        if flags & AT_EXEC != 0 {
            children.retain(|p| *p != pid);
            resume(DETACH, pid, 0);
            continue;
        }
        if flags & IS_NEW != 0 {
            children.push(pid);
            notice(pid, NOTICE_EXEC | NOTICE_FORK);
        }
        if let Some(crash) = crashed.iter_mut().find(|c| c.pid == pid) {
            if flags & AT_CALL != 0 && call as u64 == EXIT && crash.held.is_none() {
                let r = registers(thread);
                let mut harmless = r;
                harmless.set(0, PROCESS_NUMBER);
                set_registers(thread, &harmless);
                crash.held = Some((thread, r));
                notice(pid, NOTICE_EXEC | NOTICE_FORK | NOTICE_RETURN);
            } else if flags & AT_RETURN != 0
                && let Some((holder, r)) = &crash.held
                && *holder == thread
            {
                let mut again = *r;
                again.set(0, EXIT);
                again.set_pc(r.pc() - BYTES_OF_SYSCALL);
                for left in std::mem::take(&mut crash.threads) {
                    watcher.leaving(left);
                }
                set_registers(thread, &again);
                notice(pid, NOTICE_EXEC | NOTICE_FORK);
            }
        }
        if flags & AT_ANY_NOTICE != 0 {
            resume(CONTINUE, pid, 0);
            continue;
        }
        if signal == TRAP
            && let Some(stepped) = watcher.trapped(thread)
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
            watcher.crashed(thread, signal);
            match crashed.iter_mut().find(|c| c.pid == pid) {
                Some(c) => c.threads.push(thread),
                None => crashed.push(Crashed { pid, threads: vec![thread], held: None }),
            }
            notice(pid, NOTICE_EXEC | NOTICE_FORK | NOTICE_CALL);
        }
        resume(CONTINUE, pid, signal);
    }
}

pub fn told_beside(_: &Path, _: &Registers, _: &Memory) -> Option<String> {
    None
}

pub fn handed_over(_: &str) -> Option<(Registers, Memory)> {
    None
}
