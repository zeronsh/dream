pub use super::elf::symbols;
use super::machine::{Registers, TRAP_SIGNAL};
use super::tracee::{End, Stepped, Watcher, kill};
use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi::OsString;
use std::fs::File;
use std::io::Write as _;
use std::os::fd::AsFd as _;
use std::os::unix::fs::FileExt;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{Duration, Instant};

unsafe extern "C" {
    fn ptrace(request: i32, pid: i32, address: usize, data: usize) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn syscall(number: i64, ...) -> i64;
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
const GET_REGISTERS: i32 = 0x4204;
const SET_REGISTERS: i32 = 0x4205;
const GENERAL: usize = 1;
const DETACH: i32 = 17;
const SET_OPTIONS: i32 = 0x4200;
const EVENT_MESSAGE: i32 = 0x4201;
const FOLLOW_FORKS: usize = 2 | 4;
const FOLLOW_THREADS: usize = 8;
const NOTICE_EXEC: usize = 16;
const NOTICE_EXIT: usize = 64;
const FOLLOWED: usize = FOLLOW_FORKS | FOLLOW_THREADS | NOTICE_EXEC | NOTICE_EXIT;
const DIE_WITH_US: usize = 0x10_0000;
const EVENT_EXEC: i32 = 4;
const EVENT_EXIT: i32 = 6;
const ANY_KIND: i32 = 0x4000_0000;
const AT_ONCE: i32 = 1;
pub const TRAP: i32 = 5;
const STOP: i32 = 19;
const LONGEST_GOODBYE: Duration = Duration::from_secs(1);
const SIGNAL_THREAD: i64 = if cfg!(target_arch = "x86_64") { 234 } else { 131 };
const SA_SIGINFO: i32 = 4;
const FORWARDED: [i32; 6] = [1, 2, 3, 10, 12, 15];

const CRASHES: [i32; 5] = [4, 7, 8, 11, TRAP_SIGNAL];

static PROGRAM: AtomicI32 = AtomicI32::new(0);
static WAITING: Mutex<VecDeque<(i32, i32)>> = Mutex::new(VecDeque::new());

extern "C" fn forward(signal: i32, info: *const i32, _: *const u8) {
    let (code, sender) = unsafe { (*info.add(2), *info.add(4)) };
    let program = PROGRAM.load(Ordering::Relaxed);
    if program > 0 && code <= 0 && sender != program {
        kill(program, signal);
    }
}

pub fn set_handler(signal: i32, function: usize, flags: i32) {
    let new = Handler { function, mask: [0; 16], flags, restorer: 0 };
    unsafe { sigaction(signal, &new, std::ptr::null_mut()) };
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
    let place = [&raw mut r as usize, size_of::<Registers>()];
    unsafe { ptrace(GET_REGISTERS, pid, GENERAL, place.as_ptr() as usize) };
    r
}
pub fn set_registers(pid: i32, r: &Registers) {
    let place = [r as *const Registers as usize, size_of::<Registers>()];
    unsafe { ptrace(SET_REGISTERS, pid, GENERAL, place.as_ptr() as usize) };
}

pub fn told_beside(program: &Path, r: &Registers, memory: &Memory) -> Option<String> {
    let words = unsafe { std::slice::from_raw_parts((&raw const *r).cast::<u64>(), size_of::<Registers>() / 8) };
    let words: Vec<String> = words.iter().map(|w| format!("{w:x}")).collect();
    let mut teller = Command::new(std::env::current_exe().ok()?);
    teller.arg(crate::cli::TELLER).arg(program).arg(words.join(",")).args(std::env::args_os().skip(1));
    let told = teller.stdin(memory.file.try_clone().ok()?).stderr(Stdio::null()).output().ok()?;
    told.status.success().then(|| String::from_utf8(told.stdout).ok())?
}

pub fn handed_over(registers: &str) -> Option<(Registers, Memory)> {
    let mut r = Registers::default();
    let words = unsafe { std::slice::from_raw_parts_mut((&raw mut r).cast::<u64>(), size_of::<Registers>() / 8) };
    let given: Vec<u64> = registers.split(',').map(|w| u64::from_str_radix(w, 16)).collect::<Result<_, _>>().ok()?;
    if given.len() != words.len() {
        return None;
    }
    words.copy_from_slice(&given);
    let file = File::from(std::io::stdin().as_fd().try_clone_to_owned().ok()?);
    Some((r, Memory { file }))
}

pub fn slide() -> u64 {
    0
}

pub fn tell(pid: i32, text: &str, itself: bool) {
    let own = itself.then(|| File::options().append(true).open(format!("/proc/{pid}/fd/2")));
    if !own.and_then(std::result::Result::ok).is_some_and(|mut f| f.write_all(text.as_bytes()).is_ok()) {
        super::say(text);
    }
}

fn resume(how: i32, pid: i32, signal: i32) {
    unsafe { ptrace(how, pid, 0, signal as usize) };
}

fn state(pid: i32) -> char {
    let said = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
    said.rsplit(") ").next().and_then(|rest| rest.chars().next()).unwrap_or('X')
}
fn has_ended(pid: i32) -> bool {
    matches!(state(pid), 'Z' | 'X')
}
fn process_of(thread: i32) -> i32 {
    let said = std::fs::read_to_string(format!("/proc/{thread}/status")).unwrap_or_default();
    said.lines().find_map(|l| l.strip_prefix("Tgid:")).and_then(|n| n.trim().parse().ok()).unwrap_or(thread)
}

#[derive(Default)]
struct Threads {
    process: HashMap<i32, i32>,
    stops_later: HashSet<i32>,
}

impl Threads {
    fn forget(&mut self, thread: i32) {
        self.process.remove(&thread);
        self.stops_later.remove(&thread);
    }

    fn hold_others(&mut self, thread: i32) -> Vec<i32> {
        let process = self.process[&thread];
        let others: Vec<i32> = self.process.iter().filter(|(t, p)| **p == process && **t != thread).map(|(t, _)| *t).collect();
        let running = others.into_iter().filter(|t| !WAITING.lock().unwrap().iter().any(|w| w.0 == *t));
        let asked: Vec<i32> = running.filter(|t| self.stops_later.contains(t) || unsafe { syscall(SIGNAL_THREAD, process, *t, STOP) } == 0).collect();
        asked.into_iter().filter(|t| self.is_held(*t)).collect()
    }

    fn outlives_us(&mut self, main: i32, does: bool) -> bool {
        let options = FOLLOWED | if does { 0 } else { DIE_WITH_US };
        let is_set = || unsafe { ptrace(SET_OPTIONS, main, 0, options) } == 0;
        if is_set() {
            return true;
        }
        let is_asked = self.stops_later.contains(&main) || unsafe { syscall(SIGNAL_THREAD, main, main, STOP) } == 0;
        if !is_asked || !self.is_held(main) {
            return false;
        }
        let is_set = is_set();
        resume(CONTINUE, main, 0);
        is_set
    }

    fn is_held(&mut self, thread: i32) -> bool {
        let mut status = 0;
        loop {
            match unsafe { waitpid(thread, &mut status, ANY_KIND | AT_ONCE) } {
                0 if matches!(state(thread), 'Z' | 'X' | 'D') => {
                    self.stops_later.insert(thread);
                    return false;
                }
                0 => std::thread::yield_now(),
                n if n < 0 => return false,
                _ if status == STOP << 8 | 0x7f => {
                    self.stops_later.remove(&thread);
                    return true;
                }
                _ => {
                    WAITING.lock().unwrap().push_back((thread, status));
                    self.stops_later.insert(thread);
                    return false;
                }
            }
        }
    }
}

fn leaves(status: i32) -> bool {
    status & 0xff != 0x7f || status >> 16 == EVENT_EXIT
}

pub fn step(pid: i32) -> Stepped {
    let mut later = None;
    let mut one_leaves = WAITING.lock().unwrap().iter().any(|w| leaves(w.1));
    resume(STEP, pid, 0);
    let mut status = 0;
    loop {
        let n = unsafe { waitpid(-1, &mut status, if one_leaves { ANY_KIND | AT_ONCE } else { ANY_KIND }) };
        if n < 0 && std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            return Stepped::Gone(0);
        }
        if n == 0 {
            if has_ended(pid) {
                return Stepped::Gone(0);
            }
            std::thread::yield_now();
        }
        if n <= 0 {
            continue;
        }
        if n != pid {
            one_leaves |= leaves(status);
            WAITING.lock().unwrap().push_back((n, status));
            continue;
        }
        if status & 0xff != 0x7f || status >> 16 != 0 {
            WAITING.lock().unwrap().push_back((pid, status));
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

fn let_go(mut processes: Vec<i32>) {
    let (mut free, mut asked) = (HashSet::new(), HashSet::new());
    let end = Instant::now() + LONGEST_GOODBYE;
    loop {
        let mut left = vec![];
        for process in &processes {
            let listed = std::fs::read_dir(format!("/proc/{process}/task")).into_iter().flatten().flatten();
            let threads = listed.filter_map(|t| t.file_name().to_str()?.parse().ok());
            left.extend(threads.filter(|t: &i32| !free.contains(t)).map(|t| (*process, t)));
        }
        if left.is_empty() || Instant::now() > end {
            break;
        }
        for (process, thread) in left {
            match said_by(thread) {
                Said::Stop(how) => {
                    let (signal, event) = (how >> 8 & 0xff, how >> 16);
                    if event == 1 || event == 2 {
                        let mut child = 0u64;
                        unsafe { ptrace(EVENT_MESSAGE, thread, 0, &raw mut child as usize) };
                        processes.push(child as i32);
                    }
                    let its_own = event == 0 && ![STOP, TRAP].contains(&signal);
                    resume(DETACH, thread, if its_own { signal } else { 0 });
                    free.insert(thread);
                }
                Said::End => {
                    free.insert(thread);
                }
                Said::Nothing if asked.insert(thread) => {
                    unsafe { syscall(SIGNAL_THREAD, process, thread, STOP) };
                }
                Said::Nothing => std::thread::yield_now(),
            }
        }
    }
    for process in processes {
        kill(process, 18);
    }
}

enum Said {
    Stop(i32),
    End,
    Nothing,
}

fn said_by(thread: i32) -> Said {
    let mut waiting = WAITING.lock().unwrap();
    let mut status = 0;
    let told = match waiting.iter().position(|w| w.0 == thread).and_then(|at| waiting.remove(at)) {
        Some((_, how)) => {
            status = how;
            thread
        }
        None => unsafe { waitpid(thread, &mut status, ANY_KIND | AT_ONCE) },
    };
    match told {
        0 if !has_ended(thread) => Said::Nothing,
        n if n > 0 && status & 0xff == 0x7f => Said::Stop(status),
        _ => Said::End,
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
    let Ok(child) = crate::process::start(&mut command) else {
        FORWARDED.iter().for_each(|s| set_handler(*s, 0, 0));
        return None;
    };
    let main = child.id() as i32;
    PROGRAM.store(main, Ordering::Relaxed);
    let mut known = Threads::default();
    let mut children = vec![];
    let mut new = vec![];
    loop {
        let mut status = 0;
        let waiting = WAITING.lock().unwrap().pop_front();
        let pid = match waiting {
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
            known.forget(pid);
            children.retain(|p| *p != pid);
            new.retain(|p| *p != pid);
            if pid != main {
                continue;
            }
            PROGRAM.store(0, Ordering::Relaxed);
            children.extend(known.process.values().filter(|p| **p != main));
            let_go(children);
            return Some(match status & 0x7f {
                0 => End::Exit(status >> 8 & 0xff),
                signal => End::Signal(signal),
            });
        }
        let (mut signal, event) = (status >> 8 & 0xff, status >> 16);
        if !known.process.contains_key(&pid) {
            known.process.insert(pid, process_of(pid));
            let die = if pid == main { DIE_WITH_US } else { 0 };
            unsafe { ptrace(SET_OPTIONS, pid, 0, FOLLOWED | die) };
            if pid == main {
                watcher.started(pid);
                resume(CONTINUE, pid, 0);
                continue;
            }
            new.push(pid);
        }
        if event == 0 && signal == STOP && new.contains(&pid) {
            new.retain(|p| *p != pid);
            resume(CONTINUE, pid, 0);
            continue;
        }
        if event == EVENT_EXEC {
            known.forget(pid);
            children.retain(|p| *p != pid);
            new.retain(|p| *p != pid);
            resume(DETACH, pid, 0);
            continue;
        }
        if event == EVENT_EXIT {
            watcher.leaving(pid);
        }
        if event == 1 || event == 2 {
            let mut child = 0u64;
            unsafe { ptrace(EVENT_MESSAGE, pid, 0, &raw mut child as usize) };
            children.push(child as i32);
        }
        if event != 0 {
            resume(CONTINUE, pid, 0);
            continue;
        }
        if signal == STOP && known.stops_later.remove(&pid) {
            resume(CONTINUE, pid, 0);
            continue;
        }
        let held = if signal == TRAP { known.hold_others(pid) } else { vec![] };
        let is_outlived = (signal == TRAP || CRASHES.contains(&signal)) && watcher.takes_long() && known.outlives_us(main, true);
        let trapped = if signal == TRAP { watcher.trapped(pid) } else { None };
        held.into_iter().for_each(|t| resume(CONTINUE, t, 0));
        let crashed = match &trapped {
            Some(Stepped::Crashed(s)) => Some(*s),
            None if CRASHES.contains(&signal) => Some(signal),
            _ => None,
        };
        if let Some(s) = crashed {
            signal = s;
            watcher.crashed(pid, s);
        }
        if is_outlived {
            known.outlives_us(main, false);
        }
        match trapped {
            Some(Stepped::Done(later)) => {
                let later = later.filter(|s| *s != STOP || !known.stops_later.remove(&pid));
                resume(CONTINUE, pid, later.unwrap_or(0));
                continue;
            }
            Some(Stepped::Gone(_)) => continue,
            _ => {}
        }
        resume(CONTINUE, pid, signal);
    }
}
