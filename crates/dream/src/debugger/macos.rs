use super::machine::{BREAK, Registers, TRAP_SIGNAL};
use super::tracee::{End, Stepped, Watcher, kill};
use dream_link::{CALL_WRITE_ON_ARM, LEAVE_ON_ARM, SYSTEM_ON_ARM};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::ffi::OsString;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::sync::atomic::{AtomicI32, AtomicU32, AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

const TRACE_ME: i32 = 0;
const SIGNALS_ARE_EXCEPTIONS: i32 = 12;
const PASS_SIGNAL: i32 = 13;
const ONLY_STOPPED: i32 = 0x7f;
pub const TRAP: i32 = 5;
const SA_SIGINFO: i32 = 0x40;
const FORWARDED: [i32; 6] = [1, 2, 3, 30, 31, 15];

const ACCESS: u32 = 1;
const INSTRUCTION: u32 = 2;
const ARITHMETIC: u32 = 3;
const SOFTWARE: u32 = 5;
const BREAKPOINT: u32 = 6;
const WATCHED: u32 = 1 << ACCESS | 1 << INSTRUCTION | 1 << ARITHMETIC | 1 << SOFTWARE | 1 << BREAKPOINT;
const SIGNAL_CODE: i64 = 0x10003;
const IDENTITY_AND_LONG_CODES: u32 = 1 | 0x8000_0000;
const NO_STATE: i32 = 5;
const MOST_PORTS: usize = 32;

const SEND: i32 = 1;
const RECEIVE: i32 = 2;
const WITH_LIMIT: i32 = 0x100;
const LOOK_AGAIN_MS: u32 = 500;
const MOST_LOOKS: u32 = 20;
const RECEIVE_RIGHT: u32 = 1;
const MAKE_SEND: u32 = 20;
const EXCEPTION: u32 = 2405;
const ENDED: u32 = 1;
const ANSWERS: u32 = 100;
const HANDLED: u32 = 0;
const NOT_HANDLED: u32 = 5;

const GENERAL: i32 = 6;
const DEBUG: i32 = 15;
const NEON: i32 = 17;
const DEBUG_WORDS: usize = 65;
const NEON_WORDS: usize = 66;
const CONTROL: usize = 64;
const ONE_STEP: u64 = 1;
const READ_WRITE_COPY: i32 = 1 | 2 | 0x10;
const READ_EXECUTE: i32 = 1 | 4;
const ANYWHERE: i32 = 1;
const CACHES: u32 = 1;
const BOTH_CACHES: i32 = 6;
const PAGE: u64 = 16 << 10;
const REGION_BASIC: i32 = 9;
const LONGEST_PATH: usize = 4096;
const START: &str = "_start";
const GREETING: u32 = 0xd420_0000 | 0x5ca3 << 5;
const ERROR_STREAM: u64 = 2;

unsafe extern "C" {
    static mach_task_self_: u32;
    fn mach_port_allocate(task: u32, right: u32, name: *mut u32) -> i32;
    fn mach_port_insert_right(task: u32, name: u32, right: u32, kind: u32) -> i32;
    fn mach_port_deallocate(task: u32, name: u32) -> i32;
    fn mach_msg(message: *mut u32, options: i32, sent: u32, room: u32, from: u32, limit: u32, notify: u32) -> i32;
    fn task_swap_exception_ports(task: u32, mask: u32, port: u32, behavior: u32, flavor: i32, masks: *mut u32, count: *mut u32, ports: *mut u32, behaviors: *mut u32, flavors: *mut i32) -> i32;
    fn task_set_exception_ports(task: u32, mask: u32, port: u32, behavior: u32, flavor: i32) -> i32;
    fn task_suspend(task: u32) -> i32;
    fn task_resume(task: u32) -> i32;
    fn pid_for_task(task: u32, pid: *mut i32) -> i32;
    fn proc_pidpath(pid: i32, into: *mut u8, room: u32) -> i32;
    fn thread_get_state(thread: u32, flavor: i32, state: *mut u64, words: *mut u32) -> i32;
    fn thread_set_state(thread: u32, flavor: i32, state: *const u64, words: u32) -> i32;
    fn mach_vm_region(task: u32, at: *mut u64, size: *mut u64, flavor: i32, info: *mut i32, words: *mut u32, object: *mut u32) -> i32;
    fn mach_vm_read_overwrite(task: u32, at: u64, size: u64, into: u64, got: *mut u64) -> i32;
    fn mach_vm_write(task: u32, at: u64, from: usize, size: u32) -> i32;
    fn mach_vm_protect(task: u32, at: u64, size: u64, most: i32, allowed: i32) -> i32;
    fn mach_vm_machine_attribute(task: u32, at: u64, size: u64, attribute: u32, value: *mut i32) -> i32;
    fn mach_vm_allocate(task: u32, at: *mut u64, size: u64, flags: i32) -> i32;
    fn mach_vm_deallocate(task: u32, at: u64, size: u64) -> i32;
    fn ptrace(request: i32, pid: i32, address: usize, data: i32) -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn sigaction(signal: i32, new: *const Handler, old: *mut Handler) -> i32;
}

#[repr(C)]
struct Handler {
    function: usize,
    mask: u32,
    flags: i32,
}

static PROGRAM: AtomicI32 = AtomicI32::new(0);
static PORT: AtomicU32 = AtomicU32::new(0);
static SLIDE: AtomicU64 = AtomicU64::new(0);
static START_CODE: AtomicU64 = AtomicU64::new(0);
static STOPPED: Mutex<Option<HashMap<i32, Stop>>> = Mutex::new(None);
static WAITING: Mutex<VecDeque<Event>> = Mutex::new(VecDeque::new());
static NAMES: Mutex<BTreeSet<u32>> = Mutex::new(BTreeSet::new());
static PATH: OnceLock<Vec<u8>> = OnceLock::new();

extern "C" fn forward(signal: i32, info: *const i32, _: *const u8) {
    let sender = unsafe { *info.add(3) };
    let program = PROGRAM.load(Relaxed);
    if program > 0 && sender != 0 && sender != program {
        kill(program, signal);
    }
}

pub fn set_handler(signal: i32, function: usize, flags: i32) {
    let new = Handler { function, mask: 0, flags };
    unsafe { sigaction(signal, &new, std::ptr::null_mut()) };
}

pub fn slide() -> u64 {
    SLIDE.load(Relaxed)
}

#[derive(Clone, Copy)]
struct Stop {
    id: i32,
    task: u32,
    pid: i32,
    exception: u32,
    codes: [i64; 2],
    answer: [u32; 5],
}

#[derive(Clone, Copy)]
enum Event {
    Stopped(Stop),
    Ended(i32),
}

impl Stop {
    fn thread(&self) -> u32 {
        self.id as u32
    }
    fn signal(&self) -> Option<i32> {
        (self.exception == SOFTWARE && self.codes[0] == SIGNAL_CODE).then_some(self.codes[1] as i32)
    }
    fn go_on(&self, how: u32) {
        STOPPED.lock().unwrap().get_or_insert_default().remove(&self.id);
        let [bits, port, id, order, order_too] = self.answer;
        let mut m = [bits & 0x1f, 36, port, 0, 0, id + ANSWERS, order, order_too, how];
        unsafe { mach_msg(m.as_mut_ptr(), SEND, 36, 0, 0, 0, 0) };
    }
    fn pass(&self, signal: i32) {
        unsafe { ptrace(PASS_SIGNAL, self.pid, self.thread() as usize, signal) };
        self.go_on(HANDLED);
    }
}

fn stop_of(id: i32) -> Option<Stop> {
    STOPPED.lock().unwrap().as_ref()?.get(&id).copied()
}

fn receive() -> Option<Event> {
    let mut m = [0u32; 128];
    let r = unsafe { mach_msg(m.as_mut_ptr(), RECEIVE | WITH_LIMIT, 0, size_of_val(&m) as u32, PORT.load(Relaxed), LOOK_AGAIN_MS, 0) };
    if r != 0 {
        return None;
    }
    if m[5] == ENDED {
        return Some(Event::Ended(m[6] as i32));
    }
    if m[5] != EXCEPTION {
        return None;
    }
    for name in [m[7], m[10]] {
        if !NAMES.lock().unwrap().insert(name) {
            unsafe { mach_port_deallocate(mach_task_self_, name) };
        }
    }
    let long = |i: usize| (m[i] as u64 | (m[i + 1] as u64) << 32) as i64;
    let mut pid = -1;
    unsafe { pid_for_task(m[10], &mut pid) };
    let stop = Stop { id: m[7] as i32, task: m[10], pid, exception: m[15], codes: [long(17), long(19)], answer: [m[0], m[2], m[5], m[13], m[14]] };
    let known = STOPPED.lock().unwrap().get_or_insert_default().insert(stop.id, stop);
    assert!(known.is_none(), "a stopped thread stopped again");
    Some(Event::Stopped(stop))
}

fn next() -> Event {
    let waiting = WAITING.lock().unwrap().pop_front();
    waiting.unwrap_or_else(|| {
        loop {
            if let Some(event) = receive() {
                return event;
            }
        }
    })
}

fn next_of(id: i32) -> Result<Stop, i32> {
    let mut quiet = 0;
    loop {
        match receive() {
            Some(Event::Stopped(s)) if s.id == id => return Ok(s),
            Some(Event::Ended(status)) => {
                WAITING.lock().unwrap().push_back(Event::Ended(status));
                return Err(status);
            }
            Some(other) => WAITING.lock().unwrap().push_back(other),
            None => {
                quiet += 1;
                if registers(id).pc() == 0 || quiet > MOST_LOOKS {
                    return Err(0);
                }
            }
        }
    }
}

pub struct Memory {
    task: u32,
}
impl Memory {
    pub fn of(id: i32) -> Option<Memory> {
        Some(Memory { task: stop_of(id)?.task })
    }
    pub fn write(&self, at: u64, bytes: &[u8]) -> bool {
        let first = at & !(PAGE - 1);
        let size = (at + bytes.len() as u64).next_multiple_of(PAGE) - first;
        unsafe {
            task_suspend(self.task);
            let written = mach_vm_protect(self.task, first, size, 0, READ_WRITE_COPY) == 0 && mach_vm_write(self.task, at, bytes.as_ptr() as usize, bytes.len() as u32) == 0;
            let mut how = BOTH_CACHES;
            mach_vm_machine_attribute(self.task, at, bytes.len() as u64, CACHES, &mut how);
            let runs = mach_vm_protect(self.task, first, size, 0, READ_EXECUTE) == 0;
            task_resume(self.task);
            written && runs
        }
    }
    pub fn word(&self, at: u64) -> Option<u64> {
        let mut b = [0; 8];
        dream_lower::Memory::read(self, at, &mut b).then(|| u64::from_le_bytes(b))
    }
}
impl dream_lower::Memory for Memory {
    fn read(&self, at: u64, into: &mut [u8]) -> bool {
        let mut got = 0;
        let r = unsafe { mach_vm_read_overwrite(self.task, at, into.len() as u64, into.as_mut_ptr() as u64, &mut got) };
        r == 0 && got == into.len() as u64
    }
}

fn state<const N: usize>(id: i32, flavor: i32) -> [u64; N] {
    let (mut all, mut words) = ([0; N], 2 * N as u32);
    unsafe { thread_get_state(id as u32, flavor, all.as_mut_ptr(), &mut words) };
    all
}
fn set_state<const N: usize>(id: i32, flavor: i32, all: &[u64; N]) {
    unsafe { thread_set_state(id as u32, flavor, all.as_ptr(), 2 * N as u32) };
}

pub fn registers(id: i32) -> Registers {
    Registers(state(id, GENERAL))
}
pub fn set_registers(id: i32, r: &Registers) {
    set_state(id, GENERAL, &r.0);
}

fn set_stepping(id: i32, on: bool) {
    let mut all = state::<DEBUG_WORDS>(id, DEBUG);
    all[CONTROL] = if on { all[CONTROL] | ONE_STEP } else { all[CONTROL] & !ONE_STEP };
    set_state(id, DEBUG, &all);
}

pub fn step(id: i32) -> Stepped {
    let Some(mut stop) = stop_of(id) else { return Stepped::Gone(0) };
    let mut later = None;
    set_stepping(id, true);
    stop.go_on(HANDLED);
    loop {
        stop = match next_of(id) {
            Ok(stop) => stop,
            Err(status) => return Stepped::Gone(status),
        };
        if let Some(signal) = stop.signal() {
            later = Some(signal);
            stop.pass(0);
            continue;
        }
        set_stepping(id, false);
        return if stop.exception == BREAKPOINT && stop.codes[1] == 0 { Stepped::Done(later) } else { Stepped::Crashed(TRAP) };
    }
}

fn say(id: i32, text: &str) -> Option<()> {
    let memory = Memory::of(id)?;
    let before = registers(id);
    let vectors = state::<NEON_WORDS>(id, NEON);
    let (back, mut buffer) = (before.pc(), 0);
    let mut old = [0; BREAK.len()];
    if !dream_lower::Memory::read(&memory, back, &mut old) || unsafe { mach_vm_allocate(memory.task, &mut buffer, text.len() as u64, ANYWHERE) } != 0 {
        return None;
    }
    unsafe { mach_vm_write(memory.task, buffer, text.as_ptr() as usize, text.len() as u32) };
    memory.write(back, BREAK);
    let mut call = before;
    [ERROR_STREAM, buffer, text.len() as u64].into_iter().enumerate().for_each(|(i, v)| call.set(i as u8, v));
    call.set(9, CALL_WRITE_ON_ARM);
    call.set(30, back);
    call.set_pc(START_CODE.load(Relaxed) + slide() + SYSTEM_ON_ARM);
    set_registers(id, &call);
    stop_of(id)?.go_on(HANDLED);
    let mut stop = next_of(id).ok()?;
    while let Some(signal) = stop.signal() {
        stop.pass(signal);
        stop = next_of(id).ok()?;
    }
    memory.write(back, &old);
    set_registers(id, &before);
    set_state(id, NEON, &vectors);
    unsafe { mach_vm_deallocate(memory.task, buffer, text.len() as u64) };
    Some(())
}

pub fn tell(id: i32, text: &str, itself: bool) {
    if !itself || say(id, text).is_none() {
        super::say(text);
    }
}

pub fn symbols(program: &Path) -> Option<Vec<(String, u64, u64)>> {
    const SEGMENT: u64 = 0x19;
    const SYMBOLS: u64 = 2;
    const TEXT: u8 = 1;
    const IN_A_SECTION: u8 = 0xe;
    let file = std::fs::read(program).ok()?;
    let number = |at: usize, n: usize| -> Option<u64> { Some(file.get(at..at + n)?.iter().rev().fold(0, |v, b| v << 8 | *b as u64)) };
    let (mut at, mut end, mut table) = (32, None, None);
    for _ in 0..number(16, 4)? {
        match number(at, 4)? {
            SEGMENT if end.is_none() && number(at + 64, 4)? > 0 => end = Some(number(at + 72 + 32, 8)? + number(at + 72 + 40, 8)?),
            SYMBOLS => table = Some([number(at + 8, 4)?, number(at + 12, 4)?, number(at + 16, 4)?].map(|n| n as usize)),
            _ => {}
        }
        at += number(at + 4, 4)? as usize;
    }
    let [from, count, names] = table?;
    let mut found = vec![];
    for s in (0..count).map(|i| from + i * 16) {
        if file.get(s + 4..s + 6)? != [IN_A_SECTION, TEXT] && file.get(s + 4..s + 6)? != [IN_A_SECTION | 1, TEXT] {
            continue;
        }
        let name = file.get(names + number(s, 4)? as usize..)?;
        let len = name.iter().position(|b| *b == 0)?;
        found.push((String::from_utf8_lossy(&name[..len]).into_owned(), number(s + 8, 8)?));
    }
    found.sort_by_key(|f| f.1);
    let ends: Vec<u64> = found.iter().skip(1).map(|f| f.1).chain(end).collect();
    Some(found.into_iter().zip(ends).map(|((name, at), end)| (name, at, end - at)).collect())
}

fn first_address(task: u32) -> u64 {
    let (mut at, mut size, mut info, mut words, mut object) = (0, 0, [0; 9], 9, 0);
    unsafe { mach_vm_region(task, &mut at, &mut size, REGION_BASIC, info.as_mut_ptr(), &mut words, &mut object) };
    at
}

fn path_of(pid: i32) -> Vec<u8> {
    let mut path = vec![0; LONGEST_PATH];
    let n = unsafe { proc_pidpath(pid, path.as_mut_ptr(), LONGEST_PATH as u32) };
    path.truncate(n.max(0) as usize);
    path
}

fn greets(s: &Stop) -> bool {
    let mut there = [0; 4];
    s.exception == BREAKPOINT && dream_lower::Memory::read(&Memory { task: s.task }, registers(s.id).pc(), &mut there) && u32::from_le_bytes(there) == GREETING
}

fn runs_the_program(s: &Stop) -> bool {
    s.pid == PROGRAM.load(Relaxed) || first_address(s.task) == IMAGE + slide() && PATH.get() == Some(&path_of(s.pid))
}

const IMAGE: u64 = 1 << 32;

fn listen() -> Option<u32> {
    let mut port = 0;
    let made = unsafe { mach_port_allocate(mach_task_self_, RECEIVE_RIGHT, &mut port) == 0 && mach_port_insert_right(mach_task_self_, port, port, MAKE_SEND) == 0 };
    PORT.store(port, Relaxed);
    made.then_some(port)
}

fn spawn(command: &mut std::process::Command, port: u32) -> Option<i32> {
    let (mut masks, mut ports, mut behaviors, mut flavors) = ([0; MOST_PORTS], [0; MOST_PORTS], [0; MOST_PORTS], [0; MOST_PORTS]);
    let mut count = MOST_PORTS as u32;
    unsafe {
        command.pre_exec(|| {
            let traced = ptrace(TRACE_ME, 0, 0, 0) == 0 && ptrace(SIGNALS_ARE_EXCEPTIONS, 0, 0, 0) == 0;
            if traced { Ok(()) } else { Err(std::io::Error::last_os_error()) }
        });
        if task_swap_exception_ports(mach_task_self_, WATCHED, port, IDENTITY_AND_LONG_CODES, NO_STATE, masks.as_mut_ptr(), &mut count, ports.as_mut_ptr(), behaviors.as_mut_ptr(), flavors.as_mut_ptr()) != 0 {
            return None;
        }
        let child = crate::process::start(command);
        for i in 0..count as usize {
            task_set_exception_ports(mach_task_self_, masks[i], ports[i], behaviors[i], flavors[i]);
        }
        Some(child.ok()?.id() as i32)
    }
}

fn wait_for_the_end(program: i32, port: u32) {
    let mut status = 0;
    loop {
        let waited = unsafe { waitpid(program, &mut status, 0) };
        let interrupted = waited < 0 && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted;
        if !interrupted && (waited < 0 || status & 0xff != ONLY_STOPPED) {
            break;
        }
    }
    let mut m = [MAKE_SEND, 28, port, 0, 0, ENDED, status as u32];
    unsafe { mach_msg(m.as_mut_ptr(), SEND, 28, 0, 0, 0, 0) };
}

pub fn watch(program: &Path, args: &[OsString], watcher: &mut dyn Watcher) -> Option<End> {
    let start = symbols(program)?.into_iter().find(|s| s.0 == START)?.1;
    START_CODE.store(start, Relaxed);
    let port = listen()?;
    let (tell, told) = std::sync::mpsc::channel();
    dream_base::stack::start(std::thread::Builder::new(), move || told.recv().into_iter().for_each(|main| wait_for_the_end(main, port))).ok()?;
    for s in FORWARDED {
        set_handler(s, forward as *const () as usize, SA_SIGINFO);
    }
    let Some(main) = spawn(&mut crate::process::command(program, args), port) else {
        FORWARDED.iter().for_each(|s| set_handler(*s, 0, 0));
        return None;
    };
    PROGRAM.store(main, Relaxed);
    let _ = PATH.set(path_of(main));
    let _ = tell.send(main);
    let mut is_started = false;
    let mut leaving: HashMap<i32, (u64, [u8; BREAK.len()])> = HashMap::new();
    let mut threads: Vec<i32> = vec![];
    loop {
        let stop = match next() {
            Event::Stopped(stop) => stop,
            Event::Ended(status) => {
                PROGRAM.store(0, Relaxed);
                threads.into_iter().for_each(|id| watcher.leaving(id));
                return Some(match status & 0x7f {
                    0 => End::Exit(status >> 8 & 0xff),
                    signal => End::Signal(signal),
                });
            }
        };
        let id = stop.id;
        if let Some(signal) = stop.signal() {
            if is_started {
                stop.pass(signal);
                continue;
            }
            is_started = true;
            SLIDE.store(first_address(stop.task).wrapping_sub(IMAGE), Relaxed);
            watcher.started(id);
            stop.pass(0);
            continue;
        }
        if !runs_the_program(&stop) {
            stop.go_on(NOT_HANDLED);
            continue;
        }
        if !threads.contains(&id) {
            threads.push(id);
        }
        if greets(&stop) {
            watcher.started_again(id);
            let mut r = registers(id);
            r.set_pc(r.pc() + size_of_val(&GREETING) as u64);
            set_registers(id, &r);
            stop.go_on(HANDLED);
            continue;
        }
        let pc = registers(id).pc();
        if stop.exception == BREAKPOINT
            && let Some((at, _)) = leaving.get(&id)
            && *at == pc
        {
            let (at, old) = leaving.remove(&id).unwrap();
            if let Some(memory) = Memory::of(id) {
                memory.write(at, &old);
            }
            watcher.leaving(id);
            threads.retain(|t| *t != id);
            if let Some(stop) = stop_of(id) {
                stop.go_on(HANDLED);
            }
            continue;
        }
        let mut signal = TRAP_SIGNAL;
        if stop.exception == BREAKPOINT
            && let Some(stepped) = watcher.trapped(id)
        {
            match stepped {
                Stepped::Done(later) => {
                    if let Some(signal) = later {
                        kill(stop.pid, signal);
                    }
                    if let Some(stop) = stop_of(id) {
                        stop.go_on(HANDLED);
                    }
                    continue;
                }
                Stepped::Gone(_) => continue,
                Stepped::Crashed(s) => signal = s,
            }
        }
        watcher.crashed(id, signal);
        let Some(stop) = stop_of(id) else { continue };
        if stop.pid != main
            && let Some(memory) = Memory::of(id)
        {
            let at = start + slide() + LEAVE_ON_ARM;
            let mut old = [0; BREAK.len()];
            if dream_lower::Memory::read(&memory, at, &mut old) && old != BREAK && memory.write(at, BREAK) {
                leaving.insert(id, (at, old));
            }
        }
        stop.go_on(NOT_HANDLED);
    }
}

pub fn told_beside(_: &Path, _: &Registers, _: &Memory) -> Option<String> {
    None
}

pub fn handed_over(_: &str) -> Option<(Registers, Memory)> {
    None
}
