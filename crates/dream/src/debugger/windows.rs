use super::machine::Registers;
use super::tracee::{End, Stepped, Watcher};
use std::collections::HashMap;
use std::ffi::{OsString, c_void};
use std::fs::File;
use std::io::Write as _;
use std::os::windows::io::FromRawHandle;
use std::os::windows::process::CommandExt;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

type Handle = *mut c_void;
type Bool = i32;

#[repr(C, align(16))]
struct Context([u64; 154]);
impl Context {
    const FLAGS: usize = 6;
    const PROCESSOR_FLAGS: usize = 8;
    const FIRST: usize = 15;
    const PC: usize = 31;
    const WHOLE_NUMBERS: u64 = 0x10_0003;
    const STEP: u64 = 0x100 << 32;

    fn of(thread: Handle) -> Context {
        let mut c = Context([0; 154]);
        c.0[Context::FLAGS] = Context::WHOLE_NUMBERS;
        unsafe { GetThreadContext(thread, &mut c) };
        c
    }
    fn put(&self, thread: Handle) {
        unsafe { SetThreadContext(thread, self) };
    }
}

#[repr(C)]
struct Event {
    kind: u32,
    process: u32,
    thread: u32,
    about: [u64; 20],
}
impl Event {
    fn code(&self) -> u32 {
        self.about[0] as u32
    }
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn DebugSetProcessKillOnExit(does: Bool) -> Bool;
    fn WaitForDebugEventEx(into: *mut Event, millis: u32) -> Bool;
    fn ContinueDebugEvent(process: u32, thread: u32, how: u32) -> Bool;
    fn GetThreadContext(thread: Handle, into: *mut Context) -> Bool;
    fn SetThreadContext(thread: Handle, from: *const Context) -> Bool;
    fn VirtualQueryEx(process: Handle, at: u64, into: *mut Pages, len: usize) -> usize;
    fn ReadProcessMemory(process: Handle, at: u64, into: *mut u8, len: usize, done: *mut usize) -> Bool;
    fn WriteProcessMemory(process: Handle, at: u64, from: *const u8, len: usize, done: *mut usize) -> Bool;
    fn FlushInstructionCache(process: Handle, at: u64, len: usize) -> Bool;
    fn CloseHandle(handle: Handle) -> Bool;
    fn DuplicateHandle(from: Handle, handle: Handle, to: Handle, into: *mut Handle, access: u32, inherits: Bool, options: u32) -> Bool;
    fn GetCurrentProcess() -> Handle;
}
#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtQueryInformationProcess(process: Handle, class: u32, into: *mut [u64; 6], len: u32, written: *mut u32) -> i32;
}

const EXCEPTION: u32 = 1;
const THREAD_BEGAN: u32 = 2;
const PROCESS_BEGAN: u32 = 3;
const THREAD_ENDED: u32 = 4;
const PROCESS_ENDED: u32 = 5;
const LIBRARY_LOADED: u32 = 6;
const HANDLED: u32 = 0x0001_0002;
const NOT_HANDLED: u32 = 0x8001_0001;
const LATER: u32 = 0x4001_0001;
const BREAKPOINT: u32 = 0x8000_0003;
const STEPPED: u32 = 0x8000_0004;
const BAD_ACCESS: u32 = 0xc000_0005;
const CRASHES: [u32; 6] = [BAD_ACCESS, 0xc000_0006, 0xc000_001d, 0xc000_0094, 0xc000_0095, 0xc000_00fd];
pub const TRAP: i32 = BREAKPOINT as i32;
const FOREVER: u32 = u32::MAX;
const WITH_ITS_CHILDREN: u32 = 1;

struct Thread {
    process: usize,
    thread: usize,
    number: u32,
    block: u64,
}

#[repr(C)]
#[derive(Default)]
struct Pages {
    at: u64,
    first: u64,
    allowed_first: u32,
    partition: u32,
    len: u64,
    state: u32,
    allowed: u32,
    kind: u32,
    rest: u32,
}
static THREADS: Mutex<Option<HashMap<i32, Thread>>> = Mutex::new(None);
static SLIDE: AtomicU64 = AtomicU64::new(0);

fn handles(id: i32) -> Option<(Handle, Handle, u32)> {
    let threads = THREADS.lock().unwrap();
    threads.as_ref()?.get(&id).map(|t| (t.process as Handle, t.thread as Handle, t.number))
}

pub struct Memory {
    process: Handle,
}
impl Memory {
    pub fn of(id: i32) -> Option<Memory> {
        handles(id).map(|h| Memory { process: h.0 })
    }
    pub fn write(&self, at: u64, bytes: &[u8]) -> bool {
        let mut done = 0;
        unsafe { WriteProcessMemory(self.process, at, bytes.as_ptr(), bytes.len(), &mut done) != 0 && FlushInstructionCache(self.process, at, bytes.len()) != 0 && done == bytes.len() }
    }
    pub fn word(&self, at: u64) -> Option<u64> {
        let mut b = [0; 8];
        dream_lower::Memory::read(self, at, &mut b).then(|| u64::from_le_bytes(b))
    }
}
impl dream_lower::Memory for Memory {
    fn read(&self, at: u64, into: &mut [u8]) -> bool {
        let mut done = 0;
        unsafe { ReadProcessMemory(self.process, at, into.as_mut_ptr(), into.len(), &mut done) != 0 && done == into.len() }
    }
}

pub fn registers(id: i32) -> Registers {
    let mut r = Registers::default();
    let Some((_, thread, _)) = handles(id) else { return r };
    let c = Context::of(thread);
    (0..16).for_each(|i| r.set(i, c.0[Context::FIRST + i as usize]));
    r.set_pc(c.0[Context::PC]);
    r
}
pub fn set_registers(id: i32, r: &Registers) {
    let Some((_, thread, _)) = handles(id) else { return };
    let mut c = Context::of(thread);
    (0..16).for_each(|i| c.0[Context::FIRST + i as usize] = r.get(i));
    c.0[Context::PC] = r.pc();
    c.put(thread);
}

pub fn slide() -> u64 {
    SLIDE.load(Ordering::Relaxed)
}

fn errors_of(process: Handle) -> Option<File> {
    const BASIC: u32 = 0;
    const PARAMETERS: u64 = 0x20;
    const ERRORS: u64 = 0x30;
    const SAME_ACCESS: u32 = 2;
    let mut basic = [0; 6];
    let memory = Memory { process };
    unsafe {
        if NtQueryInformationProcess(process, BASIC, &mut basic, size_of_val(&basic) as u32, std::ptr::null_mut()) < 0 {
            return None;
        }
        let theirs = memory.word(memory.word(basic[1] + PARAMETERS)? + ERRORS)?;
        let mut ours = std::ptr::null_mut();
        (DuplicateHandle(process, theirs as Handle, GetCurrentProcess(), &mut ours, 0, 0, SAME_ACCESS) != 0).then(|| File::from_raw_handle(ours))
    }
}

pub fn tell(id: i32, text: &str, itself: bool) {
    let own = handles(id).filter(|_| itself).and_then(|h| errors_of(h.0));
    if !own.is_some_and(|mut f| f.write_all(text.as_bytes()).is_ok()) {
        super::say(text);
    }
}

pub fn symbols(program: &Path) -> Option<Vec<(String, u64, u64)>> {
    dream_link::functions_of_windows_program(&std::fs::read(program).ok()?)
}

fn next() -> Option<Event> {
    let mut event = Event { kind: 0, process: 0, thread: 0, about: [0; 20] };
    (unsafe { WaitForDebugEventEx(&mut event, FOREVER) } != 0).then_some(event)
}
fn go_on(event: &Event, how: u32) {
    unsafe { ContinueDebugEvent(event.process, event.thread, how) };
}
fn note(event: &Event) {
    let mut threads = THREADS.lock().unwrap();
    let threads = threads.get_or_insert_default();
    match event.kind {
        PROCESS_BEGAN => {
            unsafe { CloseHandle(event.about[0] as Handle) };
            threads.insert(event.thread as i32, Thread { process: event.about[1] as usize, thread: event.about[2] as usize, number: event.process, block: event.about[5] });
        }
        THREAD_BEGAN => {
            let process = threads.values().find(|t| t.number == event.process).map_or(0, |t| t.process);
            threads.insert(event.thread as i32, Thread { process, thread: event.about[0] as usize, number: event.process, block: event.about[1] });
        }
        LIBRARY_LOADED => _ = unsafe { CloseHandle(event.about[0] as Handle) },
        _ => {}
    }
}

fn is_first_touch(event: &Event) -> bool {
    const HOW: usize = 4;
    const ADDRESS: usize = 5;
    const EXECUTED: u64 = 8;
    const STACK_OF_THREAD: u64 = 0x1478;
    const RESERVED: u32 = 0x2000;
    const COMMITTED: u32 = 0x1000;
    const READ_WRITE: u32 = 4;
    if event.code() != BAD_ACCESS || event.about[HOW] == EXECUTED {
        return false;
    }
    let threads = THREADS.lock().unwrap();
    let Some(t) = threads.as_ref().and_then(|t| t.get(&(event.thread as i32))) else { return false };
    let process = t.process as Handle;
    let mut pages = Pages::default();
    if unsafe { VirtualQueryEx(process, event.about[ADDRESS], &mut pages, size_of::<Pages>()) } == 0 {
        return false;
    }
    match pages.state {
        COMMITTED => pages.allowed == READ_WRITE,
        RESERVED => pages.allowed_first == READ_WRITE && Memory { process }.word(t.block + STACK_OF_THREAD).is_some_and(|own| own != pages.first),
        _ => false,
    }
}

pub fn step(id: i32) -> Stepped {
    let Some((_, thread, number)) = handles(id) else { return Stepped::Gone(0) };
    let mut c = Context::of(thread);
    c.0[Context::PROCESSOR_FLAGS] |= Context::STEP;
    c.put(thread);
    unsafe { ContinueDebugEvent(number, id as u32, HANDLED) };
    while let Some(event) = next() {
        match (event.kind, event.thread as i32 == id) {
            (EXCEPTION, true) if event.code() == STEPPED => return Stepped::Done(None),
            (EXCEPTION, true) => return Stepped::Crashed(event.code() as i32),
            (PROCESS_ENDED, _) if event.process == number => return Stepped::Gone(event.code() as i32),
            (EXCEPTION | PROCESS_BEGAN | THREAD_ENDED | PROCESS_ENDED, _) => go_on(&event, LATER),
            _ => {
                note(&event);
                go_on(&event, HANDLED);
            }
        }
    }
    Stepped::Gone(0)
}

fn leave(process: u32, watcher: &mut dyn Watcher) {
    let left: Vec<i32> = THREADS.lock().unwrap().iter().flatten().filter(|t| t.1.number == process).map(|t| *t.0).collect();
    left.iter().for_each(|t| watcher.leaving(*t));
    THREADS.lock().unwrap().iter_mut().for_each(|t| t.retain(|_, t| t.number != process));
}

pub fn watch(program: &Path, args: &[OsString], watcher: &mut dyn Watcher) -> Option<End> {
    crate::process::leave_interrupts_to_the_program();
    let mut child = crate::process::start(crate::process::command(program, args).creation_flags(WITH_ITS_CHILDREN)).ok()?;
    let main = child.id();
    let mut begun = vec![];
    while let Some(event) = next() {
        let id = event.thread as i32;
        note(&event);
        let mut how = HANDLED;
        let is_outlived = event.kind == EXCEPTION && watcher.takes_long();
        if is_outlived {
            unsafe { DebugSetProcessKillOnExit(0) };
        }
        match event.kind {
            PROCESS_BEGAN if event.process == main => {
                SLIDE.store(event.about[3].wrapping_sub(dream_link::BASE_OF_WINDOWS_PROGRAMS), Ordering::Relaxed);
                watcher.started(id);
            }
            PROCESS_BEGAN if event.about[3].wrapping_sub(dream_link::BASE_OF_WINDOWS_PROGRAMS) == slide() => watcher.started_again(id),
            PROCESS_ENDED => {
                leave(event.process, watcher);
                if event.process == main {
                    go_on(&event, HANDLED);
                    let _ = child.wait();
                    return Some(End::Exit(event.code() as i32));
                }
            }
            THREAD_ENDED => {
                watcher.leaving(id);
                THREADS.lock().unwrap().iter_mut().for_each(|t| _ = t.remove(&id));
            }
            EXCEPTION if event.code() == BREAKPOINT => match watcher.trapped(id) {
                Some(Stepped::Done(_)) => {}
                Some(Stepped::Crashed(signal)) => {
                    watcher.crashed(id, signal);
                    how = NOT_HANDLED;
                }
                Some(Stepped::Gone(status)) => {
                    leave(event.process, watcher);
                    return Some(End::Exit(status));
                }
                None if !begun.contains(&event.process) => begun.push(event.process),
                None => how = NOT_HANDLED,
            },
            EXCEPTION => {
                if CRASHES.contains(&event.code()) && !is_first_touch(&event) {
                    watcher.crashed(id, event.code() as i32);
                }
                how = NOT_HANDLED;
            }
            _ => {}
        }
        if is_outlived {
            unsafe { DebugSetProcessKillOnExit(1) };
        }
        go_on(&event, how);
    }
    None
}

pub fn told_beside(_: &Path, _: &Registers, _: &Memory) -> Option<String> {
    None
}

pub fn handed_over(_: &str) -> Option<(Registers, Memory)> {
    None
}
