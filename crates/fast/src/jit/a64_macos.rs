use super::{Shape, Stop};
pub use dream_a64::abi::Assigner;
use dream_a64::abi::{CTX, Reg};
use std::arch::{asm, naked_asm};
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex, Once, OnceLock};
use std::thread::Thread;
use std::time::Duration;

pub const PAGE: usize = 16384;
pub const MISSING: usize = 16;
pub const TRAP: u64 = 5;
const SIGALRM: i32 = 14;
const SIGNALS: [i32; 6] = [4, TRAP as i32, 8, 10, 11, SIGALRM];
const SYSTEM_CALL: u32 = 0xd400_1001;
const HELD_CALL: u32 = 0xd420_0000 | 0x5ca1 << 5;
const FORBIDDEN_CALL: u64 = 12;
const FIRST_MISSING_CALL: u64 = 1 << 20;
const GETPID: u64 = 20;
const NO_SUCH_CALL: u64 = 38;
const CARRY: u32 = 1 << 29;
const LEFT: u64 = u64::MAX;
const NO_ACCESS: i32 = 0;
const READ_WRITE: i32 = 3;
const READ_WRITE_EXECUTE: i32 = 7;
const PRIVATE_ANONYMOUS: i32 = 0x1002;
const FOR_CODE: i32 = 0x800;
const SA_ONSTACK: i32 = 1;
const SA_SIGINFO: i32 = 0x40;
const CONTEXT_MACHINE: usize = 48;
const MACHINE_X0: usize = 16;
const MACHINE_PC: usize = MACHINE_X0 + 32 * 8;
const MACHINE_FLAGS: usize = MACHINE_PC + 8;
const THREAD_BASIC_INFO: u32 = 3;
const THREAD_BASIC_INFO_WORDS: usize = 10;
const WATCH_EVERY: Duration = Duration::from_millis(4);
const IDLE_ROUNDS: u32 = 250;

unsafe extern "C" {
    fn mmap(at: *mut c_void, size: usize, access: i32, flags: i32, file: i32, offset: i64) -> *mut c_void;
    fn munmap(at: *mut c_void, size: usize) -> i32;
    fn mprotect(at: *mut c_void, size: usize, access: i32) -> i32;
    fn pthread_jit_write_protect_np(on: i32);
    fn sys_icache_invalidate(at: *mut c_void, size: usize);
    fn sigaction(signal: i32, new: *const Action, old: *mut Action) -> i32;
    fn pthread_self() -> usize;
    fn pthread_kill(thread: usize, signal: i32) -> i32;
    fn pthread_mach_thread_np(thread: usize) -> u32;
    fn thread_info(port: u32, flavor: u32, out: *mut i32, words: *mut u32) -> i32;
}

fn map(size: usize, near: usize, access: i32, flags: i32) -> usize {
    let at = unsafe { mmap(near as *mut c_void, size, access, PRIVATE_ANONYMOUS | flags, -1, 0) };
    assert!(at as isize > 0, "cannot map {size} bytes");
    at as usize
}
pub fn unmap(start: usize, size: usize) {
    unsafe { munmap(start as *mut c_void, size) };
}
pub fn map_between_guards(room: usize) -> usize {
    let base = map(room + 2 * PAGE, 0, NO_ACCESS, 0);
    let r = unsafe { mprotect((base + PAGE) as *mut c_void, room, READ_WRITE) };
    assert_eq!(r, 0, "cannot open the memory between guard pages");
    base
}

fn hold_system_calls(code: &mut [u8]) {
    for w in code.chunks_exact_mut(4) {
        if *w == SYSTEM_CALL.to_le_bytes() {
            w.copy_from_slice(&HELD_CALL.to_le_bytes());
        }
    }
}
unsafe fn answer_system_call(machine: *mut u8) -> bool {
    unsafe {
        let x = machine.add(MACHINE_X0) as *mut u64;
        let flags = machine.add(MACHINE_FLAGS) as *mut u32;
        match *x.add(16) {
            GETPID => {
                *x = std::process::id() as u64;
                *flags &= !CARRY;
            }
            FIRST_MISSING_CALL.. => {
                *x = NO_SUCH_CALL;
                *flags |= CARRY;
            }
            _ => return false,
        }
        *(machine.add(MACHINE_PC) as *mut u64) += 4;
        true
    }
}

pub struct Mapping {
    code: usize,
    data: usize,
    pub shape: Shape,
}
impl Mapping {
    pub fn create(shape: Shape) -> Mapping {
        let code = map(shape.data.max(PAGE), 0, READ_WRITE_EXECUTE, FOR_CODE);
        let room = shape.size - shape.data;
        let data = if room == 0 { 0 } else { map(room, code + shape.data, READ_WRITE, 0) };
        Mapping { code, data, shape }
    }
    pub fn address(&self, at: usize) -> u64 {
        (if at < self.shape.data { self.code + at } else { self.data + at - self.shape.data }) as u64
    }
    pub fn fill(&self, write: impl FnOnce(&mut [u8])) {
        thread_local!(static IMAGE: RefCell<Vec<u8>> = const { RefCell::new(vec![]) });
        IMAGE.with_borrow_mut(|image| {
            image.clear();
            image.resize(self.shape.size, 0);
            write(image);
            hold_system_calls(&mut image[..self.shape.readonly]);
            let (code, data) = image.split_at(self.shape.data);
            unsafe {
                pthread_jit_write_protect_np(0);
                std::ptr::copy_nonoverlapping(code.as_ptr(), self.code as *mut u8, code.len());
                pthread_jit_write_protect_np(1);
                sys_icache_invalidate(self.code as *mut c_void, self.shape.readonly);
                std::ptr::copy_nonoverlapping(data.as_ptr(), self.data as *mut u8, data.len());
            }
        });
    }
    pub fn unmap(self) {
        unmap(self.code, self.shape.data.max(PAGE));
        if self.data != 0 {
            unmap(self.data, self.shape.size - self.shape.data);
        }
    }
}

#[repr(C, align(16))]
pub struct Frame {
    vecs: [[u64; 2]; 32],
    ints: [u64; 8],
    ctx: u64,
    thread: u64,
    target: u64,
    stack: *const u8,
    stack_bytes: u64,
    saved_sp: u64,
    failed: u64,
    damage: u64,
    signal: u64,
    fault: u64,
}

thread_local!(static ACTIVE: Cell<*mut Frame> = const { Cell::new(std::ptr::null_mut()) });

#[unsafe(naked)]
unsafe extern "C" fn enter(frame: *mut Frame) {
    naked_asm!(
        "stp x29, x30, [sp, #-160]!",
        "stp x19, x20, [sp, #16]", "stp x21, x22, [sp, #32]", "stp x23, x24, [sp, #48]", "stp x25, x26, [sp, #64]", "stp x27, x28, [sp, #80]",
        "stp d8, d9, [sp, #96]", "stp d10, d11, [sp, #112]", "stp d12, d13, [sp, #128]", "stp d14, d15, [sp, #144]",
        "mov x19, x0",
        "mov x9, sp",
        "str x9, [x19, #616]",
        "sub sp, sp, #8, lsl #12",
        "ldr x10, [x19, #600]", "ldr x11, [x19, #608]",
        "sub sp, sp, x11",
        "mov x12, sp",
        "2:", "cbz x11, 3f",
        "ldp x13, x14, [x10], #16", "stp x13, x14, [x12], #16", "sub x11, x11, #16", "b 2b",
        "3:",
        "ldp q0, q1, [x19]", "ldp q2, q3, [x19, #32]", "ldp q4, q5, [x19, #64]", "ldp q6, q7, [x19, #96]",
        "ldp q16, q17, [x19, #256]", "ldp q18, q19, [x19, #288]", "ldp q20, q21, [x19, #320]", "ldp q22, q23, [x19, #352]",
        "mov x20, #0x2020", "mov x21, #0x2121", "mov x22, #0x2222", "mov x23, #0x2323", "mov x24, #0x2424", "mov x25, #0x2525", "mov x26, #0x2626",
        "fmov d8, x20", "fmov d9, x21", "fmov d10, x22", "fmov d11, x23", "fmov d12, x24", "fmov d13, x25", "fmov d14, x26", "fmov d15, x20",
        "add x9, x19, #512",
        "ldp x0, x1, [x9]", "ldp x2, x3, [x9, #16]", "ldp x4, x5, [x9, #32]", "ldp x6, x7, [x9, #48]",
        "ldp x28, x27, [x9, #64]",
        "ldr x16, [x9, #80]",
        "add x29, sp, #8, lsl #12",
        "mov x8, #0x808", "mov x10, #0xa0a", "mov x11, #0xb0b", "mov x12, #0xc0c", "mov x13, #0xd0d", "mov x14, #0xe0e", "mov x15, #0xf0f",
        "isb",
        "blr x16",
        "add x9, x19, #512",
        "stp x0, x1, [x9]", "stp x2, x3, [x9, #16]", "stp x4, x5, [x9, #32]", "stp x6, x7, [x9, #48]",
        "cset x10, hs", "str x10, [x19, #624]",
        "stp q0, q1, [x19]", "stp q2, q3, [x19, #32]", "stp q4, q5, [x19, #64]", "stp q6, q7, [x19, #96]",
        "stp q16, q17, [x19, #256]", "stp q18, q19, [x19, #288]", "stp q20, q21, [x19, #320]", "stp q22, q23, [x19, #352]",
        "add x10, sp, #8, lsl #12", "eor x10, x10, x29",
        "mov x11, #0x2020", "eor x12, x11, x20", "orr x10, x10, x12", "fmov x13, d8", "eor x12, x11, x13", "orr x10, x10, x12", "fmov x13, d15", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2121", "eor x12, x11, x21", "orr x10, x10, x12", "fmov x13, d9", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2222", "eor x12, x11, x22", "orr x10, x10, x12", "fmov x13, d10", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2323", "eor x12, x11, x23", "orr x10, x10, x12", "fmov x13, d11", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2424", "eor x12, x11, x24", "orr x10, x10, x12", "fmov x13, d12", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2525", "eor x12, x11, x25", "orr x10, x10, x12", "fmov x13, d13", "eor x12, x11, x13", "orr x10, x10, x12",
        "mov x11, #0x2626", "eor x12, x11, x26", "orr x10, x10, x12", "fmov x13, d14", "eor x12, x11, x13", "orr x10, x10, x12",
        "ldp x11, x12, [x9, #64]", "eor x11, x11, x28", "eor x12, x12, x27", "orr x10, x10, x11", "orr x10, x10, x12",
        "ldp x11, x12, [x9, #96]", "sub x12, x12, x11", "sub x12, x12, #8, lsl #12", "mov x13, sp", "sub x12, x12, x13", "orr x10, x10, x12",
        "str x10, [x19, #632]",
        "b {leave}",
        leave = sym leave,
    )
}

#[unsafe(naked)]
unsafe extern "C" fn leave() {
    naked_asm!(
        "ldr x9, [x19, #616]",
        "mov sp, x9",
        "ldp d14, d15, [sp, #144]", "ldp d12, d13, [sp, #128]", "ldp d10, d11, [sp, #112]", "ldp d8, d9, [sp, #96]",
        "ldp x27, x28, [sp, #80]", "ldp x25, x26, [sp, #64]", "ldp x23, x24, [sp, #48]", "ldp x21, x22, [sp, #32]", "ldp x19, x20, [sp, #16]",
        "ldp x29, x30, [sp], #160",
        "ret",
    )
}

pub unsafe fn leave_with(status: i64) -> ! {
    let frame = ACTIVE.get();
    assert!(!frame.is_null(), "no generated code is running");
    unsafe {
        (*frame).signal = LEFT;
        (*frame).fault = status as u64;
        asm!("mov x19, {frame}", "b {leave}", frame = in(reg) frame, leave = sym leave, options(noreturn))
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Action {
    handler: usize,
    mask: u32,
    flags: i32,
}
static mut PREVIOUS: [Action; 32] = [Action { handler: 0, mask: 0, flags: 0 }; 32];

unsafe extern "C" fn on_signal(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let frame = ACTIVE.get();
        if signal == SIGALRM && WATCH.with(|w| w.get().is_some_and(|w| w.fired.load(SeqCst) != w.running.load(SeqCst))) {
            return;
        }
        if !frame.is_null() {
            let machine = *(context.add(CONTEXT_MACHINE) as *const *mut u8);
            let pc = machine.add(MACHINE_PC) as *mut u64;
            let held = signal as u64 == TRAP && *(*pc as *const u32) == HELD_CALL;
            if held && answer_system_call(machine) {
                return;
            }
            (*frame).signal = if held { FORBIDDEN_CALL } else { signal as u64 };
            (*frame).fault = *pc;
            *pc = leave as *const () as u64;
            *(machine.add(MACHINE_X0 + 19 * 8) as *mut u64) = frame as u64;
            return;
        }
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => _ = sigaction(signal, &raw const PREVIOUS[signal as usize], std::ptr::null_mut()),
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<usize, unsafe extern "C" fn(i32, *mut u8, *mut u8)>(h)(signal, info, context),
            h => std::mem::transmute::<usize, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub fn prepare() {
    static DONE: Once = Once::new();
    DONE.call_once(|| {
        for s in SIGNALS {
            let new = Action { handler: on_signal as *const () as usize, mask: 0, flags: SA_SIGINFO | SA_ONSTACK };
            let r = unsafe { sigaction(s, &raw const new, &raw mut PREVIOUS[s as usize]) };
            assert_eq!(r, 0, "cannot install a signal handler");
        }
    });
}

struct Watch {
    thread: usize,
    running: AtomicU64,
    fired: AtomicU64,
    limit: AtomicU64,
}
struct Watched(Arc<Watch>);
impl Watched {
    fn new() -> Watched {
        let watch = Watch { thread: unsafe { pthread_self() }, running: AtomicU64::new(0), fired: AtomicU64::new(1), limit: AtomicU64::new(0) };
        let watch = Arc::new(watch);
        WATCHES.lock().unwrap().push(watch.clone());
        Watched(watch)
    }
}
impl Drop for Watched {
    fn drop(&mut self) {
        WATCHES.lock().unwrap().retain(|w| !Arc::ptr_eq(w, &self.0));
    }
}
static WATCHES: Mutex<Vec<Arc<Watch>>> = Mutex::new(vec![]);
static ASLEEP: AtomicBool = AtomicBool::new(false);
static WATCHER: OnceLock<Thread> = OnceLock::new();
thread_local!(static WATCHED: Watched = Watched::new());
thread_local!(static WATCH: Cell<Option<&'static Watch>> = const { Cell::new(None) });

fn is_running(round: u64) -> bool {
    round & 1 != 0
}
fn processor_time(thread: usize) -> u64 {
    let mut info = [0i32; THREAD_BASIC_INFO_WORDS];
    let mut words = THREAD_BASIC_INFO_WORDS as u32;
    unsafe { thread_info(pthread_mach_thread_np(thread), THREAD_BASIC_INFO, info.as_mut_ptr(), &raw mut words) };
    info[0] as u64 * 1_000_000 + info[1] as u64
}
fn keep_watch() {
    let mut seen: Vec<(usize, u64, u64)> = vec![];
    let mut idle = 0;
    loop {
        std::thread::sleep(WATCH_EVERY);
        let watches = WATCHES.lock().unwrap();
        seen.retain(|s| watches.iter().any(|w| w.thread == s.0 && w.running.load(SeqCst) == s.1));
        let mut any = false;
        for w in watches.iter() {
            let round = w.running.load(SeqCst);
            if !is_running(round) {
                continue;
            }
            any = true;
            let now = processor_time(w.thread);
            match seen.iter().find(|s| s.0 == w.thread) {
                None => seen.push((w.thread, round, now)),
                Some(s) if now - s.2 >= w.limit.load(SeqCst) => {
                    w.fired.store(round, SeqCst);
                    unsafe { pthread_kill(w.thread, SIGALRM) };
                }
                Some(_) => {}
            }
        }
        drop(watches);
        idle = if any { 0 } else { idle + 1 };
        if idle > IDLE_ROUNDS {
            ASLEEP.store(true, SeqCst);
            while ASLEEP.load(SeqCst) {
                std::thread::park();
            }
            idle = 0;
        }
    }
}

struct Timer(Option<(&'static Watch, u64)>);
impl Timer {
    fn start(limit: Option<Duration>) -> Timer {
        let Some(limit) = limit else { return Timer(None) };
        let watch = WATCH.get().unwrap_or_else(|| {
            let watch = WATCHED.with(|w| unsafe { &*Arc::as_ptr(&w.0) });
            WATCH.set(Some(watch));
            watch
        });
        WATCHER.get_or_init(|| std::thread::Builder::new().name("time limits".into()).spawn(keep_watch).expect("a thread that watches the time").thread().clone());
        watch.limit.store(limit.as_micros() as u64, SeqCst);
        let before = watch.running.load(SeqCst);
        watch.running.store((before + 1) | 1, SeqCst);
        if ASLEEP.swap(false, SeqCst) {
            WATCHER.get().unwrap().unpark();
        }
        Timer(Some((watch, before)))
    }
}
impl Drop for Timer {
    fn drop(&mut self) {
        if let Some((watch, before)) = self.0 {
            let next = watch.running.load(SeqCst) + 1;
            watch.running.store(if is_running(before) { next | 1 } else { (next + 1) & !1 }, SeqCst);
        }
    }
}

impl Frame {
    pub fn new(target: u64) -> Frame {
        Frame {
            vecs: [[0; 2]; 32],
            ints: [0; 8],
            ctx: 0x5a5a_5a5a,
            thread: 0,
            target,
            stack: std::ptr::null(),
            stack_bytes: 0,
            saved_sp: 0,
            failed: 0,
            damage: 0,
            signal: 0,
            fault: 0,
        }
    }
    pub fn word(&mut self, r: Reg, k: usize) -> &mut u64 {
        match r {
            CTX => &mut self.ctx,
            r if r.is_vec() => &mut self.vecs[r.enc() as usize][k],
            r => &mut self.ints[r.enc() as usize],
        }
    }
    pub unsafe fn run(&mut self, stack: &[u8], limit: Option<Duration>) -> Stop {
        self.stack = stack.as_ptr();
        self.thread = &raw const self.thread as u64;
        self.stack_bytes = stack.len() as u64;
        let timer = Timer::start(limit);
        let outer = ACTIVE.replace(self);
        unsafe { enter(self) };
        ACTIVE.set(outer);
        drop(timer);
        let (signal, at) = unsafe { (std::ptr::read_volatile(&raw const self.signal), std::ptr::read_volatile(&raw const self.fault)) };
        match signal {
            LEFT => Stop::Left(at as i64),
            0 if self.damage != 0 => Stop::Damaged,
            0 => Stop::Done { failed: self.failed != 0 },
            _ if signal == SIGALRM as u64 => Stop::TimedOut,
            number => Stop::Signal { number, at },
        }
    }
}
