use super::{FIRST_MISSING_CALL, NO_SUCH_CALL, SIGALRM, Shape, TRAP, hold_system_calls};
use dream_ir::{Conv, THREAD_BLOCK_WORDS};
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::Thread;
use std::time::Duration;

pub const PAGE: usize = 16384;
pub const SIGNALS: [i32; 6] = [4, TRAP as i32, 8, 10, 11, SIGALRM];
pub const SYSTEM_CALL: u32 = 0xd400_1001;
const GETPID: u64 = 20;
const CARRY: u64 = 1 << 29;
const SAVED_FLAGS: usize = 33;
const NO_ACCESS: i32 = 0;
const READ_WRITE: i32 = 3;
const READ_WRITE_EXECUTE: i32 = 7;
const PRIVATE_ANONYMOUS: i32 = 0x1002;
const FOR_CODE: i32 = 0x800;
const SA_ONSTACK: i32 = 1;
const SA_SIGINFO: i32 = 0x40;
const CONTEXT_MACHINE: usize = 48;
const MACHINE_X0: usize = 16;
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
    fn pthread_key_create(key: *mut usize, end: Option<extern "C" fn(*mut c_void)>) -> i32;
    fn pthread_getspecific(key: usize) -> *const c_void;
    fn pthread_setspecific(key: usize, value: *const c_void) -> i32;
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

static BLOCK_OF_A_STRANGER: [u64; THREAD_BLOCK_WORDS] = [0; THREAD_BLOCK_WORDS];

pub fn enter_as(block: *const u64) -> *const u64 {
    let key = thread_key();
    unsafe {
        let outer = pthread_getspecific(key);
        assert_eq!(pthread_setspecific(key, block.cast()), 0, "no memory for the block of a thread");
        outer.cast()
    }
}
pub fn thread_slot(_: Conv) -> u64 {
    let key = thread_key();
    if unsafe { pthread_getspecific(key) }.is_null() {
        enter_as((&raw const BLOCK_OF_A_STRANGER).cast());
    }
    key as u64 * 8
}
fn thread_key() -> usize {
    static KEY: OnceLock<usize> = OnceLock::new();
    *KEY.get_or_init(|| {
        let mut key = 0;
        assert_eq!(unsafe { pthread_key_create(&mut key, None) }, 0, "no key for the block of a thread");
        key
    })
}
pub unsafe fn registers(context: *mut u8) -> *mut u64 {
    unsafe { (*(context.add(CONTEXT_MACHINE) as *const *mut u8)).add(MACHINE_X0) as *mut u64 }
}
pub unsafe fn answer_call(x: *mut u64) -> bool {
    unsafe {
        let flags = x.add(SAVED_FLAGS);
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

#[repr(C)]
#[derive(Clone, Copy)]
struct Action {
    handler: usize,
    mask: u32,
    flags: i32,
}
static mut PREVIOUS: [Action; 32] = [Action { handler: 0, mask: 0, flags: 0 }; 32];

pub unsafe fn is_late(_: *mut u8, _: bool) -> bool {
    WATCH.with(|w| w.get().is_some_and(|w| w.fired.load(SeqCst) != w.running.load(SeqCst)))
}
pub unsafe fn pass_on(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => _ = sigaction(signal, &raw const PREVIOUS[signal as usize], std::ptr::null_mut()),
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<usize, unsafe extern "C" fn(i32, *mut u8, *mut u8)>(h)(signal, info, context),
            h => std::mem::transmute::<usize, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub fn install(signal: i32, handler: unsafe extern "C" fn(i32, *mut u8, *mut u8)) {
    let new = Action { handler: handler as *const () as usize, mask: 0, flags: SA_SIGINFO | SA_ONSTACK };
    let r = unsafe { sigaction(signal, &raw const new, &raw mut PREVIOUS[signal as usize]) };
    assert_eq!(r, 0, "cannot install a signal handler");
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
static WATCHER: OnceLock<Option<Thread>> = OnceLock::new();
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

pub struct Timer(Option<(&'static Watch, u64)>);
impl Timer {
    pub fn start(limit: Option<Duration>) -> Timer {
        let Some(limit) = limit else { return Timer(None) };
        let watch = WATCH.get().unwrap_or_else(|| {
            let watch = WATCHED.with(|w| unsafe { &*Arc::as_ptr(&w.0) });
            WATCH.set(Some(watch));
            watch
        });
        let watcher = WATCHER.get_or_init(|| dream_base::stack::start(std::thread::Builder::new().name("time limits".into()), keep_watch).map_err(|_| eprintln!("note: no thread could be started that watches the time, so tests have no time limit")).ok().map(|t| t.thread().clone()));
        let Some(watcher) = watcher else { return Timer(None) };
        watch.limit.store(limit.as_micros() as u64, SeqCst);
        let before = watch.running.load(SeqCst);
        watch.running.store((before + 1) | 1, SeqCst);
        if ASLEEP.swap(false, SeqCst) {
            watcher.unpark();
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
