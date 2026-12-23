use super::SIGALRM;
use std::cell::Cell;
use std::time::Duration;

unsafe extern "C" {
    fn mmap(at: usize, size: usize, access: i32, how: i32, file: i32, from: i64) -> i64;
    fn mprotect(at: i64, size: usize, access: i32) -> i32;
    #[link_name = "munmap"]
    fn give_back(at: i64, size: usize) -> i32;
    fn ftruncate(file: i32, size: i64) -> i32;
    #[link_name = "close"]
    fn close_file(file: i32) -> i32;
    fn shm_open(name: usize, how: i32, mode: u32) -> i32;
    fn sigaction(signal: i32, new: *const Action, old: *mut Action) -> i32;
    fn timer_create(clock: i32, event: *const u32, id: *mut usize) -> i32;
    fn timer_settime(id: usize, how: i32, when: *const [u64; 4], before: usize) -> i32;
    fn timer_delete(id: usize) -> i32;
    fn clock_gettime(clock: i32, into: *mut [u64; 2]) -> i32;
    fn pthread_getthreadid_np() -> i32;
}

pub const SENT_BY_TIMER: i32 = 0x10003;
pub const SHARED_LOW: i64 = 0x8_0001;
pub const PRIVATE_ANONYMOUS: i64 = 0x1002;
const NAMELESS: usize = 1;
const IGNORE: usize = 1;
const SIGSYS: i32 = 12;
const READ_AND_WRITE: i32 = 2;
const THREAD_TIME_CLOCK: i32 = 14;
const STEADY_CLOCK: i32 = 4;
const NOTIFY_THREAD: u32 = 4;
pub const SIGNALS: [i32; 5] = [4, 10, 8, 11, SIGALRM];
const SA_ONSTACK: i32 = 1;
const SA_SIGINFO: i32 = 0x40;
pub const CONTEXT_R14: usize = 16 + 14 * 8;
pub const CONTEXT_RIP: usize = 16 + 20 * 8;

pub unsafe fn memory_file(size: i64) -> i64 {
    let file = unsafe { shm_open(NAMELESS, READ_AND_WRITE, 0) };
    if file >= 0 && unsafe { ftruncate(file, size) } != 0 {
        return -1;
    }
    file as i64
}
pub unsafe fn close(file: i64) {
    unsafe { close_file(file as i32) };
}
pub unsafe fn map(size: i64, access: i64, how: i64, file: i64) -> i64 {
    unsafe { mmap(0, size as usize, access as i32, how as i32, file as i32, 0) }
}
pub unsafe fn protect(at: i64, size: i64, access: i64) -> i64 {
    unsafe { mprotect(at, size as usize, access as i32) as i64 }
}
pub unsafe fn munmap(at: i64, size: i64) {
    unsafe { give_back(at, size as usize) };
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Action {
    handler: usize,
    flags: i32,
    mask: [u32; 4],
}
static mut PREVIOUS: [Action; 32] = [Action { handler: 0, flags: 0, mask: [0; 4] }; 32];

pub type Handler = unsafe extern "C" fn(i32, *mut u8, *mut u8);

pub unsafe fn pass_on(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => {
                sigaction(signal, &raw const PREVIOUS[signal as usize], std::ptr::null_mut());
            }
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<usize, Handler>(h)(signal, info, context),
            h => std::mem::transmute::<usize, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub unsafe fn listen(signal: i32, handler: Handler) -> i64 {
    let new = Action { handler: handler as *const () as usize, flags: SA_SIGINFO | SA_ONSTACK, mask: [0; 4] };
    unsafe { sigaction(signal, &new, &raw mut PREVIOUS[signal as usize]) as i64 }
}

pub fn let_missing_calls_answer() {
    let ignored = Action { handler: IGNORE, flags: 0, mask: [0; 4] };
    unsafe { sigaction(SIGSYS, &ignored, std::ptr::null_mut()) };
}

#[derive(Clone, Copy)]
struct Limit {
    timer: usize,
    end: Duration,
}

thread_local!(static LIMIT: Cell<Option<Limit>> = const { Cell::new(None) });

fn time_of_thread() -> Duration {
    let mut now = [0; 2];
    unsafe { clock_gettime(THREAD_TIME_CLOCK, &mut now) };
    Duration::new(now[0], now[1] as u32)
}
fn fire_after(timer: usize, left: Duration) -> bool {
    let when = [0, 0, left.as_secs(), left.subsec_nanos().max(1) as u64];
    unsafe { timer_settime(timer, 0, &when, 0) == 0 }
}
pub fn time_is_over() -> bool {
    let Some(limit) = LIMIT.get() else { return true };
    let left = limit.end.saturating_sub(time_of_thread());
    left.is_zero() || !fire_after(limit.timer, left)
}

pub struct Timer {
    own: Option<usize>,
    outer: Option<Limit>,
}
impl Timer {
    pub fn start(limit: Option<Duration>) -> Timer {
        let outer = LIMIT.get();
        let Some(limit) = limit else { return Timer { own: None, outer } };
        let mut event = [0u32; 20];
        event[0] = NOTIFY_THREAD;
        event[1] = SIGALRM as u32;
        event[4] = unsafe { pthread_getthreadid_np() } as u32;
        let mut timer = 0;
        assert_eq!(unsafe { timer_create(STEADY_CLOCK, event.as_ptr(), &mut timer) }, 0, "cannot create a timer");
        LIMIT.set(Some(Limit { timer, end: time_of_thread() + limit }));
        assert!(fire_after(timer, limit), "cannot start a timer");
        Timer { own: Some(timer), outer }
    }
}
impl Drop for Timer {
    fn drop(&mut self) {
        if let Some(timer) = self.own {
            unsafe { timer_delete(timer) };
            LIMIT.set(self.outer);
        }
    }
}
