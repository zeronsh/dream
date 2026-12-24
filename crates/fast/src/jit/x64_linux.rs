use super::SIGALRM;
use std::arch::{asm, naked_asm};
use std::time::Duration;

pub const SENT_BY_TIMER: i32 = -2;
const MMAP: i64 = 9;
const MPROTECT: i64 = 10;
const MUNMAP: i64 = 11;
const SIGACTION: i64 = 13;
pub const SHARED_LOW: i64 = 0x41;
const CLOSE: i64 = 3;
const FTRUNCATE: i64 = 77;
const MEMFD_CREATE: i64 = 319;
pub const PRIVATE_ANONYMOUS: i64 = 0x22;
const TIMER_CREATE: i64 = 222;
const TIMER_SETTIME: i64 = 223;
const TIMER_DELETE: i64 = 226;
const GETTID: i64 = 186;
const THREAD_USER_TIME_CLOCK: i64 = -3;
const NOTIFY_THREAD: u32 = 4;
pub const SIGNALS: [i32; 5] = [4, 7, 8, 11, SIGALRM];
const SA_SIGINFO: u64 = 4;
const SA_RESTORER: u64 = 0x0400_0000;
const SA_ONSTACK: u64 = 0x0800_0000;
pub const CONTEXT_R14: usize = 40 + 6 * 8;
pub const CONTEXT_RIP: usize = 40 + 16 * 8;

unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
    let r;
    unsafe {
        asm!("syscall", inlateout("rax") n => r, in("rdi") a[0], in("rsi") a[1], in("rdx") a[2], in("r10") a[3], in("r8") a[4], in("r9") a[5],
            lateout("rcx") _, lateout("r11") _, options(nostack));
    }
    r
}

pub unsafe fn memory_file(size: i64) -> i64 {
    let file = unsafe { system(MEMFD_CREATE, [c"dream-jit".as_ptr() as i64, 0, 0, 0, 0, 0]) };
    if file >= 0 && unsafe { system(FTRUNCATE, [file, size, 0, 0, 0, 0]) } != 0 {
        return -1;
    }
    file
}
pub unsafe fn close(file: i64) {
    unsafe { system(CLOSE, [file, 0, 0, 0, 0, 0]) };
}
pub unsafe fn map(size: i64, access: i64, how: i64, file: i64) -> i64 {
    unsafe { system(MMAP, [0, size, access, how, file, 0]) }
}
pub unsafe fn protect(at: i64, size: i64, access: i64) -> i64 {
    unsafe { system(MPROTECT, [at, size, access, 0, 0, 0]) }
}
pub unsafe fn munmap(at: i64, size: i64) {
    unsafe { system(MUNMAP, [at, size, 0, 0, 0, 0]) };
}

#[unsafe(naked)]
unsafe extern "C" fn restore() {
    naked_asm!("mov eax, 15", "syscall")
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Action {
    handler: u64,
    flags: u64,
    restorer: u64,
    mask: u64,
}
static mut PREVIOUS: [Action; 32] = [Action { handler: 0, flags: 0, restorer: 0, mask: 0 }; 32];

pub type Handler = unsafe extern "C" fn(i32, *mut u8, *mut u8);

pub unsafe fn pass_on(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => {
                system(SIGACTION, [signal as i64, &raw const PREVIOUS[signal as usize] as i64, 0, 8, 0, 0]);
            }
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<u64, Handler>(h)(signal, info, context),
            h => std::mem::transmute::<u64, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub unsafe fn listen(signal: i32, handler: Handler) -> i64 {
    let new = Action { handler: handler as *const () as u64, flags: SA_SIGINFO | SA_RESTORER | SA_ONSTACK, restorer: restore as *const () as u64, mask: 0 };
    unsafe { system(SIGACTION, [signal as i64, &raw const new as i64, &raw mut PREVIOUS[signal as usize] as i64, 8, 0, 0]) }
}

pub fn time_is_over() -> bool {
    true
}

pub fn let_missing_calls_answer() {}

pub struct Timer(Option<i32>);
impl Timer {
    pub fn start(limit: Option<Duration>) -> Timer {
        let Some(limit) = limit else { return Timer(None) };
        let mut event = [0u32; 16];
        event[2] = SIGALRM as u32;
        event[3] = NOTIFY_THREAD;
        event[4] = unsafe { system(GETTID, [0; 6]) } as u32;
        let mut id = 0i32;
        let when = [0, 0, limit.as_secs(), limit.subsec_nanos().max(1) as u64];
        unsafe {
            let r = system(TIMER_CREATE, [THREAD_USER_TIME_CLOCK, event.as_ptr() as i64, &raw mut id as i64, 0, 0, 0]);
            assert_eq!(r, 0, "cannot create a timer");
            let r = system(TIMER_SETTIME, [id as i64, 0, when.as_ptr() as i64, 0, 0, 0]);
            assert_eq!(r, 0, "cannot start a timer");
        }
        Timer(Some(id))
    }
}
impl Drop for Timer {
    fn drop(&mut self) {
        if let Some(id) = self.0 {
            unsafe { system(TIMER_DELETE, [id as i64, 0, 0, 0, 0, 0]) };
        }
    }
}
