use super::{FIRST_MISSING_CALL, NO_SUCH_CALL, SIGALRM, Shape, TRAP, hold_system_calls};
use std::arch::asm;
use std::time::Duration;

pub const PAGE: usize = 1 << 16;
pub const SIGNALS: [i32; 6] = [4, TRAP as i32, 7, 8, 11, SIGALRM];
pub const SYSTEM_CALL: u32 = 0xd400_0001;
const GETPID: u64 = 172;
const MMAP: i64 = 222;
const MPROTECT: i64 = 226;
const MUNMAP: i64 = 215;
const SIGACTION: i64 = 134;
const CLOSE: i64 = 57;
const FTRUNCATE: i64 = 46;
const MEMFD_CREATE: i64 = 279;
const TIMER_CREATE: i64 = 107;
const TIMER_SETTIME: i64 = 110;
const TIMER_DELETE: i64 = 111;
const GETTID: i64 = 178;
const READ_WRITE: i64 = 3;
const READ_ONLY: i64 = 1;
const NO_ACCESS: i64 = 0;
const READ_EXECUTE: i64 = 5;
const SHARED: i64 = 0x01;
const PRIVATE_ANONYMOUS: i64 = 0x22;
const THREAD_USER_TIME_CLOCK: i64 = -3;
const NOTIFY_THREAD: u32 = 4;
const TIMER_SIGNAL: i32 = -2;
const SA_SIGINFO: u64 = 4;
const SA_ONSTACK: u64 = 0x0800_0000;
const CONTEXT_X0: usize = 184;
const SMALLEST_LINE: usize = 16;

unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
    let r;
    unsafe {
        asm!("svc #0", in("x8") n, inlateout("x0") a[0] => r, in("x1") a[1], in("x2") a[2], in("x3") a[3], in("x4") a[4], in("x5") a[5], options(nostack));
    }
    r
}
unsafe fn forget_old_code(start: usize, size: usize) {
    unsafe {
        for at in (start..start + size).step_by(SMALLEST_LINE) {
            asm!("dc cvau, {}", in(reg) at);
        }
        asm!("dsb ish");
        for at in (start..start + size).step_by(SMALLEST_LINE) {
            asm!("ic ivau, {}", in(reg) at);
        }
        asm!("dsb ish", "isb");
    }
}
pub fn thread_slot() -> u64 {
    unreachable!("code of the compiler is no library")
}
pub unsafe fn registers(context: *mut u8) -> *mut u64 {
    unsafe { context.add(CONTEXT_X0) as *mut u64 }
}
pub unsafe fn answer_call(x: *mut u64) -> bool {
    unsafe {
        *x = match *x.add(8) {
            GETPID => std::process::id() as u64,
            FIRST_MISSING_CALL.. => NO_SUCH_CALL.wrapping_neg(),
            _ => return false,
        };
        true
    }
}

pub struct Mapping {
    base: usize,
    alias: usize,
    pub shape: Shape,
}

impl Mapping {
    pub fn create(shape: Shape) -> Mapping {
        let size = shape.size as i64;
        unsafe {
            let file = system(MEMFD_CREATE, [c"dream-jit".as_ptr() as i64, 0, 0, 0, 0, 0]);
            assert!(file >= 0, "cannot create memory for code");
            assert_eq!(system(FTRUNCATE, [file, size, 0, 0, 0, 0]), 0, "cannot reserve {size} bytes of code");
            let base = system(MMAP, [0, size, READ_WRITE, SHARED, file, 0]);
            let alias = system(MMAP, [0, size, READ_WRITE, SHARED, file, 0]);
            assert!(base > 0 && alias > 0, "cannot map {size} bytes of code");
            system(CLOSE, [file, 0, 0, 0, 0, 0]);
            for (from, to, access) in [(0, shape.readonly, READ_EXECUTE), (shape.readonly, shape.data, READ_ONLY)] {
                if from != to {
                    let r = system(MPROTECT, [base + from as i64, (to - from) as i64, access, 0, 0, 0]);
                    assert_eq!(r, 0, "cannot protect code");
                }
            }
            Mapping { base: base as usize, alias: alias as usize, shape }
        }
    }
    pub fn address(&self, at: usize) -> u64 {
        (self.base + at) as u64
    }
    pub fn fill(&self, write: impl FnOnce(&mut [u8])) {
        let image = unsafe { std::slice::from_raw_parts_mut(self.alias as *mut u8, self.shape.size) };
        image.fill(0);
        write(image);
        hold_system_calls(&mut image[..self.shape.readonly]);
        unsafe { forget_old_code(self.base, self.shape.readonly) };
    }
    pub fn unmap(self) {
        unmap(self.base, self.shape.size);
        unmap(self.alias, self.shape.size);
    }
}

pub fn unmap(start: usize, size: usize) {
    unsafe { system(MUNMAP, [start as i64, size as i64, 0, 0, 0, 0]) };
}
pub fn map_between_guards(room: usize) -> usize {
    let base = unsafe { system(MMAP, [0, (room + 2 * PAGE) as i64, NO_ACCESS, PRIVATE_ANONYMOUS, -1, 0]) };
    assert!(base > 0, "cannot map {room} bytes between guard pages");
    let r = unsafe { system(MPROTECT, [base + PAGE as i64, room as i64, READ_WRITE, 0, 0, 0]) };
    assert_eq!(r, 0, "cannot open the memory between guard pages");
    base as usize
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

pub unsafe fn is_late(info: *mut u8, idle: bool) -> bool {
    idle && unsafe { *(info as *const i32).add(2) } == TIMER_SIGNAL
}
pub unsafe fn pass_on(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => _ = system(SIGACTION, [signal as i64, &raw const PREVIOUS[signal as usize] as i64, 0, 8, 0, 0]),
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<u64, unsafe extern "C" fn(i32, *mut u8, *mut u8)>(h)(signal, info, context),
            h => std::mem::transmute::<u64, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub fn install(signal: i32, handler: unsafe extern "C" fn(i32, *mut u8, *mut u8)) {
    let new = Action { handler: handler as *const () as u64, flags: SA_SIGINFO | SA_ONSTACK, restorer: 0, mask: 0 };
    let r = unsafe { system(SIGACTION, [signal as i64, &raw const new as i64, &raw mut PREVIOUS[signal as usize] as i64, 8, 0, 0]) };
    assert_eq!(r, 0, "cannot install a signal handler");
}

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
