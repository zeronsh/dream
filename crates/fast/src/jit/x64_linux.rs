use dream_ir::Type;
use super::{Shape, Stop, Word};
pub use dream_x64::abi::Assigner;
use dream_x64::abi::{CALLER_SAVED, INT_ARGS, INT_RETS, Reg};
use std::arch::{asm, naked_asm};
use std::cell::Cell;
use std::sync::Once;
use std::time::Duration;

const TIMER_SIGNAL: i32 = -2;
pub const PAGE: usize = 4096;
const MMAP: i64 = 9;
const MPROTECT: i64 = 10;
const MUNMAP: i64 = 11;
const SIGACTION: i64 = 13;
const READ_WRITE: i64 = 3;
const READ_ONLY: i64 = 1;
const NO_ACCESS: i64 = 0;
const READ_EXECUTE: i64 = 5;
const SHARED: i64 = 0x01;
const SHARED_LOW: i64 = 0x41;
const CLOSE: i64 = 3;
const FTRUNCATE: i64 = 77;
const MEMFD_CREATE: i64 = 319;
const PRIVATE_ANONYMOUS: i64 = 0x22;
const TIMER_CREATE: i64 = 222;
const TIMER_SETTIME: i64 = 223;
const TIMER_DELETE: i64 = 226;
const GETTID: i64 = 186;
const THREAD_USER_TIME_CLOCK: i64 = -3;
const NOTIFY_THREAD: u32 = 4;
pub const MISSING: usize = 0;
pub const TRAP: u64 = SIGILL;
const SIGILL: u64 = 4;
const SIGALRM: i32 = 14;
const LEFT: u64 = u64::MAX;
const STACK_LEFT_UNDISTURBED: usize = 32 << 10;
const SIGNALS: [i32; 5] = [SIGILL as i32, 7, 8, 11, SIGALRM];
const SA_SIGINFO: u64 = 4;
const SA_RESTORER: u64 = 0x0400_0000;
const SA_ONSTACK: u64 = 0x0800_0000;
const CONTEXT_R14: usize = 40 + 6 * 8;
const CONTEXT_RIP: usize = 40 + 16 * 8;

pub struct Mapping {
    base: usize,
    alias: usize,
    pub shape: Shape,
}

pub fn thread_slot() -> u64 {
    unreachable!("code of the compiler is no library")
}
impl Mapping {
    pub fn create(shape: Shape) -> Mapping {
        let size = shape.size as i64;
        unsafe {
            let file = system(MEMFD_CREATE, [c"dream-jit".as_ptr() as i64, 0, 0, 0, 0, 0]);
            assert!(file >= 0, "cannot create memory for code");
            assert_eq!(system(FTRUNCATE, [file, size, 0, 0, 0, 0]), 0, "cannot reserve {size} bytes of code");
            let base = system(MMAP, [0, size, READ_WRITE, SHARED_LOW, file, 0]);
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

#[unsafe(naked)]
unsafe extern "C" fn discard_prefetched_code() {
    naked_asm!(
        "mov rax, rsp", "mov ecx, ss", "push rcx", "push rax", "pushfq", "mov ecx, cs", "push rcx", "lea rcx, [rip + 2f]", "push rcx", "iretq",
        "2:", "ret",
    )
}

#[repr(C, align(64))]
pub struct Frame {
    vecs: [Word; 8],
    ints: [u64; 8],
    ctx: u64,
    target: u64,
    stack: *const u8,
    stack_bytes: u64,
    saved_rsp: u64,
    failed: u64,
    damage: u64,
    signal: u64,
    fault: u64,
    wide: u64,
    r11: u64,
    finished: bool,
    whole: Whole,
    masks: [u64; 8],
    changed: u64,
}
#[repr(align(64))]
struct Whole([[u64; 8]; 32]);

fn mark(k: usize) -> u64 {
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1)
}

thread_local!(static ACTIVE: Cell<*mut Frame> = const { Cell::new(std::ptr::null_mut()) });

unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
    let r;
    unsafe {
        asm!("syscall", inlateout("rax") n => r, in("rdi") a[0], in("rsi") a[1], in("rdx") a[2], in("r10") a[3], in("r8") a[4], in("r9") a[5],
            lateout("rcx") _, lateout("r11") _, options(nostack));
    }
    r
}

#[unsafe(naked)]
unsafe extern "C" fn enter(frame: *mut Frame) {
    naked_asm!(
        "push rbx", "push rbp", "push r12", "push r13", "push r14", "push r15", "sub rsp, 8",
        "mov r14, rdi",
        "mov [r14 + 352], rsp",
        "sub rsp, {undisturbed}",
        "mov rcx, [r14 + 344]",
        "mov rsi, [r14 + 336]",
        "sub rsp, rcx",
        "mov rdi, rsp",
        "rep movsb",
        "lea rax, [r14 + 448]",
        "cmp qword ptr [r14 + 392], 0", "jne 2f",
        "vmovups ymm0, [rax]", "vmovups ymm1, [rax + 64]", "vmovups ymm2, [rax + 128]", "vmovups ymm3, [rax + 192]",
        "vmovups ymm4, [rax + 256]", "vmovups ymm5, [rax + 320]", "vmovups ymm6, [rax + 384]", "vmovups ymm7, [rax + 448]",
        "vmovups ymm8, [rax + 512]", "vmovups ymm9, [rax + 576]", "vmovups ymm10, [rax + 640]", "vmovups ymm11, [rax + 704]",
        "vmovups ymm12, [rax + 768]", "vmovups ymm13, [rax + 832]", "vmovups ymm14, [rax + 896]", "vmovups ymm15, [rax + 960]",
        "jmp 3f",
        "2:",
        "vmovups zmm0, [rax]", "vmovups zmm1, [rax + 64]", "vmovups zmm2, [rax + 128]", "vmovups zmm3, [rax + 192]",
        "vmovups zmm4, [rax + 256]", "vmovups zmm5, [rax + 320]", "vmovups zmm6, [rax + 384]", "vmovups zmm7, [rax + 448]",
        "vmovups zmm8, [rax + 512]", "vmovups zmm9, [rax + 576]", "vmovups zmm10, [rax + 640]", "vmovups zmm11, [rax + 704]",
        "vmovups zmm12, [rax + 768]", "vmovups zmm13, [rax + 832]", "vmovups zmm14, [rax + 896]", "vmovups zmm15, [rax + 960]",
        "vmovups zmm16, [rax + 1024]", "vmovups zmm17, [rax + 1088]", "vmovups zmm18, [rax + 1152]", "vmovups zmm19, [rax + 1216]",
        "vmovups zmm20, [rax + 1280]", "vmovups zmm21, [rax + 1344]", "vmovups zmm22, [rax + 1408]", "vmovups zmm23, [rax + 1472]",
        "vmovups zmm24, [rax + 1536]", "vmovups zmm25, [rax + 1600]", "vmovups zmm26, [rax + 1664]", "vmovups zmm27, [rax + 1728]",
        "vmovups zmm28, [rax + 1792]", "vmovups zmm29, [rax + 1856]", "vmovups zmm30, [rax + 1920]", "vmovups zmm31, [rax + 1984]",
        "kmovq k0, [rax + 2048]", "kmovq k1, [rax + 2056]", "kmovq k2, [rax + 2064]", "kmovq k3, [rax + 2072]",
        "kmovq k4, [rax + 2080]", "kmovq k5, [rax + 2088]", "kmovq k6, [rax + 2096]", "kmovq k7, [rax + 2104]",
        "3:",
        "mov rdi, [r14 + 256]", "mov rsi, [r14 + 264]", "mov rdx, [r14 + 272]", "mov rcx, [r14 + 280]",
        "mov r8, [r14 + 288]", "mov r9, [r14 + 296]", "mov r10, [r14 + 304]", "mov r11, [r14 + 312]",
        "mov r15, [r14 + 320]",
        "mov eax, 0",
        "mov ebx, 0x1111", "mov ebp, 0x2222", "mov r12d, 0x4444", "mov r13d, 0x8888",
        "call [r14 + 328]",
        "mov [r14 + 256], rax", "mov [r14 + 264], rdi", "mov [r14 + 272], rsi", "mov [r14 + 280], rdx",
        "mov [r14 + 288], rcx", "mov [r14 + 296], r8", "mov [r14 + 304], r9", "mov [r14 + 312], r10",
        "setc al", "movzx eax, al", "mov [r14 + 360], rax",
        "vmovups [r14], ymm0", "vmovups [r14 + 32], ymm1", "vmovups [r14 + 64], ymm2", "vmovups [r14 + 96], ymm3",
        "vmovups [r14 + 128], ymm4", "vmovups [r14 + 160], ymm5", "vmovups [r14 + 192], ymm6", "vmovups [r14 + 224], ymm7",
        "mov [r14 + 400], r11",
        "lea rax, [r14 + 448]",
        "cmp qword ptr [r14 + 392], 0", "jne 2f",
        "vmovups [rax], ymm0", "vmovups [rax + 64], ymm1", "vmovups [rax + 128], ymm2", "vmovups [rax + 192], ymm3",
        "vmovups [rax + 256], ymm4", "vmovups [rax + 320], ymm5", "vmovups [rax + 384], ymm6", "vmovups [rax + 448], ymm7",
        "vmovups [rax + 512], ymm8", "vmovups [rax + 576], ymm9", "vmovups [rax + 640], ymm10", "vmovups [rax + 704], ymm11",
        "vmovups [rax + 768], ymm12", "vmovups [rax + 832], ymm13", "vmovups [rax + 896], ymm14", "vmovups [rax + 960], ymm15",
        "jmp 3f",
        "2:",
        "vmovups [rax], zmm0", "vmovups [rax + 64], zmm1", "vmovups [rax + 128], zmm2", "vmovups [rax + 192], zmm3",
        "vmovups [rax + 256], zmm4", "vmovups [rax + 320], zmm5", "vmovups [rax + 384], zmm6", "vmovups [rax + 448], zmm7",
        "vmovups [rax + 512], zmm8", "vmovups [rax + 576], zmm9", "vmovups [rax + 640], zmm10", "vmovups [rax + 704], zmm11",
        "vmovups [rax + 768], zmm12", "vmovups [rax + 832], zmm13", "vmovups [rax + 896], zmm14", "vmovups [rax + 960], zmm15",
        "vmovups [rax + 1024], zmm16", "vmovups [rax + 1088], zmm17", "vmovups [rax + 1152], zmm18", "vmovups [rax + 1216], zmm19",
        "vmovups [rax + 1280], zmm20", "vmovups [rax + 1344], zmm21", "vmovups [rax + 1408], zmm22", "vmovups [rax + 1472], zmm23",
        "vmovups [rax + 1536], zmm24", "vmovups [rax + 1600], zmm25", "vmovups [rax + 1664], zmm26", "vmovups [rax + 1728], zmm27",
        "vmovups [rax + 1792], zmm28", "vmovups [rax + 1856], zmm29", "vmovups [rax + 1920], zmm30", "vmovups [rax + 1984], zmm31",
        "kmovq [rax + 2048], k0", "kmovq [rax + 2056], k1", "kmovq [rax + 2064], k2", "kmovq [rax + 2072], k3",
        "kmovq [rax + 2080], k4", "kmovq [rax + 2088], k5", "kmovq [rax + 2096], k6", "kmovq [rax + 2104], k7",
        "3:",
        "xor rbx, 0x1111", "xor rbp, 0x2222", "xor r12, 0x4444", "xor r13, 0x8888",
        "xor r15, [r14 + 320]",
        "or rbx, rbp", "or rbx, r12", "or rbx, r13", "or rbx, r15",
        "mov rax, [r14 + 352]", "sub rax, [r14 + 344]", "sub rax, {undisturbed}", "sub rax, rsp", "or rbx, rax",
        "mov [r14 + 368], rbx",
        "jmp {leave}",
        leave = sym leave,
        undisturbed = const STACK_LEFT_UNDISTURBED,
    )
}

#[unsafe(naked)]
unsafe extern "C" fn leave() {
    naked_asm!(
        "vzeroupper",
        "mov rsp, [r14 + 352]",
        "add rsp, 8", "pop r15", "pop r14", "pop r13", "pop r12", "pop rbp", "pop rbx",
        "ret",
    )
}

pub unsafe fn leave_with(status: i64) -> ! {
    let frame = ACTIVE.get();
    assert!(!frame.is_null(), "no generated code is running");
    unsafe {
        (*frame).signal = LEFT;
        (*frame).fault = status as u64;
        asm!("mov r14, {frame}", "jmp {leave}", frame = in(reg) frame, leave = sym leave, options(noreturn))
    }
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

unsafe extern "C" fn on_signal(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let frame = ACTIVE.get();
        if !frame.is_null() {
            let rip = context.add(CONTEXT_RIP) as *mut u64;
            (*frame).signal = signal as u64;
            (*frame).fault = *rip;
            *rip = leave as *const () as u64;
            *(context.add(CONTEXT_R14) as *mut u64) = frame as u64;
            return;
        }
        if signal == SIGALRM && (*(info as *const i32).add(2)) == TIMER_SIGNAL {
            return;
        }
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => {
                system(SIGACTION, [signal as i64, &raw const PREVIOUS[signal as usize] as i64, 0, 8, 0, 0]);
            }
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<u64, unsafe extern "C" fn(i32, *mut u8, *mut u8)>(h)(signal, info, context),
            h => std::mem::transmute::<u64, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
pub fn canonical(_: Type, word: u64) -> u64 {
    word
}
pub fn prepare() {
    static DONE: Once = Once::new();
    DONE.call_once(|| {
        for s in SIGNALS {
            let new = Action { handler: on_signal as *const () as u64, flags: SA_SIGINFO | SA_RESTORER | SA_ONSTACK, restorer: restore as *const () as u64, mask: 0 };
            let r = unsafe { system(SIGACTION, [s as i64, &raw const new as i64, &raw mut PREVIOUS[s as usize] as i64, 8, 0, 0]) };
            assert_eq!(r, 0, "cannot install a signal handler");
        }
    });
}

struct Timer(Option<i32>);
impl Timer {
    fn start(limit: Option<Duration>) -> Timer {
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

impl Frame {
    pub fn new(target: u64) -> Frame {
        Frame {
            vecs: [[0; 4]; 8],
            ints: [0; 8],
            ctx: 0x5a5a_5a5a,
            target,
            stack: std::ptr::null(),
            stack_bytes: 0,
            saved_rsp: 0,
            failed: 0,
            damage: 0,
            signal: 0,
            fault: 0,
            wide: std::arch::is_x86_feature_detected!("avx512bw") as u64,
            r11: 0,
            finished: false,
            whole: Whole(std::array::from_fn(|r| std::array::from_fn(|k| mark(8 * r + k)))),
            masks: std::array::from_fn(|k| mark(1000 + k)),
            changed: 0,
        }
    }
    pub fn word(&mut self, r: Reg, k: usize) -> &mut u64 {
        let within = |set: &[Reg]| set.iter().position(|x| *x == r);
        match r {
            Reg::R15 => &mut self.ctx,
            r if r.is_vec() => &mut self.vecs[r.enc() as usize][k],
            _ => &mut self.ints[if self.finished { within(&INT_RETS) } else { within(&INT_ARGS) }.unwrap()],
        }
    }
    fn changed_since(&self, (vectors, masks, ints): ([[u64; 8]; 32], [u64; 8], [u64; 8])) -> u64 {
        let ints = INT_ARGS.iter().zip(ints).map(|(r, old)| (*r, INT_RETS.iter().position(|x| x == r).map_or(self.r11, |k| self.ints[k]) != old));
        let vectors = (0..32).map(|k| (Reg::v(k), self.whole.0[k as usize] != vectors[k as usize]));
        let masks = (0..8).map(|k| (Reg::k(k), self.masks[k as usize] != masks[k as usize]));
        ints.chain(vectors).chain(masks).filter(|c| c.1).fold(0, |all, (r, _)| all | 1 << r.0)
    }
    pub fn changed(&self) -> u64 {
        self.changed & CALLER_SAVED.bits()
    }
    pub unsafe fn run(&mut self, stack: &[u8], limit: Option<Duration>) -> Stop {
        self.stack = stack.as_ptr();
        self.stack_bytes = stack.len() as u64;
        for (all, given) in self.whole.0.iter_mut().zip(&self.vecs) {
            all[..4].copy_from_slice(given);
        }
        let before = (self.whole.0, self.masks, self.ints);
        let timer = Timer::start(limit);
        let outer = ACTIVE.replace(self);
        unsafe {
            discard_prefetched_code();
            enter(self);
        }
        ACTIVE.set(outer);
        drop(timer);
        let (signal, at) = unsafe { (std::ptr::read_volatile(&raw const self.signal), std::ptr::read_volatile(&raw const self.fault)) };
        self.finished = true;
        self.changed = self.changed_since(before);
        match signal {
            LEFT => Stop::Left(at as i64),
            0 if self.damage != 0 => Stop::Damaged,
            0 => Stop::Done { failed: self.failed != 0 },
            _ if signal == SIGALRM as u64 => Stop::TimedOut,
            number => Stop::Signal { number, at },
        }
    }
}
