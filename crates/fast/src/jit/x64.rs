#[cfg_attr(target_os = "linux", path = "x64_linux.rs")]
#[cfg_attr(target_os = "freebsd", path = "x64_freebsd.rs")]
mod system;

use super::{Shape, Stop, Word};
pub use dream_x64::abi::Assigner;
use dream_x64::abi::{INT_ARGS, INT_RETS, Reg};
use std::arch::{asm, naked_asm};
use std::cell::Cell;
use std::sync::Once;
use std::time::Duration;
use system::*;

pub const PAGE: usize = 4096;
pub const MISSING: usize = 0;
pub const TRAP: u64 = SIGILL;
const SIGILL: u64 = 4;
const READ_WRITE: i64 = 3;
const READ_ONLY: i64 = 1;
const NO_ACCESS: i64 = 0;
const READ_EXECUTE: i64 = 5;
const SHARED: i64 = 0x01;
pub(super) const SIGALRM: i32 = 14;
const LEFT: u64 = u64::MAX;
const STACK_LEFT_UNDISTURBED: usize = 32 << 10;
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
            let file = memory_file(size);
            assert!(file >= 0, "cannot create memory for {size} bytes of code");
            let base = map(size, READ_WRITE, SHARED_LOW, file);
            let alias = map(size, READ_WRITE, SHARED, file);
            assert!(base > 0 && alias > 0, "cannot map {size} bytes of code");
            close(file);
            for (from, to, access) in [(0, shape.readonly, READ_EXECUTE), (shape.readonly, shape.data, READ_ONLY)] {
                if from != to {
                    let r = protect(base + from as i64, (to - from) as i64, access);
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
    unsafe { munmap(start as i64, size as i64) };
}
pub fn map_between_guards(room: usize) -> usize {
    let base = unsafe { map((room + 2 * PAGE) as i64, NO_ACCESS, PRIVATE_ANONYMOUS, -1) };
    assert!(base > 0, "cannot map {room} bytes between guard pages");
    let r = unsafe { protect(base + PAGE as i64, room as i64, READ_WRITE) };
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

#[repr(C, align(32))]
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
    finished: bool,
}

thread_local!(static ACTIVE: Cell<*mut Frame> = const { Cell::new(std::ptr::null_mut()) });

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
        "vmovups ymm0, [r14]", "vmovups ymm1, [r14 + 32]", "vmovups ymm2, [r14 + 64]", "vmovups ymm3, [r14 + 96]",
        "vmovups ymm4, [r14 + 128]", "vmovups ymm5, [r14 + 160]", "vmovups ymm6, [r14 + 192]", "vmovups ymm7, [r14 + 224]",
        "mov rdi, [r14 + 256]", "mov rsi, [r14 + 264]", "mov rdx, [r14 + 272]", "mov rcx, [r14 + 280]",
        "mov r8, [r14 + 288]", "mov r9, [r14 + 296]", "mov r10, [r14 + 304]", "mov r11, [r14 + 312]",
        "mov r15, [r14 + 320]",
        "mov ebx, 0x1111", "mov ebp, 0x2222", "mov r12d, 0x4444", "mov r13d, 0x8888",
        "call [r14 + 328]",
        "mov [r14 + 256], rax", "mov [r14 + 264], rdx", "mov [r14 + 272], rcx", "mov [r14 + 280], rsi",
        "mov [r14 + 288], rdi", "mov [r14 + 296], r8", "mov [r14 + 304], r9", "mov [r14 + 312], r10",
        "setc al", "movzx eax, al", "mov [r14 + 360], rax",
        "vmovups [r14], ymm0", "vmovups [r14 + 32], ymm1", "vmovups [r14 + 64], ymm2", "vmovups [r14 + 96], ymm3",
        "vmovups [r14 + 128], ymm4", "vmovups [r14 + 160], ymm5", "vmovups [r14 + 192], ymm6", "vmovups [r14 + 224], ymm7",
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

unsafe extern "C" fn on_signal(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let frame = ACTIVE.get();
        let by_timer = signal == SIGALRM && (*(info as *const i32).add(2)) == SENT_BY_TIMER;
        if by_timer && !time_is_over() {
            return;
        }
        if !frame.is_null() {
            let rip = context.add(CONTEXT_RIP) as *mut u64;
            (*frame).signal = signal as u64;
            (*frame).fault = *rip;
            *rip = leave as *const () as u64;
            *(context.add(CONTEXT_R14) as *mut u64) = frame as u64;
            return;
        }
        if by_timer {
            return;
        }
        pass_on(signal, info, context);
    }
}
pub fn prepare() {
    static DONE: Once = Once::new();
    DONE.call_once(|| {
        for s in SIGNALS {
            let r = unsafe { listen(s, on_signal) };
            assert_eq!(r, 0, "cannot install a signal handler");
        }
        let_missing_calls_answer();
    });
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
            finished: false,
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
    pub unsafe fn run(&mut self, stack: &[u8], limit: Option<Duration>) -> Stop {
        self.stack = stack.as_ptr();
        self.stack_bytes = stack.len() as u64;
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
        match signal {
            LEFT => Stop::Left(at as i64),
            0 if self.damage != 0 => Stop::Damaged,
            0 => Stop::Done { failed: self.failed != 0 },
            _ if signal == SIGALRM as u64 => Stop::TimedOut,
            number => Stop::Signal { number, at },
        }
    }
}
