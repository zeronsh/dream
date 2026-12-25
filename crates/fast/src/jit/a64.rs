use super::{Shape, Stop};
pub use dream_a64::abi::Assigner;
use dream_a64::abi::{CALLER_SAVED, CTX, Reg};
use dream_ir::Type;
use std::arch::{asm, naked_asm};
use std::cell::Cell;
use std::sync::Once;
use std::time::Duration;
#[cfg(target_os = "macos")]
use system::SYSTEM_CALL;
use system::{SIGNALS, Timer, enter_as};
pub use system::{Mapping, PAGE, map_between_guards, thread_slot, unmap};

#[cfg(target_os = "linux")]
#[path = "linux.rs"]
mod system;
#[cfg(target_os = "linux")]
mod machine {
    use std::arch::asm;

    pub const REGISTERS: usize = 184;
    pub const NUMBER: usize = 8;
    pub const RESULT: usize = 0;
    const SMALLEST_LINE: usize = 16;

    pub unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
        let r;
        unsafe {
            asm!("svc #0", in("x8") n, inlateout("x0") a[0] => r, in("x1") a[1], in("x2") a[2], in("x3") a[3], in("x4") a[4], in("x5") a[5], options(nostack));
        }
        r
    }
    pub fn thread_register() -> u64 {
        let r;
        unsafe { asm!("mrs {}, tpidr_el0", out(reg) r, options(nomem, nostack, preserves_flags)) };
        r
    }
    pub unsafe fn forget_old_code(start: usize, size: usize) {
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
}
#[cfg(target_os = "linux")]
const SYSTEM_CALL: u32 = 0xd400_0001;
#[cfg(target_os = "macos")]
#[path = "a64_macos.rs"]
mod system;

pub const MISSING: usize = 16;
pub const TRAP: u64 = 5;
const SIGALRM: i32 = 14;
const HELD_CALL: u32 = 0xd420_0000 | 0x5ca1 << 5;
const FORBIDDEN_CALL: u64 = 12;
const FIRST_MISSING_CALL: u64 = 1 << 20;
const NO_SUCH_CALL: u64 = 38;
const LEFT: u64 = u64::MAX;
const SAVED_PC: usize = 32;
const FEATURES_WORD: usize = 16;
const HAS_LSE: u64 = 1 << 8;

fn hold_system_calls(code: &mut [u8]) {
    let word = |w: &[u8]| u32::from_le_bytes(w.try_into().unwrap());
    let mut is_read = vec![false; code.len() / 4];
    for (i, w) in code.chunks_exact(4).map(word).enumerate() {
        if w & 0x3b00_0000 == 0x1800_0000 {
            let words: u32 = if w >> 26 & 1 == 1 { 1 << (w >> 30) } else { 1 + (w >> 30 & 1) };
            let first = i as i64 + i64::from((w << 8) as i32 >> 13);
            for k in first..first + i64::from(words) {
                if let Some(r) = usize::try_from(k).ok().and_then(|k| is_read.get_mut(k)) {
                    *r = true;
                }
            }
        }
    }
    for (w, _) in code.chunks_exact_mut(4).zip(is_read).filter(|(w, is_read)| !is_read && word(w) == SYSTEM_CALL) {
        w.copy_from_slice(&HELD_CALL.to_le_bytes());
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
    block: [u64; FEATURES_WORD + 1],
    others: [u64; 8],
    changed: u64,
}
const KEPT_HALVES: [u64; 8] = [0x2020, 0x2121, 0x2222, 0x2323, 0x2424, 0x2525, 0x2626, 0x2020];
const OTHERS: [u64; 8] = [0x808, 0x909, 0xa0a, 0xb0b, 0xc0c, 0xd0d, 0xe0e, 0xf0f];

fn mark(k: usize) -> u64 {
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1)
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
        "ldp q8, q9, [x19, #128]", "ldp q10, q11, [x19, #160]", "ldp q12, q13, [x19, #192]", "ldp q14, q15, [x19, #224]",
        "ldp q24, q25, [x19, #384]", "ldp q26, q27, [x19, #416]", "ldp q28, q29, [x19, #448]", "ldp q30, q31, [x19, #480]",
        "add x9, x19, #512",
        "ldp x0, x1, [x9]", "ldp x2, x3, [x9, #16]", "ldp x4, x5, [x9, #32]", "ldp x6, x7, [x9, #48]",
        "ldp x28, x27, [x9, #64]",
        "ldr x16, [x9, #80]",
        "add x29, sp, #8, lsl #12",
        "mov x8, #0x808", "mov x9, #0x909", "mov x10, #0xa0a", "mov x11, #0xb0b", "mov x12, #0xc0c", "mov x13, #0xd0d", "mov x14, #0xe0e", "mov x15, #0xf0f",
        "isb",
        "blr x16",
        "add x16, x19, #792",
        "stp x8, x9, [x16]", "stp x10, x11, [x16, #16]", "stp x12, x13, [x16, #32]", "stp x14, x15, [x16, #48]",
        "stp q8, q9, [x19, #128]", "stp q10, q11, [x19, #160]", "stp q12, q13, [x19, #192]", "stp q14, q15, [x19, #224]",
        "stp q24, q25, [x19, #384]", "stp q26, q27, [x19, #416]", "stp q28, q29, [x19, #448]", "stp q30, q31, [x19, #480]",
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

unsafe extern "C" fn on_signal(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let frame = ACTIVE.get();
        if signal == SIGALRM && system::is_late(info, frame.is_null()) {
            return;
        }
        if frame.is_null() {
            return system::pass_on(signal, info, context);
        }
        let x = system::registers(context);
        let pc = x.add(SAVED_PC);
        let held = signal as u64 == TRAP && *(*pc as *const u32) == HELD_CALL;
        if held && system::answer_call(x) {
            *pc += 4;
            return;
        }
        (*frame).signal = if held { FORBIDDEN_CALL } else { signal as u64 };
        (*frame).fault = *pc;
        *pc = leave as *const () as u64;
        *x.add(19) = frame as u64;
    }
}
pub fn canonical(_: Type, word: u64) -> u64 {
    word
}
pub fn prepare() {
    static DONE: Once = Once::new();
    DONE.call_once(|| SIGNALS.iter().for_each(|s| system::install(*s, on_signal)));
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
            block: [0; FEATURES_WORD + 1],
            others: [0; 8],
            changed: 0,
        }
    }
    pub fn word(&mut self, r: Reg, k: usize) -> &mut u64 {
        match r {
            CTX => &mut self.ctx,
            r if r.is_vec() => &mut self.vecs[r.enc() as usize][k],
            r => &mut self.ints[r.enc() as usize],
        }
    }
    fn changed_since(&self, (vectors, ints): ([[u64; 2]; 32], [u64; 8])) -> u64 {
        let ints = ints.iter().zip(&self.ints).chain(OTHERS.iter().zip(&self.others)).enumerate().map(|(k, (old, new))| (Reg(k as u8), old != new));
        let vectors = (0..32).map(|k| (Reg::v(k), self.vecs[k as usize] != vectors[k as usize]));
        ints.chain(vectors).filter(|c| c.1).fold(0, |all, (r, _)| all | 1 << r.0)
    }
    pub fn changed(&self) -> u64 {
        self.changed & CALLER_SAVED.0
    }
    pub unsafe fn run(&mut self, stack: &[u8], limit: Option<Duration>) -> Stop {
        self.stack = stack.as_ptr();
        self.thread = &raw const self.block as u64;
        self.block[0] = self.thread;
        self.block[FEATURES_WORD] = if std::arch::is_aarch64_feature_detected!("lse") { HAS_LSE } else { 0 };
        self.stack_bytes = stack.len() as u64;
        for k in 8..16 {
            self.vecs[k] = [KEPT_HALVES[k - 8], mark(k)];
            self.vecs[k + 16] = [mark(k + 16), mark(k + 32)];
        }
        let before = (self.vecs, self.ints);
        let timer = Timer::start(limit);
        let outer = ACTIVE.replace(self);
        let stranger = enter_as(self.block.as_ptr());
        unsafe { enter(self) };
        enter_as(stranger);
        ACTIVE.set(outer);
        drop(timer);
        let (signal, at) = unsafe { (std::ptr::read_volatile(&raw const self.signal), std::ptr::read_volatile(&raw const self.fault)) };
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
