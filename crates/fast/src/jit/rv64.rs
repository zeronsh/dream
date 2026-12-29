use super::{Shape, Stop};
use dream_ir::Type;
pub use dream_rv64::abi::Assigner;
use dream_rv64::abi::{CALLER_SAVED, CTX, FAILED, Reg, THREAD};
use std::arch::{asm, naked_asm};
use std::cell::Cell;
use std::sync::Once;
use std::time::Duration;
use system::{SIGNALS, Timer, enter_as};
pub use system::{Mapping, PAGE, map_between_guards, thread_slot, unmap};

#[path = "linux.rs"]
mod system;
mod machine {
    use std::arch::asm;

    pub const REGISTERS: usize = 176;
    pub const NUMBER: usize = 17;
    pub const RESULT: usize = 10;
    use super::system::{MPROTECT, READ_EXECUTE, READ_ONLY};
    const FLUSH_INSTRUCTIONS: i64 = 259;

    pub unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
        let r;
        unsafe {
            asm!("ecall", in("a7") n, inlateout("a0") a[0] => r, in("a1") a[1], in("a2") a[2], in("a3") a[3], in("a4") a[4], in("a5") a[5], options(nostack));
        }
        r
    }
    pub fn thread_register() -> u64 {
        let r;
        unsafe { asm!("mv {}, tp", out(reg) r, options(nomem, nostack, preserves_flags)) };
        r
    }
    pub unsafe fn forget_old_code(start: usize, size: usize) {
        unsafe {
            system(FLUSH_INSTRUCTIONS, [start as i64, (start + size) as i64, 0, 0, 0, 0]);
            for access in [READ_ONLY, READ_EXECUTE] {
                system(MPROTECT, [start as i64, size as i64, access, 0, 0, 0]);
            }
        }
    }
}

pub const MISSING: usize = 16;
pub const TRAP: u64 = 4;
const SIGTRAP: i32 = 5;
const SIGALRM: i32 = 14;
const SYSTEM_CALL: [u8; 4] = [0x73, 0, 0, 0];
const HELD_CALL: [u8; 4] = [0x73, 0, 0x10, 0];
const FORBIDDEN_CALL: u64 = 12;
const FIRST_MISSING_CALL: u64 = 1 << 20;
const NO_SUCH_CALL: u64 = 38;
const LEFT: u64 = u64::MAX;
const SAVED_PC: usize = 0;
const SAVED_S1: usize = 9;

fn hold_system_calls(code: &mut [u8]) {
    let mut at = 0;
    while at + 2 <= code.len() {
        let size = if code[at] & 3 == 3 { 4 } else { 2 };
        if size == 4 && code.get(at..at + 4) == Some(&SYSTEM_CALL) {
            code[at..at + 4].copy_from_slice(&HELD_CALL);
        }
        at += size;
    }
}
#[repr(C, align(16))]
pub struct Frame {
    floats: [u64; 32],
    ints: [u64; 32],
    target: u64,
    stack: *const u8,
    stack_bytes: u64,
    saved_sp: u64,
    damage: u64,
    signal: u64,
    fault: u64,
    block: [u64; 2],
    changed: u64,
}

thread_local!(static ACTIVE: Cell<*mut Frame> = const { Cell::new(std::ptr::null_mut()) });

#[unsafe(naked)]
unsafe extern "C" fn enter(frame: *mut Frame) {
    naked_asm!(
        ".option push", ".option arch, +d",
        "mv t0, sp",
        "addi sp, sp, -208",
        "andi sp, sp, -16",
        "sd t0, 200(sp)",
        "sd ra, 0(sp)", "sd s0, 8(sp)", "sd s1, 16(sp)", "sd s2, 24(sp)", "sd s3, 32(sp)", "sd s4, 40(sp)", "sd s5, 48(sp)", "sd s6, 56(sp)",
        "sd s7, 64(sp)", "sd s8, 72(sp)", "sd s9, 80(sp)", "sd s10, 88(sp)", "sd s11, 96(sp)",
        "fsd fs0, 104(sp)", "fsd fs1, 112(sp)", "fsd fs2, 120(sp)", "fsd fs3, 128(sp)", "fsd fs4, 136(sp)", "fsd fs5, 144(sp)",
        "fsd fs6, 152(sp)", "fsd fs7, 160(sp)", "fsd fs8, 168(sp)", "fsd fs9, 176(sp)", "fsd fs10, 184(sp)", "fsd fs11, 192(sp)",
        "mv s1, a0",
        "sd sp, 536(s1)",
        "li t0, 32768",
        "sub sp, sp, t0",
        "ld t1, 520(s1)", "ld t2, 528(s1)",
        "sub sp, sp, t2",
        "mv t3, sp",
        "2:", "beqz t2, 3f",
        "ld t4, 0(t1)", "sd t4, 0(t3)", "addi t1, t1, 8", "addi t3, t3, 8", "addi t2, t2, -8", "j 2b",
        "3:",
        "fld ft0, 0(s1)", "fld ft1, 8(s1)", "fld ft2, 16(s1)", "fld ft3, 24(s1)", "fld ft4, 32(s1)", "fld ft5, 40(s1)", "fld ft6, 48(s1)", "fld ft7, 56(s1)",
        "fld fa0, 80(s1)", "fld fa1, 88(s1)", "fld fa2, 96(s1)", "fld fa3, 104(s1)", "fld fa4, 112(s1)", "fld fa5, 120(s1)", "fld fa6, 128(s1)", "fld fa7, 136(s1)",
        "add s0, sp, t0",
        "li s2, 0x222", "li s3, 0x333", "li s4, 0x444", "li s5, 0x555", "li s6, 0x666", "li s7, 0x777", "li s8, 0x7ff", "li s9, 0x7ee",
        "fmv.d.x fs0, s2", "fmv.d.x fs1, s3", "fmv.d.x fs2, s4", "fmv.d.x fs3, s5", "fmv.d.x fs4, s6", "fmv.d.x fs5, s7",
        "fmv.d.x fs6, s8", "fmv.d.x fs7, s9", "fmv.d.x fs8, s2", "fmv.d.x fs9, s3", "fmv.d.x fs10, s4", "fmv.d.x fs11, s5",
        "ld a0, 336(s1)", "ld a1, 344(s1)", "ld a2, 352(s1)", "ld a3, 360(s1)", "ld a4, 368(s1)", "ld a5, 376(s1)", "ld a6, 384(s1)", "ld a7, 392(s1)",
        "ld s10, 464(s1)", "ld s11, 472(s1)",
        "ld t6, 512(s1)",
        "li t0, 0x7a5", "li t1, 0x7a6", "li t2, 0x7a7", "li t3, 0x7a8", "li t4, 0x7a9", "li t5, 0x7aa",
        "jalr t6",
        "sd a0, 336(s1)", "sd a1, 344(s1)", "sd a2, 352(s1)", "sd a3, 360(s1)", "sd a4, 368(s1)", "sd a5, 376(s1)", "sd a6, 384(s1)", "sd a7, 392(s1)",
        "sd t1, 304(s1)",
        "fsd ft0, 0(s1)", "fsd ft1, 8(s1)", "fsd ft2, 16(s1)", "fsd ft3, 24(s1)", "fsd ft4, 32(s1)", "fsd ft5, 40(s1)", "fsd ft6, 48(s1)", "fsd ft7, 56(s1)",
        "fsd fa0, 80(s1)", "fsd fa1, 88(s1)", "fsd fa2, 96(s1)", "fsd fa3, 104(s1)", "fsd fa4, 112(s1)", "fsd fa5, 120(s1)", "fsd fa6, 128(s1)", "fsd fa7, 136(s1)",
        "li t0, 32768", "add t1, sp, t0", "xor a0, t1, s0",
        "ld t2, 536(s1)", "ld t3, 528(s1)", "sub t2, t2, t3", "xor t2, t2, t1", "or a0, a0, t2",
        "xori t1, s2, 0x222", "or a0, a0, t1", "xori t1, s3, 0x333", "or a0, a0, t1", "xori t1, s4, 0x444", "or a0, a0, t1", "xori t1, s5, 0x555", "or a0, a0, t1",
        "xori t1, s6, 0x666", "or a0, a0, t1", "xori t1, s7, 0x777", "or a0, a0, t1", "xori t1, s8, 0x7ff", "or a0, a0, t1", "xori t1, s9, 0x7ee", "or a0, a0, t1",
        "fmv.x.d t0, fs0", "xori t1, t0, 0x222", "or a0, a0, t1", "fmv.x.d t0, fs1", "xori t1, t0, 0x333", "or a0, a0, t1",
        "fmv.x.d t0, fs2", "xori t1, t0, 0x444", "or a0, a0, t1", "fmv.x.d t0, fs3", "xori t1, t0, 0x555", "or a0, a0, t1",
        "fmv.x.d t0, fs4", "xori t1, t0, 0x666", "or a0, a0, t1", "fmv.x.d t0, fs5", "xori t1, t0, 0x777", "or a0, a0, t1",
        "fmv.x.d t0, fs6", "xori t1, t0, 0x7ff", "or a0, a0, t1", "fmv.x.d t0, fs7", "xori t1, t0, 0x7ee", "or a0, a0, t1",
        "fmv.x.d t0, fs8", "xori t1, t0, 0x222", "or a0, a0, t1", "fmv.x.d t0, fs9", "xori t1, t0, 0x333", "or a0, a0, t1",
        "fmv.x.d t0, fs10", "xori t1, t0, 0x444", "or a0, a0, t1", "fmv.x.d t0, fs11", "xori t1, t0, 0x555", "or a0, a0, t1",
        "ld t0, 464(s1)", "xor t1, t0, s10", "or a0, a0, t1", "ld t0, 472(s1)", "xor t1, t0, s11", "or a0, a0, t1",
        "sd a0, 544(s1)",
        "tail {leave}",
        ".option pop",
        leave = sym leave,
    )
}

#[unsafe(naked)]
unsafe extern "C" fn leave() {
    naked_asm!(
        ".option push", ".option arch, +d",
        "ld sp, 536(s1)",
        "ld ra, 0(sp)", "ld s0, 8(sp)", "ld s1, 16(sp)", "ld s2, 24(sp)", "ld s3, 32(sp)", "ld s4, 40(sp)", "ld s5, 48(sp)", "ld s6, 56(sp)",
        "ld s7, 64(sp)", "ld s8, 72(sp)", "ld s9, 80(sp)", "ld s10, 88(sp)", "ld s11, 96(sp)",
        "fld fs0, 104(sp)", "fld fs1, 112(sp)", "fld fs2, 120(sp)", "fld fs3, 128(sp)", "fld fs4, 136(sp)", "fld fs5, 144(sp)",
        "fld fs6, 152(sp)", "fld fs7, 160(sp)", "fld fs8, 168(sp)", "fld fs9, 176(sp)", "fld fs10, 184(sp)", "fld fs11, 192(sp)",
        "ld sp, 200(sp)",
        "ret",
        ".option pop",
    )
}

pub unsafe fn leave_with(status: i64) -> ! {
    let frame = ACTIVE.get();
    assert!(!frame.is_null(), "no generated code is running");
    unsafe {
        (*frame).signal = LEFT;
        (*frame).fault = status as u64;
        asm!("mv s1, {frame}", "tail {leave}", frame = in(reg) frame, leave = sym leave, options(noreturn))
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
        let held = signal == SIGTRAP && *(*pc as *const [u8; 4]) == HELD_CALL;
        if held && system::answer_call(x) {
            *pc += 4;
            return;
        }
        (*frame).signal = if held { FORBIDDEN_CALL } else { signal as u64 };
        (*frame).fault = *pc;
        *pc = leave as *const () as u64;
        *x.add(SAVED_S1) = frame as u64;
    }
}
pub fn canonical(ty: Type, word: u64) -> u64 {
    match ty {
        Type::B1 => word & 1,
        Type::I32 => word as i32 as i64 as u64,
        Type::F32 => word | !0 << 32,
        _ => word,
    }
}
pub fn prepare() {
    static DONE: Once = Once::new();
    DONE.call_once(|| SIGNALS.iter().for_each(|s| system::install(*s, on_signal)));
}

impl Frame {
    pub fn new(target: u64) -> Frame {
        let mut frame =
            Frame { floats: [0; 32], ints: [0; 32], target, stack: std::ptr::null(), stack_bytes: 0, saved_sp: 0, damage: 0, signal: 0, fault: 0, block: [0; 2], changed: 0 };
        *frame.word(CTX, 0) = 0x5a5a_5a5a;
        frame
    }
    pub fn word(&mut self, r: Reg, _: usize) -> &mut u64 {
        if r.is_float() { &mut self.floats[r.enc() as usize] } else { &mut self.ints[r.enc() as usize] }
    }
    pub fn changed(&self) -> u64 {
        self.changed & CALLER_SAVED.0
    }
    pub unsafe fn run(&mut self, stack: &[u8], limit: Option<Duration>) -> Stop {
        self.stack = stack.as_ptr();
        self.block[0] = &raw const self.block as u64;
        *self.word(THREAD, 0) = self.block[0];
        self.stack_bytes = stack.len() as u64;
        let before = (self.floats, self.ints);
        let timer = Timer::start(limit);
        let outer = ACTIVE.replace(self);
        let stranger = enter_as(self.block.as_ptr());
        unsafe { enter(self) };
        enter_as(stranger);
        ACTIVE.set(outer);
        drop(timer);
        let (signal, at) = unsafe { (std::ptr::read_volatile(&raw const self.signal), std::ptr::read_volatile(&raw const self.fault)) };
        let ints = (10..18).filter(|k| self.ints[*k] != before.1[*k]).fold(0, |all, k| all | 1 << k);
        self.changed = (0..32).filter(|k| self.floats[*k] != before.0[*k]).fold(ints, |all, k| all | 1 << (32 + k));
        match signal {
            LEFT => Stop::Left(at as i64),
            0 if self.damage != 0 => Stop::Damaged,
            0 => Stop::Done { failed: *self.word(FAILED, 0) != 0 },
            _ if signal == SIGALRM as u64 => Stop::TimedOut,
            number => Stop::Signal { number, at },
        }
    }
}
