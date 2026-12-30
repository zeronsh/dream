mod address;
mod bases;
mod bytes;
mod compare;
mod counted;
pub mod emit;
mod expand;
mod factors;
mod float;
mod int;
mod masks;
pub mod memory;
mod returns;
mod sums;
mod tests;
pub mod timing;
mod vector;
mod walks;

use crate::frame::Frame;
use crate::isel::Isel;
use crate::machine::{Assignment, Effects, Machine, Operation, Place, Reg, RegSet, chosen};
use crate::mir::{CLASSES, Class, MBlock, MFunc, NO_OPND, Opnd, Remat, VReg};
pub use crate::words::Code;
use crate::words::layout;
use dream_a64::abi::{self, Assigner, Reg as R};
use dream_a64::op::Cond;
use dream_a64::{Asm, Width, Word};
use dream_cpu::{Cost, Cpu, Kind};
use dream_ir::{Conv, Function, Inst, Param, Type};
use std::borrow::Cow;
use std::cell::RefCell;
use std::thread::LocalKey;

pub type MInst = crate::mir::MInst<A64>;

impl From<R> for Reg {
    fn from(r: R) -> Reg {
        Reg(r.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Op {
    Copy,
    Plain,
    Carry,
    Load,
    Store,
    Args,
    Call,
    CallInd,
    TailCall,
    TailCallInd,
    Syscall,
    Machine,
    MachineOnStack,
    Privileged,
    SwitchStack,
    Exclusive,
    FillLines,
    CopyLines,
    LoadThirds,
    StoreThirds,
    LookUp,
    BlackBox,
    TrapIf,
    Jmp,
    Jcc,
    Table,
    Ret,
    Trap,
    Unreachable,
}

impl Operation for Op {
    fn is_beyond_reading(self) -> bool {
        self == Op::Privileged
    }
    const COPY: Op = Op::Copy;
    const ARGS: Op = Op::Args;
    const CALL: Op = Op::Call;
    const CALL_IND: Op = Op::CallInd;
    const TAIL_CALL: Op = Op::TailCall;
    const TAIL_CALL_IND: Op = Op::TailCallInd;
    const SYSCALL: Op = Op::Syscall;
    const SWITCH_STACK: Op = Op::SwitchStack;
    const MACHINE: Op = Op::Machine;
    const MACHINE_ON_STACK: Op = Op::MachineOnStack;
    const JMP: Op = Op::Jmp;
    const JCC: Op = Op::Jcc;
    const TABLE: Op = Op::Table;
    const RET: Op = Op::Ret;
    const TRAP: Op = Op::Trap;
    const TRAP_IF: Op = Op::TrapIf;
    const CARRY: Op = Op::Carry;
    const UNREACHABLE: Op = Op::Unreachable;
    fn is_plain(self) -> bool {
        self == Op::Plain
    }
}

#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct A64;

pub const SETS: u8 = 64;
pub const TESTS: u8 = 128;
pub const EVERYTHING: u8 = MInst::EFFECT | MInst::READS | MInst::WRITES;
pub const O: R = R::X0;
pub const V: R = R::v(0);

pub const RESULT_FIRST: i32 = layout([0, 5, 16, 10]);
pub const NO_RESULT: i32 = layout([5, 16, 10]);
pub const MOVED: i32 = layout([0, 16]);
pub const CHANGED: i32 = layout([0, 0, 5, 16, 10]);
pub const AT_ADDRESS: i32 = layout([0, 5]);
pub const EXCHANGED: i32 = layout([0, 16, 5]);
pub const COMPARED: i32 = layout([16, 16, 0, 5]);

pub const ALWAYS: u8 = Cond::Al as u8;

#[inline(always)]
pub fn word(f: impl FnOnce(&mut Word)) -> Code {
    let mut w = Word(0);
    f(&mut w);
    Code(w.0)
}
pub fn plain(kind: Kind, code: Code) -> MInst {
    MInst { vop: code, sub: kind as u8, disp: RESULT_FIRST, ..MInst::new(Op::Plain, 8) }
}
pub fn width(ty: Type) -> Width {
    if ty.scalar_bytes() == 8 { Width::X } else { Width::W }
}
pub fn width_of(size: u8) -> Width {
    if size == 8 { Width::X } else { Width::W }
}

fn parts_of(ty: Type) -> usize {
    ty.bytes().div_ceil(abi::PART).max(1) as usize
}
const fn numbered<const N: usize>(rs: [u8; N]) -> [Reg; N] {
    let mut out = [Reg(0); N];
    let mut i = 0;
    while i < N {
        out[i] = Reg(rs[i]);
        i += 1;
    }
    out
}

fn place(p: abi::Place) -> Place {
    match p {
        abi::Place::Reg(r) => Place::Reg(r.into()),
        abi::Place::Stack(at) => Place::Stack(at),
    }
}

pub const FAR: R = R::X17;
pub const V31: R = R::v(31);
const SCRATCH: RegSet = RegSet(1 << 16 | 1 << 17 | 1 << 30 | 1 << (32 + 31));

fn parts(c: i64) -> usize {
    let but = |skipped: u64| (0..4).filter(|k| (c as u64) >> (16 * k) & 0xffff != skipped).count();
    if dream_a64::imm::logical(c as u64, 64).is_some() { 1 } else { but(0).min(but(0xffff)) }
}

impl Machine for A64 {
    type Op = Op;
    type Vop = Code;
    type Asm = Asm;
    type Notes = emit::Notes;
    const ARCH: dream_obj::Arch = dream_obj::Arch::A64;
    type Word = u64;
    const GPRS: RegSet = RegSet(0xffff_ffff);
    const VECS: RegSet = RegSet(0xffff_ffff << 32);
    const CALLER_SAVED: RegSet = RegSet(abi::CALLER_SAVED.0 as u128 & !SCRATCH.0);
    const CALLEE_SAVED: RegSet = RegSet(0xff << 19 | 1 << 28 | abi::CALLEE_SAVED_LOW_HALVES.0 as u128);
    const HALF_SAVED: RegSet = RegSet(abi::CALLEE_SAVED_LOW_HALVES.0 as u128);
    const CHAINED: RegSet = RegSet(abi::CHAINED.0 as u128);
    const CALLEE_ORDER: &'static [Reg] = &numbered([19, 20, 21, 22, 23, 24, 25, 26]);
    const SAVE_ORDER: &'static [Reg] = &numbered([19, 20, 21, 22, 23, 24, 25, 26, 28, 40, 41, 42, 43, 44, 45, 46, 47]);
    const ORDER: &'static [u8] = &[
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
        62, 40, 41, 42, 43, 44, 45, 46, 47,
    ];
    const CTX: Reg = Reg(abi::CTX.0);
    const STACK: Reg = Reg(R::SP.0);
    const COPY_TEMP: Reg = Reg(V31.0);
    const PRESSURE: [u32; CLASSES] = [23, 30, 0];
    const HIGH_VECS: RegSet = RegSet(0);
    const MASK_REGS: RegSet = RegSet(0);
    const MASK_TEMP: RegSet = RegSet(0);
    const THREAD: RegSet = RegSet(1 << abi::THREAD.0);
    fn held(_: Class, _: u8) -> u8 {
        16
    }
    const TEMPS: RegSet = RegSet(1 << 16 | 1 << FAR.0);
    const RETURN_ADDRESS: u32 = 0;
    const EXCHANGES_VECTORS: bool = true;
    const HAS_FLAGS: bool = true;
    const MASKS: bool = false;
    const ONE_WAY_FIRST: bool = true;
    const PAIRS_ACCESSES: bool = true;
    const COPIES_WAIT: bool = true;
    const LOOKS_BACK: bool = true;
    const CASES_OF_A_TABLE: usize = 7;
    const TABLES_HAVE_ADDRESSES: bool = true;
    const FILLS: Option<i64> = Some(64);
    const COPIES: Option<i64> = Some(64);
    const SET_ON_ENTRY: RegSet = RegSet(1 << abi::THREAD.0);
    fn expand(f: &Function, cpu: &Cpu, _: u8) -> Option<Function> {
        expand::expand(f, cpu)
    }
    fn needs_expansion(f: &Function, _: &Cpu, _: bool, _: bool, op: &Inst) -> bool {
        expand::needed(f, op)
    }
    fn share(f: &mut MFunc<A64>) {
        crate::words::share(f)
    }
    fn settle(f: &mut MFunc<A64>, fl: &crate::flow::Flow) {
        returns::flags_that_stand(f, fl)
    }
    fn worth_keeping(r: Remat) -> bool {
        match r {
            Remat::Int(c) => parts(c) > 1,
            Remat::Rodata { .. } | Remat::Global(..) | Remat::Func(_) | Remat::Table(_) => true,
            _ => false,
        }
    }
    fn set_target(asm: &mut Asm, target: dream_obj::Target) {
        asm.set_target(target);
    }
    fn idle() -> &'static LocalKey<RefCell<Asm>> {
        thread_local!(static ASM: RefCell<Asm> = RefCell::new(Asm::new()));
        &ASM
    }
    fn restored(written: RegSet) -> RegSet {
        let halves = written.inter(Self::HALF_SAVED).0;
        let (first, second) = (halves & 0x55 << 40, halves & 0xaa << 40);
        written.union(RegSet(first << 1 | second >> 1))
    }
    fn frame_size(locals: u32, _: u32, _: u32) -> u32 {
        locals.next_multiple_of(16)
    }
    fn frame_bytes(frame: &Frame) -> u32 {
        frame.size + 16 * (emit::pairs(frame).count() as u32 + emit::keeps_record(frame) as u32)
    }
    fn shown(code: Code) -> String {
        dream_a64::decode::decode(code.0).map_or_else(|| format!("{:08x}", code.0), |d| format!("{d:?}"))
    }
    fn name(r: Reg) -> String {
        format!("{:?}", R(r.0))
    }
    fn parts(tys: &[Type]) -> Cow<'_, [Type]> {
        if tys.iter().all(|t| t.bytes() <= abi::PART) {
            return Cow::Borrowed(tys);
        }
        tys.iter().flat_map(|t| std::iter::repeat_n(abi::part_type(*t), parts_of(*t))).collect()
    }
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> Assignment {
        let mut a = Assigner::of(conv);
        let mut places = Vec::with_capacity(params.len());
        for (k, p) in params.iter().enumerate() {
            if let Some(r) = chosen(given, k) {
                places.push(r);
                continue;
            }
            let part = Param { ty: abi::part_type(p.ty), ..*p };
            places.extend((0..parts_of(p.ty)).map(|_| place(a.arg(&part))));
        }
        Assignment { places, stack: a.stack_bytes() }
    }
    fn rets(conv: Conv, tys: &[Type]) -> Assignment {
        let mut a = Assigner::of(conv);
        let places = Self::parts(tys).iter().map(|t| place(a.ret(*t))).collect();
        assert_eq!(a.stack, 0, "too many results for registers");
        Assignment { places, stack: 0 }
    }
    fn clobbered_by(conv: Conv) -> RegSet {
        let mut all = RegSet(abi::clobbers(conv).0 as u128 & !SCRATCH.0);
        all.add(Self::COPY_TEMP);
        all
    }
    fn also_saved(conv: Conv) -> RegSet {
        RegSet((abi::is_entered_by_c(conv) as u128) << abi::THREAD.0)
    }
    fn of_machine(r: dream_asm::Reg) -> Reg {
        Reg(r.n + if r.file == dream_asm::File::Vector { 32 } else { 0 })
    }
    fn reads_flags(i: &MInst) -> bool {
        match i.op {
            Op::Plain => i.has(TESTS),
            Op::Jcc | Op::TrapIf => i.nuses == 0 && i.sub != ALWAYS,
            Op::Ret => returns::returns_flag_that_stands(i),
            _ => false,
        }
    }
    fn writes_flags(i: &MInst) -> bool {
        match i.op {
            Op::Plain => i.has(SETS),
            Op::Carry => true,
            Op::Call | Op::CallInd | Op::Syscall | Op::Privileged | Op::SwitchStack | Op::Exclusive | Op::FillLines | Op::CopyLines | Op::Machine | Op::MachineOnStack => true,
            _ => false,
        }
    }
    fn returns_carry(i: &MInst) -> Option<bool> {
        returns::carry_of_return(i)
    }
    fn carry_of(i: &MInst) -> Option<bool> {
        returns::carry_of(i)
    }
    fn carry_after(f: &MFunc<A64>, b: MBlock, made: u32, taken: bool) -> Option<bool> {
        returns::carry_after(f, b, made, taken)
    }
    fn is_term(i: &MInst) -> bool {
        matches!(i.op, Op::Jmp | Op::Jcc | Op::Table | Op::Ret | Op::Trap | Op::Unreachable | Op::TailCall | Op::TailCallInd)
    }
    fn only_compares(i: &MInst) -> bool {
        i.op == Op::Plain && i.ndefs == 0 && i.has(SETS) && !i.has(TESTS)
    }
    fn adds(i: &MInst) -> bool {
        i.op == Op::Plain && i.vop.0 & 0x1f00_0000 == 0x1100_0000
    }
    fn steps(i: &MInst) -> bool {
        Self::adds(i) && i.ndefs == 1 && !i.has(SETS)
    }
    fn clobbers(i: &MInst) -> RegSet {
        match i.op {
            Op::Syscall | Op::Privileged => RegSet(0xffff).minus(RegSet(1)),
            Op::SwitchStack => Self::clobbered_by(Conv::Dream).union(Self::CALLEE_SAVED),
            _ => RegSet::default(),
        }
    }
    fn effects(i: &MInst) -> Effects {
        let heavy = matches!(i.op, Op::Call | Op::CallInd | Op::Syscall | Op::Privileged | Op::SwitchStack);
        Effects {
            reads: heavy || i.has(MInst::READS),
            writes: heavy || i.has(MInst::WRITES),
            barrier: heavy || i.has(MInst::EFFECT) || matches!(i.op, Op::TrapIf | Op::Args | Op::BlackBox),
        }
    }
    fn cost(i: &MInst, cpu: &Cpu) -> Option<Cost> {
        timing::cost(i, cpu)
    }
    fn load(i: &MInst, cpu: &Cpu) -> Option<(Cost, u32)> {
        timing::load(i, cpu)
    }
    fn store(i: &MInst, cpu: &Cpu) -> Option<Cost> {
        timing::store(i, cpu)
    }
    fn latency(i: &MInst, cpu: &Cpu) -> u32 {
        timing::latency(i, cpu)
    }
    fn fuses(first: &MInst, second: &MInst, cpu: &Cpu) -> bool {
        timing::fuses(first, second, cpu)
    }
    fn accesses_vector(i: &MInst) -> bool {
        timing::is_vector_access(i)
    }
    fn accesses_memory(i: &MInst) -> bool {
        matches!(i.op, Op::Load | Op::Store)
    }
    fn may_be_one(f: &MFunc<A64>, a: &MInst, b: &MInst) -> bool {
        let base = |i: &MInst| (i.mbase != NO_OPND).then(|| f.opnds(i)[i.mbase as usize].v);
        a.vop == b.vop && a.op == b.op && emit::paired_after(a) == Some(a.disp.abs_diff(b.disp)) && (base(a), a.msym, a.mtarget) == (base(b), b.msym, b.mtarget)
    }
}

impl Isel<'_, A64> {
    pub fn or_zero(&self, v: VReg) -> Opnd {
        if self.out.is_zero(v) { Opnd::or_zero(v) } else { Opnd::reg(v) }
    }
    fn operand(&self, code: Code, k: usize, v: VReg) -> Opnd {
        let adds = match code.0 >> 24 & 0x1f {
            0x11 => true,
            0x0b => code.0 >> 21 & 1 != 0 && k == 0,
            _ => false,
        };
        if adds { Opnd::reg(v) } else { self.or_zero(v) }
    }
    pub fn put(&mut self, kind: Kind, code: Code, d: VReg, uses: &[VReg]) {
        let mut us = [Opnd::reg(VReg::NONE); 4];
        us.iter_mut().zip(uses).enumerate().for_each(|(k, (o, u))| *o = self.operand(code, k, *u));
        self.push(plain(kind, code), &[Opnd::reg(d)], &us[..uses.len()]);
    }
    pub fn put_from_zero(&mut self, kind: Kind, code: Code, d: VReg, x: VReg) {
        let x = self.or_zero(x);
        self.push(MInst { disp: MOVED, ..plain(kind, Code(code.0 | 31 << 5)) }, &[Opnd::reg(d)], &[x]);
    }
    pub fn put_if(&mut self, kind: Kind, code: Code, d: VReg, uses: &[VReg]) {
        self.put(kind, code, d, uses);
        self.group.last_mut().unwrap().flags |= TESTS;
    }
    pub fn change(&mut self, kind: Kind, code: Code, d: VReg, from: VReg, uses: &[VReg]) {
        let mut us = [Opnd::reg(from); 4];
        us[1..].iter_mut().zip(uses).for_each(|(o, u)| *o = self.or_zero(*u));
        self.push(MInst { disp: CHANGED, ..plain(kind, code) }, &[Opnd::tied(d, 1)], &us[..uses.len() + 1]);
    }
    pub fn test(&mut self, kind: Kind, code: Code, uses: &[VReg]) {
        let mut us = [Opnd::reg(VReg::NONE); 2];
        us.iter_mut().zip(uses).enumerate().for_each(|(k, (o, u))| *o = self.operand(code, k, *u));
        let code = if self.out.class(uses[0]) == Class::Gpr { Code(code.0 | 31) } else { code };
        self.push(MInst { disp: NO_RESULT, flags: SETS, ..plain(kind, code) }, &[], &us[..uses.len()]);
    }
}
