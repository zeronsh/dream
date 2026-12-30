mod address;
mod bits;
mod condition;
pub mod emit;
mod expand;
mod float;
mod int;
mod lanes;
pub mod memory;
pub mod timing;
mod vector;

use crate::Ctx;
use crate::frame::Frame;
use crate::isel::Isel;
use crate::machine::{Assignment, Effects, Machine, Operation, Place, Reg, RegSet};
use crate::mir::{CLASSES, Class, MFunc, Opnd, Remat, VReg};
pub use crate::words::Code;
use crate::words::layout;
use dream_cpu::{Cost, Cpu, Feature};
use dream_ir::{BlockData, Conv, Function, Inst, InstNode, Module, Param, Term, Type};
use dream_rv64::Asm;
use dream_rv64::abi::{self, Assigner, Reg as R};
use dream_rv64::op::{Amo, Rr, Rri, Rrr, Rrrr, Shift};
use std::borrow::Cow;
use std::cell::RefCell;
use std::thread::LocalKey;

pub type MInst = crate::mir::MInst<Rv64>;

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
    Vector,
    VLoad,
    VStore,
    Carry,
    Load,
    Store,
    Args,
    Call,
    CallInd,
    TailCall,
    TailCallInd,
    Syscall,
    SwitchStack,
    Machine,
    MachineOnStack,
    Choose,
    Round,
    Exclusive,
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
        matches!(self, Op::Plain | Op::Vector)
    }
}

#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct Rv64;

pub fn keeps_vectors(f: &Function, cx: &Ctx, calls_with_vectors: bool) -> bool {
    let digests = |n: &InstNode| matches!(n.op, Inst::Digest(..) | Inst::Sha(..));
    f.has_vectors() && cx.cpu.has_vectors() && !(cx.scalar_calls && (f.sig.has_vectors() || calls_with_vectors)) && !f.insts.iter().any(digests)
}

pub const EVERYTHING: u8 = MInst::EFFECT | MInst::READS | MInst::WRITES;
pub const RESULT_FIRST: i32 = layout([7, 15, 20, 27]);
pub const FROM_ZERO: i32 = layout([7, 20]);
pub const EXCHANGED: i32 = layout([7, 20, 15]);
pub const ALWAYS: u8 = 1;

pub fn plain(code: u32) -> MInst {
    MInst { vop: Code(code), disp: RESULT_FIRST, ..MInst::new(Op::Plain, 8) }
}

fn place(p: abi::Place) -> Place {
    match p {
        abi::Place::Reg(r) => Place::Reg(r.into()),
        abi::Place::Stack(at) => Place::Stack(at),
    }
}
fn parts_of(ty: Type) -> usize {
    if ty.is_vector() { ty.bytes().div_ceil(abi::VECTOR) as usize } else { 1 }
}
fn part_type(ty: Type) -> Type {
    if ty.is_vector() && ty.bytes() > abi::VECTOR { ty.scalar().vec(abi::VECTOR / ty.scalar_bytes()) } else { ty }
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

pub const FAR: R = R::T5;
pub const FREE: R = R::T6;
pub const F31: R = abi::FLOAT_SCRATCH;
const SCRATCH: RegSet = RegSet(1 << R::RA.0 | 1 << FAR.0 | 1 << FREE.0 | 1 << F31.0);
const VECTORS: RegSet = RegSet(0xffff_ffff << 64);
const THREAD: RegSet = RegSet(1 << abi::THREAD.0);

impl Machine for Rv64 {
    type Op = Op;
    type Vop = Code;
    type Asm = Asm;
    type Notes = lanes::Lanes;
    const ARCH: dream_obj::Arch = dream_obj::Arch::Rv64;
    type Word = u128;
    const GPRS: RegSet = RegSet(0xffff_ffff);
    const VECS: RegSet = RegSet(0xffff_ffff << 32);
    const CALLER_SAVED: RegSet = RegSet(abi::CALLER_SAVED.0 as u128 & !SCRATCH.0 | VECTORS.0);
    const CALLEE_SAVED: RegSet = RegSet((abi::CALLEE_SAVED_INTS.0 | abi::CALLEE_SAVED_FLOATS.0) as u128 & !THREAD.0);
    const HALF_SAVED: RegSet = RegSet(0);
    const CHAINED: RegSet = RegSet(abi::CHAINED.0 as u128);
    const CALLEE_ORDER: &'static [Reg] = &numbered([8, 9, 18, 19, 20, 21, 22, 23, 24, 25]);
    const SAVE_ORDER: &'static [Reg] = &numbered([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 40, 41, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]);
    const ORDER: &'static [u8] = &[
        10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7, 28, 29, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 42, 43, 44, 45, 46, 47, 48, 49, 32, 33, 34, 35, 36, 37, 38, 39, 60, 61, 62, 40, 41, 50, 51,
        52, 53, 54, 55, 56, 57, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 65, 66, 67, 68, 69, 70, 71, 64,
    ];
    const CTX: Reg = Reg(abi::CTX.0);
    const STACK: Reg = Reg(R::SP.0);
    const COPY_TEMP: Reg = Reg(F31.0);
    const PRESSURE: [u32; CLASSES] = [22, 30, 28];
    const HIGH_VECS: RegSet = RegSet(0);
    const MASK_REGS: RegSet = VECTORS;
    const MASK_TEMP: RegSet = RegSet(1 << (lanes::V0.0 + 31));
    const THREAD: RegSet = RegSet(1 << abi::THREAD.0);
    const TEMPS: RegSet = RegSet(1 << R::ZERO.0 | 1 << FAR.0 | 1 << FREE.0 | 1 << F31.0);
    const RETURN_ADDRESS: u32 = 0;
    const EXCHANGES_VECTORS: bool = true;
    const HAS_FLAGS: bool = false;
    const VECTORS_APART: bool = true;
    const LOADS_SIGNED: bool = true;
    const MASKS: bool = false;
    const CASES_OF_A_TABLE: usize = 7;
    const FILLS: Option<i64> = None;
    const COPIES: Option<i64> = None;
    const SET_ON_ENTRY: RegSet = THREAD;
    const FAILED: Option<Reg> = Some(Reg(abi::FAILED.0));
    const SIGNED_WORDS: bool = true;
    fn expand(f: &Function, cpu: &Cpu, way: u8) -> Option<Function> {
        expand::expand(f, cpu, way)
    }
    fn held(class: Class, way: u8) -> u8 {
        if class == Class::Vec { 8 } else { abi::VECTOR as u8 * way.max(1) }
    }
    fn withheld(way: u8) -> RegSet {
        lanes::withheld(way)
    }
    fn work_of(i: &MInst) -> u32 {
        if matches!(i.op, Op::Vector | Op::VLoad | Op::VStore) { 1 + timing::registers(i) } else { 1 }
    }
    fn part_of(way: u8) -> u32 {
        abi::VECTOR * way.max(1) as u32
    }
    fn chain_stack(_: u8) -> u32 {
        abi::CHAIN_STACK
    }
    fn ways(m: &Module, f: &Function, cx: &Ctx) -> &'static [u8] {
        let given = |i: &InstNode| matches!(i.op, Inst::Call(c, _) if m.callee_sig(c).has_vectors());
        let ends = |b: &BlockData| matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if m.callee_sig(callee).has_vectors());
        let calls = || f.insts.iter().any(given) || f.blocks.iter().any(ends);
        if !keeps_vectors(f, cx, cx.scalar_calls && calls()) {
            return &[0];
        }
        let within_registers = |i: &InstNode| matches!(i.op, Inst::ShuffleBytes(a, _) if f.ty(a).bytes() > abi::VECTOR);
        match f.has_wider(abi::VECTOR) && !f.sig.has_vectors() && !calls() && !f.insts.iter().any(within_registers) {
            false => &[1],
            true if f.has_wider(2 * abi::VECTOR) => &[4, 2, 1],
            true => &[2, 1],
        }
    }
    fn told(r: RegSet) -> u64 {
        r.0 as u64 | if r.inter(VECTORS).is_empty() { 0 } else { abi::SOME_VECTORS }
    }
    fn heard(bits: u64) -> RegSet {
        RegSet((bits & !abi::SOME_VECTORS) as u128 | if bits & abi::SOME_VECTORS != 0 { VECTORS.0 } else { 0 })
    }
    fn needs_expansion(f: &Function, cpu: &Cpu, _: bool, _: bool, op: &Inst) -> bool {
        expand::needed(f, cpu, op)
    }
    fn share(f: &mut MFunc<Rv64>) {
        crate::words::share(f)
    }
    fn worth_keeping(r: Remat) -> bool {
        !matches!(r, Remat::Int(0) | Remat::Zero)
    }
    fn set_target(asm: &mut Asm, target: dream_obj::Target) {
        asm.set_target(target);
    }
    fn idle() -> &'static LocalKey<RefCell<Asm>> {
        thread_local!(static ASM: RefCell<Asm> = RefCell::new(Asm::default()));
        &ASM
    }
    fn restored(written: RegSet) -> RegSet {
        written
    }
    fn frame_size(locals: u32, _: u32, _: u32) -> u32 {
        locals.next_multiple_of(16)
    }
    fn frame_bytes(frame: &Frame) -> u32 {
        frame.size + emit::kept_bytes(frame)
    }
    fn shown(code: Code) -> String {
        dream_rv64::decode::decode(code.0, 0).unwrap_or_else(|| format!("{:08x}", code.0))
    }
    fn name(r: Reg) -> String {
        format!("{:?}", R(r.0))
    }
    fn parts(tys: &[Type]) -> Cow<'_, [Type]> {
        if tys.iter().all(|t| t.bytes() <= abi::VECTOR) {
            return Cow::Borrowed(tys);
        }
        tys.iter().flat_map(|t| std::iter::repeat_n(part_type(*t), parts_of(*t))).collect()
    }
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> Assignment {
        assert!(given.is_empty(), "registers are not chosen for this machine");
        let mut a = Assigner::of(conv);
        let mut places = Vec::with_capacity(params.len());
        for p in params {
            let part = Param { ty: part_type(p.ty), ..*p };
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
        RegSet(abi::clobbers(conv).0 as u128 & !SCRATCH.0 | VECTORS.0)
    }
    fn also_saved(conv: Conv) -> RegSet {
        if abi::is_entered_by_c(conv) { THREAD } else { RegSet(0) }
    }
    fn reads_flags(_: &MInst) -> bool {
        false
    }
    fn writes_flags(_: &MInst) -> bool {
        false
    }
    fn is_term(i: &MInst) -> bool {
        matches!(i.op, Op::Jmp | Op::Jcc | Op::Table | Op::Ret | Op::Trap | Op::Unreachable | Op::TailCall | Op::TailCallInd)
    }
    fn only_compares(_: &MInst) -> bool {
        false
    }
    fn adds(i: &MInst) -> bool {
        i.op == Op::Plain && matches!(i.vop.0 & 0x707f, 0x13 | 0x1b)
    }
    fn chooses(i: &MInst) -> bool {
        i.op == Op::Choose
    }
    fn steps(i: &MInst) -> bool {
        Self::adds(i) && i.ndefs == 1
    }
    fn of_machine(r: dream_asm::Reg) -> Reg {
        Reg(r.n + if r.file == dream_asm::File::Vector { 32 } else { 0 })
    }
    fn clobbers(i: &MInst) -> RegSet {
        match i.op {
            Op::SwitchStack => Self::CALLER_SAVED.union(Self::CALLEE_SAVED).minus(RegSet::of([Reg(abi::FRAME.0)])),
            Op::Syscall => VECTORS,
            _ => RegSet::default(),
        }
    }
    fn effects(i: &MInst) -> Effects {
        let heavy = matches!(i.op, Op::Call | Op::CallInd | Op::Syscall | Op::SwitchStack);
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
    fn fuses(_: &MInst, _: &MInst, _: &Cpu) -> bool {
        false
    }
    fn accesses_vector(i: &MInst) -> bool {
        timing::is_vector_access(i)
    }
    fn accesses_memory(i: &MInst) -> bool {
        matches!(i.op, Op::Load | Op::Store | Op::VLoad | Op::VStore)
    }
}

impl Isel<'_, Rv64> {
    pub fn has(&self, f: Feature) -> bool {
        self.cx.cpu.features.has(f)
    }
    pub fn or_zero(&self, v: VReg) -> Opnd {
        if self.out.is_zero(v) { Opnd::or_zero(v) } else { Opnd::reg(v) }
    }
    pub fn put(&mut self, i: MInst, d: VReg, uses: &[VReg]) {
        let mut us = [Opnd::reg(VReg::NONE); 4];
        us.iter_mut().zip(uses).for_each(|(o, u)| *o = self.or_zero(*u));
        self.push(i, &[Opnd::reg(d)], &us[..uses.len()]);
    }
    pub fn rrr(&mut self, o: Rrr, d: VReg, x: VReg, y: VReg) {
        self.put(plain(o.0), d, &[x, y]);
    }
    pub fn rri(&mut self, o: Rri, d: VReg, x: VReg, c: i64) {
        debug_assert!(dream_rv64::imm::fits12(c), "{c} does not fit");
        self.put(plain(o.0 | (c as u32) << 20), d, &[x]);
    }
    pub fn by(&mut self, o: Shift, d: VReg, x: VReg, by: u32) {
        debug_assert!(by < 64);
        self.put(plain(o.0 | by << 20), d, &[x]);
    }
    pub fn rr(&mut self, o: Rr, d: VReg, x: VReg) {
        self.put(plain(o.0), d, &[x]);
    }
    pub fn rrrr(&mut self, o: Rrrr, d: VReg, [x, y, z]: [VReg; 3]) {
        self.put(plain(o.0), d, &[x, y, z]);
    }
    pub fn from_zero(&mut self, o: Rrr, d: VReg, x: VReg) {
        self.put(MInst { disp: FROM_ZERO, ..plain(o.0) }, d, &[x]);
    }
    pub fn amo(&mut self, o: Amo, d: VReg, x: VReg, at: VReg) {
        self.put(MInst { disp: EXCHANGED, flags: EVERYTHING, ..plain(o.0) }, d, &[x, at]);
    }
}
