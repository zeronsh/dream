mod address;
mod before_avx;
pub mod constants;
pub mod emit;
mod expand;
mod judged;
pub mod memory;
mod narrow;
mod order;
mod places;
mod scalar;
mod shuffle;
pub mod timing;
mod uppers;
pub mod vector;
pub mod wide;

use crate::Ctx;
use crate::frame::Frame;
use crate::machine::{Assignment, Effects, Machine, Operation, Place, Reg, RegSet, chosen, places_are_registers};
use crate::mir::{CLASSES, cc};
use dream_cpu::{Cost, Cpu};
use dream_ir::{Conv, Function, Inst, Module, Param, Type};
use dream_obj::Os;
use dream_x64::abi::{self, Reg as R};
use dream_x64::asm::{Asm, Vop, vop};
use std::borrow::Cow;
use std::cell::RefCell;
use std::thread::LocalKey;

pub const MASK_TEMP: R = R::k(0);
pub const WITH_MASKS: u8 = 1;
pub const BEFORE_AVX: u8 = 2;

pub fn plain_way(cpu: &Cpu) -> u8 {
    if cpu.has_avx() { 0 } else { BEFORE_AVX }
}

pub type MInst = crate::mir::MInst<X64>;

impl From<R> for Reg {
    fn from(r: R) -> Reg {
        Reg(r.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Op {
    Copy,
    Load,
    Movzx,
    SecondByte,
    Movsx,
    Store,
    StoreImm,
    Lea,
    Alu,
    MAlu,
    MAluImm,
    AddImm,
    Add,
    Cmp,
    CmpImm,
    MCmp,
    Test,
    TestImm,
    Imul,
    ImulImm,
    Mul1,
    Div1,
    ShiftImm,
    ShiftCl,
    Neg,
    Not,
    Bswap,
    Popcnt,
    Lzcnt,
    Tzcnt,
    BitSearch,
    BtImm,
    Bt,
    Bls,
    Bmi3,
    BmiShift,
    Rorx,
    Mulx,
    Carry,
    Clear,
    Setcc,
    Cmov,
    V2,
    V3,
    V4,
    VCmov,
    TwiceTheHalf,
    Fma,
    VShift,
    VTernary,
    VStore,
    VCmp,
    Crc32,
    Sha,
    TrapIf,
    Call,
    CallInd,
    TailCall,
    TailCallInd,
    Syscall,
    Machine,
    MachineOnStack,
    Privileged,
    Xchg,
    Xadd,
    CmpXchg,
    LockAlu,
    LockAluImm,
    RmwLoop,
    Mfence,
    Prefetch,
    Pause,
    Rdtsc,
    RepMovs,
    RepStos,
    SwitchStack,
    ThreadPtr,
    BlackBox,
    Args,
    Jmp,
    Jcc,
    Table,
    Ret,
    Trap,
    Unreachable,
}

impl Operation for Op {
    fn is_beyond_reading(self) -> bool {
        matches!(self, Op::ThreadPtr | Op::Privileged)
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
}

#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct X64;

const fn regs<const N: usize>(rs: [R; N]) -> [Reg; N] {
    let mut out = [Reg(0); N];
    let mut i = 0;
    while i < N {
        out[i] = Reg(rs[i].0);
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

impl Machine for X64 {
    type Op = Op;
    type Vop = Vop;
    type Asm = Asm;
    type Notes = constants::Notes;
    const ARCH: dream_obj::Arch = dream_obj::Arch::X64;
    type Word = u64;
    const GPRS: RegSet = RegSet(0xffff);
    const VECS: RegSet = RegSet(abi::RegSet::VECTORS.bits() as u128);
    const HIGH_VECS: RegSet = RegSet(abi::RegSet::HIGH_VECTORS.bits() as u128);
    const MASK_REGS: RegSet = RegSet(abi::RegSet::MASKS.bits() as u128);
    const MASK_TEMP: RegSet = RegSet::of(regs([MASK_TEMP]));
    const CALLER_SAVED: RegSet = RegSet(abi::CALLER_SAVED.bits() as u128);
    const CALLEE_SAVED: RegSet = RegSet(abi::CALLEE_SAVED.bits() as u128);
    const HALF_SAVED: RegSet = RegSet(0);
    const LOST_ENTERING_C: RegSet = Self::VECS.minus(Self::HIGH_VECS);
    const CHAINED: RegSet = Self::CALLEE_SAVED;
    const CALLEE_ORDER: &'static [Reg] = &regs([R::RBX, R::RBP, R::R14, R::R12, R::R13, R::R15]);
    const SAVE_ORDER: &'static [Reg] = &regs([R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15]);
    const ORDER: &'static [u8] = &[0, 1, 2, 6, 7, 8, 9, 10, 11, 3, 5, 14, 12, 13, 15, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55];
    const CTX: Reg = Reg(abi::CTX.0);
    const STACK: Reg = Reg(R::RSP.0);
    const COPY_TEMP: Reg = Reg(R::v(15).0);
    const TAIL_TARGET: Option<Reg> = Some(Reg(R::RAX.0));
    const PRESSURE: [u32; CLASSES] = [14, 16, 7];
    const WIDE_PRESSURE: [u32; CLASSES] = [14, 32, 7];
    const FRAMES_COME_AND_GO: bool = true;
    const BRANCHES_LEAVE: bool = true;
    const RETURN_ADDRESS: u32 = 8;
    const EXCHANGES_VECTORS: bool = false;
    const HAS_FLAGS: bool = true;
    const MASKS: bool = true;
    const FILLS: Option<i64> = Some(1 << 20);
    const COPIES: Option<i64> = None;
    const JUMPS_THROUGH_MEMORY: bool = true;
    const TELLS_JUMPS_APART: bool = true;
    const LOG2_OF_HANDLERS: u8 = 6;
    fn expand(f: &Function, cpu: &Cpu, way: u8) -> Option<Function> {
        if way == BEFORE_AVX { expand::before_avx(f, cpu) } else { expand::expand(f, cpu, way > 0) }
    }
    fn needs_expansion(f: &Function, cpu: &Cpu, wide: bool, cold: bool, op: &Inst) -> bool {
        expand::needed(f, cpu, wide, cold, op)
    }
    fn ways(_: &Module, f: &Function, cx: &Ctx) -> &'static [u8] {
        if !cx.cpu.has_avx() {
            &[BEFORE_AVX]
        } else if f.has_wide_or_masked() && wide::has_masks(cx.cpu) {
            &[WITH_MASKS]
        } else {
            &[0]
        }
    }
    fn withheld(way: u8) -> RegSet {
        if way == BEFORE_AVX { Self::MASK_TEMP.union(RegSet::of([Self::COPY_TEMP])) } else { Self::MASK_TEMP }
    }
    fn part_of(way: u8) -> u32 {
        [32, 64, 16][way as usize]
    }
    fn chain_stack(way: u8) -> u32 {
        abi::chain_stack(way == BEFORE_AVX)
    }
    fn is_wide(way: u8) -> bool {
        way == WITH_MASKS
    }
    fn halves_arguments(way: u8) -> bool {
        way == BEFORE_AVX
    }
    fn may_gain_by_masks(f: &Function, cpu: &Cpu) -> bool {
        wide::has_masks(cpu) && !f.has_wide_or_masked() && wide::changes_lanes_of_masks(f)
    }
    fn moves_whole_lines(cpu: &Cpu) -> bool {
        cpu.vector_bytes() == 64 && wide::has_masks(cpu)
    }
    fn of_machine(r: dream_asm::Reg) -> Reg {
        Reg(r.n + match r.file {
            dream_asm::File::General => 0,
            dream_asm::File::Vector => 16,
            dream_asm::File::Mask => 48,
        })
    }
    fn has_high_vectors(cpu: &Cpu) -> bool {
        wide::has_masks(cpu)
    }
    fn reaches_high_registers(i: &MInst) -> bool {
        timing::reaches_high_registers(i)
    }
    fn share(_: &mut crate::mir::MFunc<X64>) {}
    fn worth_keeping(r: crate::mir::Remat) -> bool {
        matches!(r, crate::mir::Remat::Rodata { .. })
    }
    fn set_target(asm: &mut Asm, target: dream_obj::Target) {
        asm.form = target.form;
        asm.into_host = target.into_host;
        asm.os = target.os;
    }
    fn idle() -> &'static LocalKey<RefCell<Asm>> {
        thread_local!(static ASM: RefCell<Asm> = RefCell::new(Asm::new()));
        &ASM
    }
    fn restored(written: RegSet) -> RegSet {
        written
    }
    fn frame_size(locals: u32, align: u32, saved: u32) -> u32 {
        let size = locals.next_multiple_of(8);
        if align == 16 && (size + 8 * saved) % 16 != 8 { size + 8 } else { size }
    }
    fn frame_bytes(frame: &Frame) -> u32 {
        frame.size + 8 * frame.saved.len() as u32
    }
    fn name(r: Reg) -> String {
        format!("{:?}", R(r.0))
    }
    fn parts(tys: &[Type]) -> Cow<'_, [Type]> {
        Cow::Borrowed(tys)
    }
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> Assignment {
        let mut a = abi::Assigner::of(conv);
        let places = params.iter().enumerate().map(|(k, p)| chosen(given, k).unwrap_or_else(|| place(a.arg(p)))).collect();
        Assignment { places, stack: a.stack_bytes() }
    }
    fn rets(conv: Conv, tys: &[Type]) -> Assignment {
        let mut a = abi::Assigner::of(conv);
        let places: Vec<Place> = tys.iter().map(|t| place(a.ret(*t))).collect();
        assert!(places_are_registers(&places), "too many results for registers");
        Assignment { places, stack: 0 }
    }
    fn also_saved(conv: Conv) -> RegSet {
        RegSet(abi::also_saved(conv).bits() as u128)
    }
    fn settle(f: &mut crate::mir::MFunc<X64>, fl: &crate::flow::Flow) {
        uppers::clear_once(f, fl);
    }
    fn tells_early(f: &crate::mir::MFunc<X64>) -> bool {
        f.upper_halves == crate::mir::UpperHalves::NeverUsed
    }
    fn clobbered_by(conv: Conv) -> RegSet {
        RegSet(abi::clobbers(conv).bits() as u128)
    }
    fn reads_flags(i: &MInst) -> bool {
        match i.op {
            Op::Setcc | Op::Cmov | Op::VCmov => true,
            Op::TrapIf | Op::Jcc => i.sub != cc::TRUE,
            Op::Alu | Op::MAlu | Op::MAluImm => matches!(i.sub, 2 | 3),
            Op::Ret => i.sub == 3,
            _ => false,
        }
    }
    fn writes_flags(i: &MInst) -> bool {
        use Op::*;
        match i.op {
            Alu | Carry | MAlu | MAluImm | AddImm | Add | Cmp | CmpImm | MCmp | Test | TestImm | Imul | ImulImm | Mul1 | Div1 | ShiftImm | ShiftCl | Neg | Popcnt | Lzcnt | Tzcnt | BitSearch | BtImm | Bt | Bls | VCmp | TwiceTheHalf => true,
            Call | CallInd | Syscall | Privileged | Xadd | CmpXchg | LockAlu | LockAluImm | RmwLoop | RepMovs | RepStos | SwitchStack | Mfence | Machine | MachineOnStack => true,
            Bmi3 => i.vop == vop::ANDN,
            ThreadPtr => i.sub == 1,
            BmiShift => matches!(i.vop, vop::BZHI | vop::BEXTR),
            _ => false,
        }
    }
    fn spoils_flags(i: &MInst) -> bool {
        Self::writes_flags(i) && (!Self::adds(i) || i.has(MInst::FLAGS_USED))
    }
    fn is_term(i: &MInst) -> bool {
        matches!(i.op, Op::Jmp | Op::Jcc | Op::Table | Op::Ret | Op::Trap | Op::Unreachable | Op::TailCall | Op::TailCallInd)
    }
    fn only_compares(i: &MInst) -> bool {
        matches!(i.op, Op::Cmp | Op::CmpImm | Op::MCmp | Op::Test | Op::TestImm | Op::Bt | Op::BtImm | Op::VCmp)
    }
    fn adds(i: &MInst) -> bool {
        matches!(i.op, Op::Add | Op::AddImm)
    }
    fn steps(i: &MInst) -> bool {
        i.op == Op::AddImm || i.op == Op::Lea && i.nuses == 1 && i.msym == crate::mir::MSym::None
    }
    fn clobbers(i: &MInst) -> RegSet {
        match i.op {
            Op::Syscall => RegSet(abi::lost_in_system(if i.imm == 0 { Os::Linux } else { Os::FreeBsd }).bits() as u128),
            Op::Privileged => RegSet(dream_x64::abi::MACHINE_CLOBBERS.bits() as u128).minus(RegSet::of(regs([R::RAX]))),
            Op::SwitchStack => Self::CALLER_SAVED.union(Self::CALLEE_SAVED),
            _ => RegSet::default(),
        }
    }
    fn effects(i: &MInst) -> Effects {
        use Op::*;
        let locked = matches!(i.op, Xchg | Xadd | CmpXchg | LockAlu | LockAluImm | RmwLoop | Mfence | SwitchStack | Syscall | Privileged | Call | CallInd);
        let writes = locked || i.has(MInst::WRITES) || matches!(i.op, Store | StoreImm | MAlu | MAluImm | VStore | RepMovs | RepStos);
        let reads = locked || i.has(MInst::READS) || i.has(MInst::HAS_MEM) && i.op != Lea || matches!(i.op, RepMovs | Div1);
        Effects { reads, writes, barrier: locked || i.has(MInst::EFFECT) || matches!(i.op, TrapIf | Args | Rdtsc | BlackBox | Prefetch | Pause) }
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
        i.has(MInst::HAS_MEM) && i.op != Op::Lea
    }
}
