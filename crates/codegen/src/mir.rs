use dream_base::{IndexVec, List, Pool, Span, newtype_index};
use dream_ir::{FuncId, GlobalId, TrapCode};
use dream_x64::abi::{Reg, RegSet};
use dream_x64::asm::{Cond, Sz, Vop};

newtype_index!(pub struct VReg, "r");
newtype_index!(pub struct MBlock, "m");

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Class {
    Gpr,
    Vec,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Remat {
    Int(i64),
    Rodata { off: u32, load: ConstLoad },
    Zero,
    Ones,
    Global(GlobalId, i32),
    Func(FuncId),
    Slot(u32, i32),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum ConstLoad {
    Full,
    Scalar32,
    Scalar64,
}

#[derive(Clone, Copy, Debug)]
pub struct VData {
    pub class: Class,
    pub bytes: u8,
    pub remat: u32,
}
impl VData {
    pub fn is_remat(&self) -> bool {
        self.remat != u32::MAX
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Con {
    Reg,
    Fixed,
    Tied,
}

#[derive(Clone, Copy, Debug)]
pub struct Opnd {
    pub v: VReg,
    pub con: Con,
    pub arg: u8,
    pub flags: u8,
}
impl Opnd {
    pub const EARLY: u8 = 1;
    pub const LATE: u8 = 2;
    pub const MEM_OK: u8 = 4;
    pub fn reg(v: VReg) -> Opnd {
        Opnd { v, con: Con::Reg, arg: 0, flags: 0 }
    }
    pub fn fixed(v: VReg, r: Reg) -> Opnd {
        Opnd { v, con: Con::Fixed, arg: r.0, flags: 0 }
    }
    pub fn tied(v: VReg, candidates: u8) -> Opnd {
        Opnd { v, con: Con::Tied, arg: candidates, flags: 0 }
    }
    pub fn mem_ok(v: VReg) -> Opnd {
        Opnd { v, con: Con::Reg, arg: 0, flags: Opnd::MEM_OK }
    }
    pub fn early(mut self) -> Opnd {
        self.flags |= Opnd::EARLY;
        self
    }
    pub fn late(mut self) -> Opnd {
        self.flags |= Opnd::LATE;
        self
    }
    pub fn has(&self, f: u8) -> bool {
        self.flags & f != 0
    }
    pub fn preg(&self) -> Reg {
        debug_assert!(self.con == Con::Fixed);
        Reg(self.arg)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Op {
    Copy,
    Load,
    Movzx,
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
    BtImm,
    Bt,
    Bls,
    Bmi3,
    BmiShift,
    Rorx,
    Mulx,
    Setcc,
    Cmov,
    V2,
    V3,
    V4,
    VCmov,
    Fma,
    VShift,
    VTernary,
    VStore,
    VCmp,
    TrapIf,
    Call,
    CallInd,
    TailCall,
    TailCallInd,
    Syscall,
    Xchg,
    Xadd,
    CmpXchg,
    LockAlu,
    LockAluImm,
    RmwLoop,
    Mfence,
    Prefetch,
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum MSym {
    None,
    Slot,
    Global,
    Out,
}

pub const NO_OPND: u8 = 0xff;

#[derive(Clone, Copy, Debug)]
pub struct MInst {
    pub op: Op,
    pub size: u8,
    pub sub: u8,
    pub flags: u8,
    pub ops: u32,
    pub ndefs: u8,
    pub nuses: u8,
    pub mbase: u8,
    pub mindex: u8,
    pub mscale: u8,
    pub msym: MSym,
    pub mtarget: u32,
    pub disp: i32,
    pub imm: i32,
    pub vop: Vop,
    pub at: u32,
}
impl MInst {
    pub const HAS_MEM: u8 = 1;
    pub const HAS_IMM: u8 = 2;
    pub const FLAGS_USED: u8 = 4;
    pub const READS: u8 = 8;
    pub const WRITES: u8 = 16;
    pub const EFFECT: u8 = 32;

    pub fn new(op: Op, size: u8) -> MInst {
        MInst {
            op,
            size,
            sub: 0,
            flags: 0,
            ops: 0,
            ndefs: 0,
            nuses: 0,
            mbase: NO_OPND,
            mindex: NO_OPND,
            mscale: 1,
            msym: MSym::None,
            mtarget: 0,
            disp: 0,
            imm: 0,
            vop: Vop(0),
            at: u32::MAX,
        }
    }
    pub fn has(&self, f: u8) -> bool {
        self.flags & f != 0
    }
    pub fn sz(&self) -> Sz {
        Sz::of_bytes(self.size as u32)
    }
    pub fn n(&self) -> usize {
        self.ndefs as usize + self.nuses as usize
    }
    pub fn range(&self) -> std::ops::Range<usize> {
        self.ops as usize..self.ops as usize + self.n()
    }
    pub fn reads_eflags(&self) -> bool {
        matches!(self.op, Op::TrapIf | Op::Setcc | Op::Cmov | Op::VCmov | Op::Jcc) || self.op == Op::Alu && matches!(self.sub, 2 | 3) || self.op == Op::Ret && self.sub == 3
    }
    pub fn writes_eflags(&self) -> bool {
        use Op::*;
        match self.op {
            Alu | MAlu | MAluImm | AddImm | Add | Cmp | CmpImm | MCmp | Test | TestImm | Imul | ImulImm | Mul1 | Div1 | ShiftImm | ShiftCl | Neg | Popcnt | Lzcnt | Tzcnt | BtImm | Bt | Bls | VCmp => true,
            Call | CallInd | Syscall | Xadd | CmpXchg | LockAlu | LockAluImm | RmwLoop | RepMovs | RepStos | SwitchStack => true,
            Bmi3 => self.vop == dream_x64::asm::vop::ANDN,
            BmiShift => matches!(self.vop, dream_x64::asm::vop::BZHI | dream_x64::asm::vop::BEXTR),
            _ => false,
        }
    }
    pub fn is_term(&self) -> bool {
        matches!(self.op, Op::Jmp | Op::Jcc | Op::Table | Op::Ret | Op::Trap | Op::Unreachable | Op::TailCall | Op::TailCallInd)
    }
}

pub mod cc {
    pub const EQ_ORD: u8 = 16;
    pub const NE_UNO: u8 = 17;
    pub const TRUE: u8 = 18;
    pub const FALSE: u8 = 19;
    pub fn negate(c: u8) -> u8 {
        c ^ 1
    }
}
pub fn cond(c: u8) -> Cond {
    Cond::ALL[c as usize]
}

#[derive(Clone, Copy, Debug)]
pub struct Succ {
    pub block: MBlock,
    pub args: List<VReg>,
    pub prob: f32,
}

#[derive(Clone, Debug)]
pub struct MBlockData {
    pub insts: std::ops::Range<u32>,
    pub params: List<VReg>,
    pub succs: List<Succ>,
    pub preds: u32,
    pub freq: f32,
    pub depth: u32,
}

#[derive(Clone, Debug)]
pub struct CallInfo {
    pub target: Option<FuncId>,
    pub clobbers: RegSet,
}

#[derive(Clone, Debug, Default)]
pub struct MFunc {
    pub insts: Vec<MInst>,
    pub ops: Vec<Opnd>,
    pub blocks: IndexVec<MBlock, MBlockData>,
    pub vregs: IndexVec<VReg, VData>,
    pub remats: Vec<Remat>,
    pub regs: Pool<VReg>,
    pub succs: Pool<Succ>,
    pub calls: Vec<CallInfo>,
    pub traps: Vec<(TrapCode, Span)>,
    pub spans: Vec<Span>,
    pub rodata: crate::rodata::Rodata,
    pub slots: Vec<(u32, u8)>,
    pub out_args: u32,
    pub in_args: u32,
    pub in_homes: Vec<(VReg, u32)>,
    pub ctx: Option<VReg>,
    pub fallible: bool,
}
impl MFunc {
    pub fn vreg(&mut self, class: Class, bytes: u8) -> VReg {
        self.vregs.push(VData { class, bytes, remat: u32::MAX })
    }
    pub fn class(&self, v: VReg) -> Class {
        self.vregs[v].class
    }
    pub fn remat(&self, v: VReg) -> Option<Remat> {
        self.remats.get(self.vregs[v].remat as usize).copied()
    }
    pub fn opnds(&self, i: &MInst) -> &[Opnd] {
        &self.ops[i.range()]
    }
    pub fn clobbers(&self, i: &MInst) -> RegSet {
        match i.op {
            Op::Call | Op::CallInd => self.calls[i.imm as usize].clobbers,
            Op::Syscall => RegSet::of(&[Reg::RCX, Reg::R11]),
            Op::SwitchStack => dream_x64::abi::CALLER_SAVED,
            _ => RegSet::default(),
        }
    }
}
