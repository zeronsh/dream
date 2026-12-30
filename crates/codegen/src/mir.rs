use dream_base::{BitSet, IndexVec, List, Pool, Span, newtype_index};
use dream_ir::{AliasClass, AliasId, Conv, FuncId, GlobalId, TrapCode};

pub use crate::machine::{Machine, Place, Operation, Reg, RegSet};

newtype_index!(pub struct VReg, "r");
newtype_index!(pub struct MBlock, "m");

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Class {
    Gpr,
    Vec,
    Mask,
}
pub const CLASSES: usize = 3;
impl Class {
    pub const ALL: [Class; CLASSES] = [Class::Gpr, Class::Vec, Class::Mask];
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Remat {
    Int(i64),
    Rodata { off: u32, load: ConstLoad },
    Zero,
    Ones,
    Lanes(u8),
    Global(GlobalId, i32),
    Func(FuncId),
    Import(FuncId),
    Slot(u32, i32),
    Table(u32),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum ConstLoad {
    Full,
    Scalar32,
    Scalar64,
    Mask,
    Lanes(u8),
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
    pub const ZERO: u8 = 8;
    pub fn reg(v: VReg) -> Opnd {
        Opnd { v, con: Con::Reg, arg: 0, flags: 0 }
    }
    pub fn fixed(v: VReg, r: impl Into<Reg>) -> Opnd {
        Opnd { v, con: Con::Fixed, arg: r.into().0, flags: 0 }
    }
    pub fn tied(v: VReg, candidates: u8) -> Opnd {
        Opnd { v, con: Con::Tied, arg: candidates, flags: 0 }
    }
    pub fn mem_ok(v: VReg) -> Opnd {
        Opnd { v, con: Con::Reg, arg: 0, flags: Opnd::MEM_OK }
    }
    pub fn or_zero(v: VReg) -> Opnd {
        Opnd { v, con: Con::Reg, arg: 0, flags: Opnd::ZERO }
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
pub enum MSym {
    None,
    Slot,
    Global,
    Out,
}

pub const NO_OPND: u8 = 0xff;

#[derive(Clone, Copy, Debug)]
pub struct MInst<M: Machine> {
    pub op: M::Op,
    pub size: u8,
    pub sub: u8,
    pub flags: u8,
    pub ops: u32,
    pub ndefs: u8,
    pub nuses: u8,
    pub mbase: u8,
    pub mindex: u8,
    pub mmask: u8,
    pub mscale: u8,
    pub msym: MSym,
    pub mtarget: u32,
    pub disp: i32,
    pub imm: i32,
    pub vop: M::Vop,
    pub at: u32,
    pub alias: AliasId,
}
impl<M: Machine> MInst<M> {
    pub const HAS_MEM: u8 = 1;
    pub const HAS_IMM: u8 = 2;
    pub const FLAGS_USED: u8 = 4;
    pub const READS: u8 = 8;
    pub const WRITES: u8 = 16;
    pub const EFFECT: u8 = 32;
    pub const ZERO: u8 = 64;
    pub const EACH: u8 = 128;

    pub fn new(op: M::Op, size: u8) -> MInst<M> {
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
            mmask: NO_OPND,
            mscale: 1,
            msym: MSym::None,
            mtarget: 0,
            disp: 0,
            imm: 0,
            vop: M::Vop::default(),
            at: u32::MAX,
            alias: AliasId::NONE,
        }
    }
    pub fn has(&self, f: u8) -> bool {
        self.flags & f != 0
    }
    pub fn n(&self) -> usize {
        self.ndefs as usize + self.nuses as usize
    }
    pub fn range(&self) -> std::ops::Range<usize> {
        self.ops as usize..self.ops as usize + self.n()
    }
    pub fn reads_flags(&self) -> bool {
        M::reads_flags(self)
    }
    pub fn writes_flags(&self) -> bool {
        M::writes_flags(self)
    }
    pub fn is_term(&self) -> bool {
        M::is_term(self)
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
    pub also_lost: RegSet,
    pub clears_upper_halves: bool,
    pub asks_system: bool,
    pub through_slot: bool,
}

#[derive(Clone, Debug)]
pub struct Machined {
    pub template: dream_asm::Template,
    pub clobbers: RegSet,
    pub places: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum UpperHalves {
    #[default]
    Kept,
    NeverUsed,
    ClearedAfterCalls,
    Cleared,
}

#[derive(Clone, Debug, Default)]
pub struct MFunc<M: Machine> {
    pub insts: Vec<MInst<M>>,
    pub ops: Vec<Opnd>,
    pub blocks: IndexVec<MBlock, MBlockData>,
    pub vregs: IndexVec<VReg, VData>,
    pub remats: Vec<Remat>,
    pub regs: Pool<VReg>,
    pub succs: Pool<Succ>,
    pub calls: Vec<CallInfo>,
    pub machined: Vec<Machined>,
    pub traps: Vec<(TrapCode, Span)>,
    pub spans: Vec<Span>,
    pub rodata: crate::rodata::Rodata,
    pub slots: Vec<(u32, u8)>,
    pub out_args: u32,
    pub in_homes: Vec<(VReg, u32)>,
    pub ctx: Option<VReg>,
    pub given: RegSet,
    pub arrivals: Vec<(VReg, Reg)>,
    pub fallible: bool,
    pub upper_halves: UpperHalves,
    pub clears_first: bool,
    pub conv: Conv,
    pub own_stack: bool,
    pub also_saved: RegSet,
    pub wide: bool,
    pub high: bool,
    pub way: u8,
    pub low: BitSet,
    pub alias: IndexVec<AliasId, AliasClass>,
}
impl<M: Machine> MFunc<M> {
    pub fn saved(&self) -> RegSet {
        self.kept().union(self.also_saved)
    }
    pub fn arrives(&self, v: VReg) -> RegSet {
        RegSet(self.arrivals.iter().filter(|a| a.0 == v).fold(0, |all, a| all | 1 << a.1.0)).inter(self.given)
    }
    pub fn arrives_in(&self, v: VReg, r: Reg) -> bool {
        self.given.has(r) && self.arrivals.contains(&(v, r))
    }
    pub fn chained(&self) -> bool {
        self.conv == Conv::Chain
    }
    pub fn kept(&self) -> RegSet {
        if self.chained() { M::CALLEE_SAVED.minus(M::CHAINED) } else { M::CALLEE_SAVED }
    }
    pub fn vreg(&mut self, class: Class, bytes: u8) -> VReg {
        self.vregs.push(VData { class, bytes, remat: u32::MAX })
    }
    pub fn classes(&self) -> std::ops::Range<usize> {
        0..if self.wide { CLASSES } else { 2 }
    }
    pub fn class(&self, v: VReg) -> Class {
        self.vregs[v].class
    }
    pub fn registers(&self, v: VReg) -> RegSet {
        let all = M::registers(self.class(v));
        if self.low.contains(v.0 as usize) { all.minus(M::HIGH_VECS) } else { all }
    }
    pub fn low_registers(&self) -> BitSet {
        let mut low = BitSet::new(self.vregs.len());
        for i in self.insts.iter().filter(|i| !M::reaches_high_registers(i)) {
            self.opnds(i).iter().for_each(|o| _ = low.insert(o.v.0 as usize));
        }
        low
    }
    pub fn pressure(&self) -> [u32; CLASSES] {
        let mut most = if self.high { M::WIDE_PRESSURE } else { M::PRESSURE };
        most[Class::Mask as usize] /= self.way.max(1) as u32;
        most
    }
    pub fn remat(&self, v: VReg) -> Option<Remat> {
        self.remats.get(self.vregs[v].remat as usize).copied()
    }
    pub fn is_zero(&self, v: VReg) -> bool {
        self.remat(v) == Some(Remat::Int(0))
    }
    pub fn is_wide(&self, v: VReg) -> bool {
        self.vregs[v].bytes > 8
    }
    pub fn opnds(&self, i: &MInst<M>) -> &[Opnd] {
        &self.ops[i.range()]
    }
    pub fn clobbers(&self, i: &MInst<M>) -> RegSet {
        if i.op.is_call() {
            self.calls[i.imm as usize].clobbers
        } else if i.op.is_machine() {
            self.machined[i.imm as usize].clobbers
        } else {
            M::clobbers(i)
        }
    }
    pub fn loses(&self, i: &MInst<M>) -> (RegSet, RegSet) {
        let all = self.clobbers(i);
        let halves = if i.op == M::Op::SWITCH_STACK { RegSet::default() } else { all.inter(M::HALF_SAVED) };
        (all.minus(halves), halves)
    }
}
