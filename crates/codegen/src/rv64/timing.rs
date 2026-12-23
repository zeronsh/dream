use super::lanes::registers_of;
use super::{MInst, Op};
use crate::mir::Operation;
use dream_cpu::{Cost, Cpu, Feature, Features, Kind, Width};
use dream_rv64::op::*;

pub const USED: Features = Features::of(&[Feature::Zba, Feature::Zbb, Feature::Zbs, Feature::Zfa, Feature::Zicond, Feature::Zcb, Feature::Rvv, Feature::Zvbb]);
const SERIAL: u32 = 24;

fn kind_of(w: u32) -> Kind {
    let is = |o: u32, mask: u32| w & mask == o & mask;
    let any = |of: &[u32], mask: u32| of.iter().any(|o| is(*o, mask));
    const THREE: u32 = 0xfe00_707f;
    const TWO: u32 = 0xfff0_707f;
    const FLOATS: u32 = 0xfe00_007f;
    const SINGLE: u32 = !(1 << 25);
    match w & 0x7f {
        0x13 | 0x1b => match w & 0x707f {
            _ if any(&[CLZ.0, CLZW.0], TWO) => Kind::Lzcnt,
            _ if any(&[CTZ.0, CTZW.0], TWO) => Kind::Tzcnt,
            _ if any(&[CPOP.0, CPOPW.0], TWO) => Kind::Popcnt,
            _ if any(&[SEXT_B.0, SEXT_H.0], TWO) => Kind::SignExtend,
            _ if any(&[REV8.0, ORC_B.0], TWO) => Kind::Bswap,
            _ if any(&[RORI.0], 0xfc00_707f) || any(&[RORIW.0], THREE) => Kind::Rotate,
            f if matches!(f & 0x3000, 0x1000) => Kind::Shift,
            f if matches!(f >> 12, 2 | 3) => Kind::Setcc,
            _ => Kind::AluImm,
        },
        0x33 | 0x3b => match w & THREE {
            k if k == MUL.0 || k == MULW.0 => Kind::Mul,
            k if k == MULH.0 || k == MULHU.0 || k == MULHSU.0 => Kind::MulWide,
            k if k == DIVU.0 || k == REMU.0 => Kind::Div64,
            k if k == DIV.0 || k == REM.0 => Kind::IDiv64,
            k if k == DIVUW.0 || k == REMUW.0 => Kind::Div32,
            k if k == DIVW.0 || k == REMW.0 => Kind::IDiv32,
            k if [ROL.0, ROR.0, ROLW.0, RORW.0].contains(&k) => Kind::Rotate,
            k if [SLL.0, SRL.0, SRA.0, SLLW.0, SRLW.0, SRAW.0].contains(&k) => Kind::ShiftX,
            k if [SLT.0, SLTU.0].contains(&k) => Kind::Setcc,
            _ => Kind::Alu,
        },
        0x53 => {
            let double = w >> 25 & 1 != 0;
            match w & FLOATS & SINGLE {
                k if k == FADD_S.0 & 0xfe00_007f || k == FSUB_S.0 & 0xfe00_007f => Kind::FAdd,
                k if k == FMUL_S.0 & 0xfe00_007f => Kind::FMul,
                k if k == FDIV_S.0 & 0xfe00_007f => if double { Kind::FDivS64 } else { Kind::FDivS32 },
                k if k == FSQRT_S.0 & 0xfe00_007f => if double { Kind::FSqrtS64 } else { Kind::FSqrt32 },
                k if k == FSGNJ_S.0 & 0xfe00_007f => Kind::FLogic,
                k if k == FMIN_S.0 & 0xfe00_007f => Kind::FMinMax,
                k if k == FEQ_S.0 & 0xfe00_007f => Kind::FComi,
                k if k == FCVT_W_S.0 & 0xfe00_007f => Kind::FloatToInt,
                k if k == FCVT_S_W.0 & 0xfe00_007f => Kind::IntToFloat,
                k if k == FMV_X_W.0 & 0xfe00_007f => Kind::VToGpr,
                k if k == FMV_W_X.0 & 0xfe00_007f => Kind::GprToV,
                k if k == FCVT_S_D.0 & 0xfc00_007f => if double { Kind::FConvertWiden } else { Kind::FConvertNarrow },
                _ => Kind::FConvert,
            }
        }
        0x43 | 0x47 | 0x4b | 0x4f => Kind::Fma,
        0x2f | 0x0f | 0x73 => Kind::Xchg,
        _ => Kind::Alu,
    }
}

fn vector_kind(w: u32, sub: u8) -> Kind {
    let long = sub >> 3 & 3 == 3;
    let (six, three) = (w >> 26, w >> 12 & 7);
    if matches!(three, 1 | 5) {
        return match six {
            0x18..=0x1f => Kind::FCmp,
            0x20 | 0x21 => if long { Kind::FDiv64 } else { Kind::FDiv32 },
            0x24 => Kind::FMul,
            0x28..=0x2f => Kind::Fma,
            0x13 => if long { Kind::FSqrt64 } else { Kind::FSqrt32 },
            0x12 => match w >> 15 & 31 {
                12 => Kind::FConvertWiden,
                20 => Kind::FConvertNarrow,
                k if k & 6 == 2 => Kind::IntToFloat,
                _ => Kind::FloatToInt,
            },
            0x10 if three == 1 => Kind::VToGpr,
            0x08..=0x0a => Kind::FLogic,
            0x10 | 0x17 => Kind::VBroadcast,
            0x0e | 0x0f => Kind::VShuffle,
            _ => Kind::FAdd,
        };
    }
    if matches!(three, 2 | 6) {
        return match six {
            0x20..=0x23 => if long { Kind::FDiv64 } else { Kind::FDiv32 },
            0x24..=0x27 | 0x29 | 0x2b | 0x2d | 0x2f => if long { Kind::VMul64 } else { Kind::VMul32 },
            0x30..=0x37 => Kind::VAdd,
            0x38..=0x3f => Kind::VMulWide,
            0x10 if three == 2 && w >> 15 & 31 == 0 => Kind::VToGpr,
            0x10 if three == 2 => Kind::VMoveMask,
            0x10 => Kind::GprToV,
            0x12 => match w >> 15 & 31 {
                2..=7 => Kind::VExtend,
                12 | 13 => Kind::VLzcnt,
                14 => Kind::VPopcntB,
                _ => Kind::VShufB,
            },
            0x18..=0x1f => Kind::VLogic,
            0x0e | 0x0f => Kind::VShuffle,
            _ => Kind::VAdd,
        };
    }
    match six {
        0x09..=0x0b => Kind::VLogic,
        0x04..=0x07 => Kind::VMinMax,
        0x0c => if three == 0 { Kind::VShufB } else { Kind::VShuffle },
        0x0e | 0x0f => Kind::VShuffle,
        0x14 | 0x15 => Kind::VShiftVar,
        0x17 if w >> 25 & 1 != 0 => if three == 4 { Kind::VBroadcastGpr } else { Kind::VBroadcast },
        0x17 => Kind::VBlendVar,
        0x18..=0x1f => Kind::VCmpEq,
        0x20..=0x23 => Kind::VAddSat,
        0x25 | 0x28 | 0x29 | 0x35 => if three == 0 { Kind::VShiftVar } else { Kind::VShiftImm },
        0x2c..=0x2f => Kind::VTrunc,
        _ => Kind::VAdd,
    }
}

fn kind(i: &MInst) -> Option<Kind> {
    Some(match i.op {
        Op::Copy => Kind::Move,
        Op::Plain => kind_of(i.vop.0),
        Op::Vector => vector_kind(i.vop.0, i.sub),
        Op::Choose => Kind::Cmov,
        Op::Round => Kind::FRound,
        Op::Exclusive => Kind::Xchg,
        Op::Jcc | Op::TrapIf => Kind::Jcc,
        Op::Jmp => Kind::Jmp,
        _ => return None,
    })
}
pub fn is_vector_access(i: &MInst) -> bool {
    matches!(i.op, Op::VLoad | Op::VStore) || matches!(i.op, Op::Load | Op::Store) && i.vop.0 >> 2 & 1 != 0
}
pub fn registers(i: &MInst) -> u32 {
    if matches!(i.op, Op::Vector | Op::VLoad | Op::VStore) { registers_of(i.sub) } else { 1 }
}
fn width(i: &MInst, k: Kind, cpu: &Cpu) -> Width {
    let w = Width::of_bytes(16 * registers(i));
    if cpu.supports(k, w) { w } else { Width::B16 }
}
pub fn cost(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    kind(i).map(|k| cpu.cost(k, width(i, k, cpu)))
}
pub fn load(i: &MInst, cpu: &Cpu) -> Option<(Cost, u32)> {
    (matches!(i.op, Op::Load | Op::VLoad) && i.ndefs > 0).then(|| cpu.load(is_vector_access(i).then(|| width(i, Kind::VLoad, cpu))))
}
pub fn store(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    matches!(i.op, Op::Store | Op::VStore).then(|| {
        let k = if is_vector_access(i) { Kind::VStore } else { Kind::Store };
        cpu.cost(k, width(i, k, cpu))
    })
}
pub fn latency(i: &MInst, cpu: &Cpu) -> u32 {
    let serial = i.op.is_call() || matches!(i.op, Op::Syscall | Op::SwitchStack);
    let work = cost(i, cpu).map_or(0, |c| c.latency as u32) + load(i, cpu).map_or(0, |l| l.1);
    work + if serial { SERIAL } else { 0 }
}
