use super::{MInst, Op};
use crate::mir::*;
use dream_cpu::{Cost, Cpu, Feature, Features, FlagSetter, Kind, Width};
use dream_x64::asm::{Alu, Cond, Shift, Un1, VShift, Vop, vop::*};

pub const USED: Features = Features::V2.union(Features::V3).union(Features::of(&[Feature::Avx512f, Feature::Avx512dq, Feature::Avx512bw, Feature::Avx512vl, Feature::Vpopcntdq, Feature::Bitalg, Feature::Vbmi, Feature::Avx512cd, Feature::Gfni]));

pub fn feature(v: Vop) -> Option<Feature> {
    Some(match v {
        VPMULLQ => Feature::Avx512dq,
        VPSLLVW | VPSRLVW | VPSRAVW => Feature::Avx512bw,
        VPOPCNTD | VPOPCNTQ => Feature::Vpopcntdq,
        VPOPCNTB | VPOPCNTW => Feature::Bitalg,
        VPERMB | VPERMT2B => Feature::Vbmi,
        VPMADD52LUQ | VPMADD52HUQ => return None,
        VGF2P8AFFINEQB => Feature::Gfni,
        VPLZCNTD | VPLZCNTQ => Feature::Avx512cd,
        v if v.needs_evex() || v.is_mask_op() => Feature::Avx512vl,
        _ => return None,
    })
}

fn vector_kind(v: Vop, narrow: bool) -> Kind {
    match v {
        VMOVSS | VMOVSD | VMOVUPS | VMOVD | VMOVQ_GPR => Kind::GprToV,
        VPAND | VPOR | VPXOR | VPANDN | VPANDQ | VPORQ | VPXORQ | VPANDNQ => Kind::VLogic,
        VANDPS | VANDNPS | VORPS | VXORPS => Kind::FLogic,
        VPADDB | VPADDW | VPADDD | VPADDQ | VPSUBB | VPSUBW | VPSUBD | VPSUBQ => Kind::VAdd,
        VPADDSB | VPADDSW | VPADDUSB | VPADDUSW | VPSUBSB | VPSUBSW | VPSUBUSB | VPSUBUSW | VPAVGB | VPAVGW => Kind::VAddSat,
        VPMINSB | VPMINSW | VPMINSD | VPMINUB | VPMINUW | VPMINUD | VPMAXSB | VPMAXSW | VPMAXSD | VPMAXUB | VPMAXUW | VPMAXUD => Kind::VMinMax,
        VPMINSQ | VPMINUQ | VPMAXSQ | VPMAXUQ => Kind::VMinMax,
        VPCMPB_K | VPCMPW_K | VPCMPD_K | VPCMPQ_K | VPCMPUB_K | VPCMPUW_K | VPCMPUD_K | VPCMPUQ_K => Kind::VCmpMask,
        VCMPPS_K | VCMPPD_K => Kind::FCmpMask,
        VPTESTMB | VPTESTMW | VPTESTMD | VPTESTMQ | VPTESTNMB | VPTESTNMW | VPTESTNMD | VPTESTNMQ => Kind::VTestMask,
        VPMOVM2B | VPMOVM2W | VPMOVM2D | VPMOVM2Q => Kind::MaskToV,
        VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M => Kind::VToMask,
        VPBLENDMB | VPBLENDMW | VPBLENDMD | VPBLENDMQ | VMOVDQU8 | VMOVDQU16 | VMOVDQU32 | VMOVDQU64 => Kind::VBlendMask,
        KMOVB_GPR | KMOVW_GPR | KMOVD_GPR | KMOVQ_GPR => Kind::GprToK,
        KMOVB_TO_GPR | KMOVW_TO_GPR | KMOVD_TO_GPR | KMOVQ_TO_GPR => Kind::KToGpr,
        KORTESTB | KORTESTW | KORTESTD | KORTESTQ => Kind::KTest,
        KANDQ | KANDNQ | KORQ | KXORQ | KXNORQ | KNOTQ => Kind::KLogic64,
        KSHIFTRB | KSHIFTRW | KSHIFTRD | KSHIFTRQ | KSHIFTLB | KSHIFTLW | KSHIFTLD | KSHIFTLQ => Kind::KShift,
        KUNPCKBW | KUNPCKWD | KUNPCKDQ => Kind::KUnpack,
        v if v.is_mask_op() => Kind::KLogic,
        VPMOVUSWB_ST | VPMOVUSDB_ST | VPMOVUSDW_ST | VPMOVUSQD_ST | VPMOVSWB_ST | VPMOVSDB_ST | VPMOVSDW_ST | VPMOVSQD_ST | VPMOVWB_ST | VPMOVDB_ST | VPMOVQB_ST | VPMOVDW_ST | VPMOVQW_ST | VPMOVQD_ST => Kind::VTrunc,
        VPERMB => Kind::VPermB,
        VPERMT2B | VPERMT2W | VPERMT2D | VPERMT2Q => Kind::VPermT2D,
        VSHUFI64X2 => Kind::VPerm2x128,
        VINSERTI64X4 => Kind::VInsert128,
        VEXTRACTI64X4_ST => Kind::VExtract128,
        VPBROADCASTB_GPR | VPBROADCASTW_GPR | VPBROADCASTD_GPR | VPBROADCASTQ_GPR => Kind::VBroadcastGpr,
        VPLZCNTD | VPLZCNTQ => Kind::VLzcnt,
        VPERMW | VPERMQV | VALIGND => Kind::VPermD,
        VPABSB | VPABSW | VPABSD | VPABSQ => Kind::VAbs,
        VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ | VPCMPGTB | VPCMPGTW | VPCMPGTD => Kind::VCmpEq,
        VPCMPGTQ => Kind::VCmpGt64,
        VPMULLW | VPMULHW | VPMULHUW => Kind::VMul16,
        VPMULLD => Kind::VMul32,
        VAESENC | VAESENCLAST | VAESDEC | VAESDECLAST | VPCLMULQDQ | VGF2P8AFFINEQB => Kind::VMul16,
        VPMULLQ => Kind::VMul64,
        VPMULDQ | VPMULUDQ => Kind::VMulWide,
        VPMADDWD | VPMADDUBSW | VPMADD52LUQ | VPMADD52HUQ => Kind::VMadd,
        VPSADBW => Kind::VSad,
        VPSLLVD | VPSLLVQ | VPSRLVD | VPSRLVQ | VPSRAVD | VPSRAVQ => Kind::VShiftVar,
        VPSLLVW | VPSRLVW | VPSRAVW => Kind::VShiftVar16,
        VPROLVD | VPROLVQ | VPRORVD | VPRORVQ => Kind::VRotateVar,
        VPOPCNTD | VPOPCNTQ => Kind::VPopcnt,
        VPOPCNTB | VPOPCNTW => Kind::VPopcntB,
        VPTERNLOGD | VPTERNLOGQ => Kind::VTernary,
        VPSHUFD | VPERMILPS | VPERMILPD | VMOVSHDUP | VMOVDDUP | VSHUFPS | VSHUFPD => Kind::VShuffle,
        VPSHUFB => Kind::VShufB,
        VPUNPCKLBW | VPUNPCKLWD | VPUNPCKLDQ | VPUNPCKLQDQ | VPUNPCKHBW | VPUNPCKHWD | VPUNPCKHDQ | VPUNPCKHQDQ | VUNPCKLPS | VUNPCKLPD | VMOVHPD | VINSERTPS => Kind::VUnpack,
        VPACKSSWB | VPACKUSWB | VPACKSSDW | VPACKUSDW => Kind::VPack,
        VPALIGNR => Kind::VAlign,
        VPERMQ | VPERMPD => Kind::VPermQ,
        VPERMD | VPERMPS | VPCOMPRESSD_ST | VPCOMPRESSQ_ST => Kind::VPermD,
        VPERM2I128 | VPERM2F128 => Kind::VPerm2x128,
        VINSERTI128 | VINSERTF128 => Kind::VInsert128,
        VEXTRACTI128_ST | VEXTRACTF128_ST => Kind::VExtract128,
        VPBROADCASTB | VPBROADCASTW => Kind::VBroadcastB,
        VPBROADCASTD | VPBROADCASTQ | VBROADCASTSS | VBROADCASTSD | VBROADCASTF128 | VBROADCASTI128 => Kind::VBroadcast,
        VPBLENDD | VPBLENDW | VBLENDPS | VBLENDPD | VPMASKMOVD | VPMASKMOVQ | VMASKMOVPS | VMASKMOVPD => Kind::VBlendImm,
        VPBLENDVB | VBLENDVPS | VBLENDVPD => Kind::VBlendVar,
        VPMOVSXBW | VPMOVSXBD | VPMOVSXBQ | VPMOVSXWD | VPMOVSXWQ | VPMOVSXDQ | VPMOVZXBW | VPMOVZXBD | VPMOVZXBQ | VPMOVZXWD | VPMOVZXWQ | VPMOVZXDQ => Kind::VExtend,
        VPMOVMSKB | VMOVMSKPS | VMOVMSKPD => Kind::VMoveMask,
        VMOVD_ST | VMOVQ_GPR_ST => Kind::VToGpr,
        VPEXTRB_ST | VPEXTRW_ST | VPEXTRD_ST | VPEXTRQ_ST => Kind::VExtractLane,
        VPINSRB | VPINSRW | VPINSRD | VPINSRQ => Kind::VInsertLane,
        VADDPS | VADDPD | VADDSS | VADDSD | VADDSUBPS | VADDSUBPD | VSUBPS | VSUBPD | VSUBSS | VSUBSD => Kind::FAdd,
        VMULPS | VMULPD | VMULSS | VMULSD => Kind::FMul,
        VMINPS | VMINPD | VMINSS | VMINSD | VMAXPS | VMAXPD | VMAXSS | VMAXSD => Kind::FMinMax,
        VCMPPS | VCMPPD | VCMPSS | VCMPSD => Kind::FCmp,
        VUCOMISS | VUCOMISD | VPTEST => Kind::FComi,
        VDIVPS => Kind::FDiv32,
        VDIVPD => Kind::FDiv64,
        VDIVSS => Kind::FDivS32,
        VDIVSD => Kind::FDivS64,
        VSQRTPS | VSQRTSS => Kind::FSqrt32,
        VSQRTPD => Kind::FSqrt64,
        VSQRTSD => Kind::FSqrtS64,
        VROUNDPS | VROUNDPD | VROUNDSS | VROUNDSD => Kind::FRound,
        VCVTDQ2PS | VCVTTPS2DQ | VCVTPS2DQ | VCVTUDQ2PS | VCVTQQ2PD | VCVTUQQ2PD => Kind::FConvert,
        VCVTPS2PD | VCVTDQ2PD | VCVTUDQ2PD | VCVTSS2SD => Kind::FConvertWiden,
        VCVTPD2PS | VCVTTPD2DQ | VCVTSD2SS => Kind::FConvertNarrow,
        v if v == VCVTSI2SD || v == VCVTSI2SS || v == VCVTSI2SD.wide() || v == VCVTSI2SS.wide() => Kind::IntToFloat,
        v if v == VCVTTSD2SI || v == VCVTTSS2SI || v == VCVTTSD2SI.wide() || v == VCVTTSS2SI.wide() => Kind::FloatToInt,
        ANDN => Kind::Andn,
        PDEP | PEXT => Kind::Pdep,
        BZHI | BEXTR => Kind::Bzhi,
        SHLX | SHRX | SARX => Kind::ShiftX,
        _ => if narrow { Kind::VShuffle } else { Kind::VPermD },
    }
}

fn lea_kind(i: &MInst) -> Kind {
    let parts = (i.mbase != NO_OPND || i.msym == MSym::Slot) as u8 + (i.mindex != NO_OPND) as u8 + (i.disp != 0 || i.msym != MSym::None) as u8;
    match (parts, i.mscale) {
        (3, 1) => Kind::Lea,
        (3, _) => Kind::LeaS,
        (_, 1) => Kind::Lea2,
        _ => Kind::LeaS2,
    }
}

const FREE: u8 = 0;
const SERIAL: u32 = 24;

pub fn kind(i: &MInst) -> Option<Kind> {
    let wide = i.size == 8;
    Some(match i.op {
        Op::Copy => Kind::Move,
        Op::Movzx => if i.has(MInst::HAS_MEM) { return None } else { Kind::Extend },
        Op::SecondByte => Kind::Extend,
        Op::Movsx => Kind::SignExtend,
        Op::Lea => lea_kind(i),
        Op::Alu | Op::LockAlu | Op::LockAluImm if matches!(i.sub, 2 | 3) => Kind::Adc,
        Op::Alu | Op::MAlu | Op::Add | Op::Cmp | Op::MCmp | Op::Test | Op::Neg | Op::Not | Op::LockAlu | Op::Xadd | Op::RmwLoop | Op::CmpXchg => Kind::Alu,
        Op::Carry | Op::MAluImm | Op::AddImm | Op::CmpImm | Op::TestImm | Op::LockAluImm => Kind::AluImm,
        Op::Imul | Op::Crc32 => Kind::Mul,
        Op::Sha => Kind::VMul32,
        Op::ImulImm => Kind::MulImm,
        Op::Mul1 => Kind::MulWide,
        Op::Mulx => Kind::Mulx,
        Op::Div1 => match (i.sub == Un1::Idiv as u8, wide) {
            (false, false) => Kind::Div32,
            (false, true) => Kind::Div64,
            (true, false) => Kind::IDiv32,
            (true, true) => Kind::IDiv64,
        },
        Op::ShiftImm => if i.sub <= Shift::Rcr as u8 { Kind::Rotate } else { Kind::Shift },
        Op::ShiftCl => Kind::ShiftCl,
        Op::Rorx => Kind::Rotate,
        Op::Bswap => Kind::Bswap,
        Op::Popcnt => Kind::Popcnt,
        Op::Lzcnt => Kind::Lzcnt,
        Op::Tzcnt | Op::BitSearch => Kind::Tzcnt,
        Op::Bt | Op::BtImm => Kind::Bt,
        Op::Bls => Kind::Bls,
        Op::Setcc => Kind::Setcc,
        Op::Cmov => if matches!(i.sub & 14, 6) { Kind::CmovA } else { Kind::Cmov },
        Op::Fma => Kind::Fma,
        Op::VShift => match i.sub {
            s if s == VShift::BytesLeft as u8 || s == VShift::BytesRight as u8 => Kind::VByteShift,
            s if s == VShift::RotateD as u8 || s == VShift::RotateQ as u8 => Kind::VRotate,
            _ => Kind::VShiftImm,
        },
        Op::V2 | Op::V3 if i.has(MInst::HAS_MEM) && matches!(i.vop, VMOVDQU8 | VMOVDQU16 | VMOVDQU32 | VMOVDQU64 | VMOVSS | VMOVSD | VMOVUPS | VMOVD | VMOVQ_GPR | VBROADCASTSS | VBROADCASTSD | VBROADCASTF128 | VBROADCASTI128 | VMOVDDUP | VPBROADCASTD | VPBROADCASTQ) => return None,
        Op::VStore if i.ndefs == 0 && !i.has(MInst::HAS_IMM) => return None,
        Op::V2 | Op::V3 | Op::V4 | Op::VTernary | Op::VCmp | Op::Bmi3 | Op::BmiShift | Op::VStore => vector_kind(i.vop, i.size <= 16),
        Op::VCmov | Op::TwiceTheHalf => Kind::VMove,
        Op::Jcc | Op::TrapIf => Kind::Jcc,
        Op::Jmp => Kind::Jmp,
        _ => return None,
    })
}

pub fn reaches_high_registers(i: &MInst) -> bool {
    match i.op {
        Op::V3 if matches!(i.vop, VAESENC | VAESENCLAST | VAESDEC | VAESDECLAST | VPCLMULQDQ) => i.size == 64,
        Op::V2 | Op::V3 | Op::VStore | Op::VTernary | Op::VCmp => i.vop.is_mask_op() || i.vop.evex_form().is_some(),
        Op::V4 | Op::Sha | Op::Machine | Op::MachineOnStack => false,
        _ => true,
    }
}

pub fn width(i: &MInst) -> Width {
    Width::of_bytes(i.size as u32)
}
pub fn is_vector_access(i: &MInst) -> bool {
    matches!(i.op, Op::V2 | Op::V3 | Op::V4 | Op::Fma | Op::VStore | Op::VCmp)
}
pub fn cost(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    kind(i).map(|k| cpu.cost(k, width(i)))
}
pub fn load(i: &MInst, cpu: &Cpu) -> Option<(Cost, u32)> {
    let reads = i.has(MInst::HAS_MEM) && !matches!(i.op, Op::Lea | Op::Store | Op::StoreImm | Op::VStore | Op::Prefetch);
    reads.then(|| cpu.load(is_vector_access(i).then(|| width(i))))
}
pub fn store(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    match i.op {
        Op::Store | Op::StoreImm | Op::MAlu | Op::MAluImm | Op::LockAlu | Op::LockAluImm | Op::Xchg | Op::Xadd | Op::CmpXchg | Op::RmwLoop => Some(cpu.cost(Kind::Store, Width::B16)),
        Op::VStore if i.ndefs == 0 => Some(cpu.cost(Kind::VStore, width(i))),
        _ => None,
    }
}

pub fn latency(i: &MInst, cpu: &Cpu) -> u32 {
    let serial = matches!(i.op, Op::Syscall | Op::Privileged | Op::Call | Op::CallInd | Op::Xchg | Op::Xadd | Op::CmpXchg | Op::LockAlu | Op::LockAluImm | Op::RmwLoop | Op::Mfence | Op::Rdtsc | Op::SwitchStack | Op::RepMovs | Op::RepStos);
    let work = cost(i, cpu).map_or(FREE as u32, |c| c.latency as u32) + load(i, cpu).map_or(0, |l| l.1);
    work + if serial { SERIAL } else { 0 }
}

fn setter(i: &MInst) -> Option<FlagSetter> {
    match i.op {
        Op::Cmp | Op::CmpImm | Op::MCmp => Some(FlagSetter::Cmp),
        Op::Test | Op::TestImm => Some(FlagSetter::Test),
        Op::Add | Op::AddImm if i.has(MInst::FLAGS_USED) => Some(FlagSetter::Add),
        Op::Alu if i.sub == Alu::Add as u8 => Some(FlagSetter::Add),
        Op::Alu if i.sub == Alu::Sub as u8 => Some(FlagSetter::Sub),
        Op::Alu if i.sub == Alu::And as u8 => Some(FlagSetter::And),
        Op::Alu if i.sub == Alu::Or as u8 => Some(FlagSetter::Or),
        Op::Alu if i.sub == Alu::Xor as u8 => Some(FlagSetter::Xor),
        _ => None,
    }
}
pub fn fuses(first: &MInst, second: &MInst, cpu: &Cpu) -> bool {
    let plain = matches!(second.op, Op::Jcc | Op::TrapIf) && second.sub < 16 && second.sub & 14 != Cond::P as u8;
    plain && setter(first).is_some_and(|s| cpu.fuses(s)) && !(first.has(MInst::HAS_MEM) && first.has(MInst::HAS_IMM))
}
