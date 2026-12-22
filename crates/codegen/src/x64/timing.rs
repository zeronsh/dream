use crate::flow::Flow;
use crate::mir::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::pipeline::{Body, NO_CELL, cycles_per_iteration};
use dream_cpu::{Cost, Cpu, Feature, Features, FlagSetter, Kind, Width};
use dream_x64::asm::{Alu, Cond, Shift, Un1, VShift, Vop, vop::*};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LoopEstimate {
    pub block: u32,
    pub cycles: f64,
    pub instructions: u32,
}

pub const USED: Features = Features::V3.union(Features::of(&[Feature::Avx512f, Feature::Avx512dq, Feature::Avx512bw, Feature::Avx512vl, Feature::Vpopcntdq, Feature::Bitalg]));

pub fn feature(v: Vop) -> Option<Feature> {
    Some(match v {
        VPMULLQ => Feature::Avx512dq,
        VPSLLVW | VPSRLVW | VPSRAVW => Feature::Avx512bw,
        VPOPCNTD | VPOPCNTQ => Feature::Vpopcntdq,
        VPOPCNTB | VPOPCNTW => Feature::Bitalg,
        v if v.is_evex() => Feature::Avx512vl,
        _ => return None,
    })
}

fn vector_kind(v: Vop, narrow: bool) -> Kind {
    match v {
        VMOVSS | VMOVSD | VMOVUPS | VMOVD | VMOVQ_GPR => Kind::GprToV,
        VPAND | VPOR | VPXOR | VPANDN => Kind::VLogic,
        VANDPS | VANDNPS | VORPS | VXORPS => Kind::FLogic,
        VPADDB | VPADDW | VPADDD | VPADDQ | VPSUBB | VPSUBW | VPSUBD | VPSUBQ => Kind::VAdd,
        VPADDSB | VPADDSW | VPADDUSB | VPADDUSW | VPSUBSB | VPSUBSW | VPSUBUSB | VPSUBUSW => Kind::VAddSat,
        VPMINSB | VPMINSW | VPMINSD | VPMINUB | VPMINUW | VPMINUD | VPMAXSB | VPMAXSW | VPMAXSD | VPMAXUB | VPMAXUW | VPMAXUD => Kind::VMinMax,
        VPMINSQ | VPMINUQ | VPMAXSQ | VPMAXUQ => Kind::VMinMax,
        VPABSB | VPABSW | VPABSD | VPABSQ => Kind::VAbs,
        VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ | VPCMPGTB | VPCMPGTW | VPCMPGTD => Kind::VCmpEq,
        VPCMPGTQ => Kind::VCmpGt64,
        VPMULLW | VPMULHW | VPMULHUW => Kind::VMul16,
        VPMULLD => Kind::VMul32,
        VPMULLQ => Kind::VMul64,
        VPMULDQ | VPMULUDQ => Kind::VMulWide,
        VPMADDWD | VPMADDUBSW => Kind::VMadd,
        VPSADBW => Kind::VSad,
        VPSLLVD | VPSLLVQ | VPSRLVD | VPSRLVQ | VPSRAVD | VPSRAVQ => Kind::VShiftVar,
        VPSLLVW | VPSRLVW | VPSRAVW => Kind::VShiftVar16,
        VPROLVD | VPROLVQ | VPRORVD | VPRORVQ => Kind::VRotateVar,
        VPOPCNTD | VPOPCNTQ => Kind::VPopcnt,
        VPOPCNTB | VPOPCNTW => Kind::VPopcntB,
        VPTERNLOGD => Kind::VTernary,
        VPSHUFD | VPERMILPS | VPERMILPD | VMOVSHDUP | VMOVDDUP | VSHUFPS | VSHUFPD => Kind::VShuffle,
        VPSHUFB => Kind::VShufB,
        VPUNPCKLBW | VPUNPCKLWD | VPUNPCKLDQ | VPUNPCKLQDQ | VPUNPCKHBW | VPUNPCKHWD | VPUNPCKHDQ | VPUNPCKHQDQ | VUNPCKLPD | VINSERTPS => Kind::VUnpack,
        VPACKSSWB | VPACKUSWB | VPACKSSDW | VPACKUSDW => Kind::VPack,
        VPALIGNR => Kind::VAlign,
        VPERMQ | VPERMPD => Kind::VPermQ,
        VPERMD | VPERMPS => Kind::VPermD,
        VPERM2I128 | VPERM2F128 => Kind::VPerm2x128,
        VINSERTI128 | VINSERTF128 => Kind::VInsert128,
        VEXTRACTI128_ST | VEXTRACTF128_ST => Kind::VExtract128,
        VPBROADCASTB | VPBROADCASTW => Kind::VBroadcastB,
        VPBROADCASTD | VPBROADCASTQ | VBROADCASTSS | VBROADCASTSD => Kind::VBroadcast,
        VPBLENDD | VPBLENDW | VBLENDPS | VBLENDPD => Kind::VBlendImm,
        VPBLENDVB | VBLENDVPS | VBLENDVPD => Kind::VBlendVar,
        VPMOVSXBW | VPMOVSXBD | VPMOVSXBQ | VPMOVSXWD | VPMOVSXWQ | VPMOVSXDQ | VPMOVZXBW | VPMOVZXBD | VPMOVZXBQ | VPMOVZXWD | VPMOVZXWQ | VPMOVZXDQ => Kind::VExtend,
        VPMOVMSKB | VMOVMSKPS | VMOVMSKPD => Kind::VMoveMask,
        VMOVD_ST | VMOVQ_GPR_ST => Kind::VToGpr,
        VPEXTRB_ST | VPEXTRW_ST | VPEXTRD_ST | VPEXTRQ_ST => Kind::VExtractLane,
        VPINSRB | VPINSRW | VPINSRD | VPINSRQ => Kind::VInsertLane,
        VADDPS | VADDPD | VADDSS | VADDSD | VSUBPS | VSUBPD | VSUBSS | VSUBSD => Kind::FAdd,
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
        VCVTDQ2PS | VCVTTPS2DQ | VCVTPS2DQ => Kind::FConvert,
        VCVTPS2PD | VCVTDQ2PD | VCVTSS2SD => Kind::FConvertWiden,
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
        Op::Movsx => Kind::SignExtend,
        Op::Lea => lea_kind(i),
        Op::Alu | Op::LockAlu | Op::LockAluImm if matches!(i.sub, 2 | 3) => Kind::Adc,
        Op::Alu | Op::MAlu | Op::Add | Op::Cmp | Op::MCmp | Op::Test | Op::Neg | Op::Not | Op::LockAlu | Op::Xadd | Op::RmwLoop | Op::CmpXchg => Kind::Alu,
        Op::MAluImm | Op::AddImm | Op::CmpImm | Op::TestImm | Op::LockAluImm => Kind::AluImm,
        Op::Imul => Kind::Mul,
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
        Op::Tzcnt => Kind::Tzcnt,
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
        Op::V2 | Op::V3 if i.has(MInst::HAS_MEM) && matches!(i.vop, VMOVSS | VMOVSD | VMOVUPS | VMOVD | VMOVQ_GPR | VBROADCASTSS | VBROADCASTSD | VMOVDDUP | VPBROADCASTD | VPBROADCASTQ) => return None,
        Op::VStore if i.ndefs == 0 && !i.has(MInst::HAS_IMM) => return None,
        Op::V2 | Op::V3 | Op::V4 | Op::VTernary | Op::VCmp | Op::Bmi3 | Op::BmiShift | Op::VStore => vector_kind(i.vop, i.size <= 16),
        Op::VCmov => Kind::VMove,
        Op::Jcc | Op::TrapIf => Kind::Jcc,
        Op::Jmp => Kind::Jmp,
        _ => return None,
    })
}

pub fn width(i: &MInst) -> Width {
    Width::of_bytes(i.size as u32)
}
fn is_vector_access(i: &MInst) -> bool {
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
    let serial = matches!(i.op, Op::Syscall | Op::Call | Op::CallInd | Op::Xchg | Op::Xadd | Op::CmpXchg | Op::LockAlu | Op::LockAluImm | Op::RmwLoop | Op::Mfence | Op::Rdtsc | Op::SwitchStack | Op::RepMovs | Op::RepStos);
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

pub struct Timer<'a> {
    pub f: &'a MFunc,
    pub cpu: &'a Cpu,
    names: Vec<u32>,
    used: Vec<VReg>,
}

impl<'a> Timer<'a> {
    pub fn new(f: &'a MFunc, cpu: &'a Cpu) -> Timer<'a> {
        Timer { f, cpu, names: vec![], used: vec![] }
    }
    fn name(&mut self, v: VReg) -> u32 {
        if self.names.is_empty() {
            self.names = vec![0; self.f.vregs.len()];
        }
        let n = &mut self.names[v.0 as usize];
        if *n == 0 {
            self.used.push(v);
            *n = self.used.len() as u32;
        }
        *n
    }

    pub fn body(&mut self, insts: &[MInst], carried: &[(VReg, VReg)]) -> Body {
        const FLAGS: u32 = 0;
        let mut b = Body::default();
        let defined: FxHashSet<VReg> = insts.iter().flat_map(|i| &self.f.opnds(i)[..i.ndefs as usize]).map(|o| o.v).chain(carried.iter().map(|c| c.0)).collect();
        let mut last: FxHashMap<VReg, usize> = FxHashMap::default();
        for (n, i) in insts.iter().enumerate() {
            let ops = self.f.opnds(i);
            for o in &ops[..i.ndefs as usize] {
                last.insert(o.v, n);
            }
            for o in &ops[i.ndefs as usize..] {
                last.insert(o.v, n);
            }
        }
        let ends = |v: VReg, at: usize| last.get(&v) == Some(&at) && !self.f.vregs[v].is_remat() && !carried.iter().any(|c| c.1 == v) && defined.contains(&v);
        let copied: Vec<bool> = insts
            .iter()
            .enumerate()
            .map(|(n, i)| {
                let ops = self.f.opnds(i);
                let nd = i.ndefs as usize;
                nd > 0 && ops[0].con == Con::Tied && !(0..i.nuses as usize).any(|k| ops[0].arg >> k & 1 != 0 && ends(ops[nd + k].v, n))
            })
            .collect();
        let mut cells: Vec<(VReg, VReg, i32, u8, u32, MSym)> = vec![];
        for (n, i) in insts.iter().enumerate() {
            let ops = self.f.opnds(i);
            let nd = i.ndefs as usize;
            let (mut address, mut reads, mut writes) = (vec![], vec![], vec![]);
            for (k, o) in ops.iter().enumerate() {
                let remat = self.f.vregs[o.v].is_remat();
                if k < nd {
                    writes.push(self.name(o.v));
                } else if !remat {
                    let name = self.name(o.v);
                    if k == i.mbase as usize || k == i.mindex as usize { address.push(name) } else { reads.push(name) }
                }
            }
            if i.reads_eflags() {
                reads.push(FLAGS);
            }
            if i.writes_eflags() {
                writes.push(FLAGS);
            }
            let fused = n > 0 && fuses(&insts[n - 1], i, self.cpu);
            let leads = insts.get(n + 1).is_some_and(|next| fuses(i, next, self.cpu));
            let (execute, load, store) = (cost(i, self.cpu), load(i, self.cpu), store(i, self.cpu));
            let indexed = i.mindex != NO_OPND && self.cpu.unlaminates_indexed && load.is_some() && execute.is_some_and(|c| !c.uses().is_empty());
            let own = execute.map_or(1, |c| c.slots as u32);
            let memory = if store.is_some() && load.is_some() { self.cpu.rmw_slots } else { indexed as u32 };
            let slots = if fused { 0 } else { own.max(1) + memory + copied[n] as u32 };
            let execute = if leads { execute.map(|c| self.cpu.cost(Kind::Move, Width::B16).delayed(c.latency)) } else { execute };
            b.push(execute, load, store, slots, &address, &reads, &writes);
            b.ops.last_mut().unwrap().vector = ops.iter().any(|o| self.f.class(o.v) == Class::Vec);
            if i.has(MInst::HAS_MEM) && i.op != Op::Lea {
                let place = |k: u8| if k == NO_OPND { VReg::NONE } else { ops[k as usize].v };
                let key = (place(i.mbase), place(i.mindex), i.disp, i.mscale, i.mtarget, i.msym);
                let cell = cells.iter().position(|c| *c == key).unwrap_or_else(|| {
                    cells.push(key);
                    cells.len() - 1
                });
                let op = b.ops.last_mut().unwrap();
                op.cell = cell as u32;
                op.forward = self.cpu.store_forward[is_vector_access(i) as usize];
            }
        }
        for (cell, key) in cells.iter().enumerate() {
            let moves = [key.0, key.1].iter().any(|v| carried.iter().any(|c| c.0 == *v) || insts.iter().any(|i| self.f.opnds(i)[..i.ndefs as usize].iter().any(|o| o.v == *v)));
            if moves {
                b.ops.iter_mut().filter(|o| o.cell == cell as u32).for_each(|o| o.cell = NO_CELL);
            }
        }
        b.cells = cells.len() as u32;
        b.carried = carried.iter().filter(|c| !self.f.vregs[c.1].is_remat()).map(|c| (self.name(c.0), self.name(c.1))).collect();
        b.names = self.used.len() as u32 + 1;
        self.used.drain(..).for_each(|v| self.names[v.0 as usize] = 0);
        b
    }

    pub fn loop_body(&mut self, block: MBlock) -> Option<Vec<(VReg, VReg)>> {
        let d = &self.f.blocks[block];
        let back = self.f.succs[d.succs].iter().find(|s| s.block == block)?;
        Some(self.f.regs[d.params].iter().copied().zip(self.f.regs[back.args].iter().copied()).collect())
    }
}

pub fn estimate(f: &MFunc, fl: &Flow, cpu: &Cpu) -> Vec<LoopEstimate> {
    let mut t = Timer::new(f, cpu);
    let mut out = vec![];
    for l in &fl.loops {
        if l.start != l.end {
            continue;
        }
        let Some(carried) = t.loop_body(MBlock(l.start)) else { continue };
        let insts = &f.insts[f.blocks[MBlock(l.start)].insts.start as usize..f.blocks[MBlock(l.start)].insts.end as usize];
        let body = t.body(insts, &carried);
        out.push(LoopEstimate { block: l.start, cycles: cycles_per_iteration(cpu, &body), instructions: insts.len() as u32 });
    }
    out
}
