use super::plan::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::{Arch, Cpu, Feature, Kind, Pressure, Width};
use dream_ir::*;

const WHOLE: u32 = 32;
pub(super) const FEW_TURNS: u64 = 64;
const ENTERING: f64 = 3.0;
const LOOP_OVERHEAD: f64 = 0.6;
const MASK_OVERHEAD: f64 = 2.0;
const MUCH_LEFT: u32 = 32;
const SHORT_BODY: usize = 24;
const AS_GOOD: f64 = 1.001;
const INDICES_IN_REGISTERS: f64 = 10.0;

pub(super) struct Work<'a> {
    cpu: &'a Cpu,
    width: Width,
    total: Pressure,
}
impl<'a> Work<'a> {
    pub(super) fn new(cpu: &'a Cpu, bytes: u32) -> Work<'a> {
        Work { cpu, width: Width::of_bytes(bytes), total: Pressure::default() }
    }
    fn scalar(&mut self, k: Kind, times: f64) {
        self.total.add(&self.cpu.cost(k, Width::B16), times);
    }
    fn vector(&mut self, k: Kind, times: f64) {
        let k = if has_masks(self.cpu) { at_width(k, self.width) } else { k };
        self.total.add(&self.cpu.cost(k, self.width), times);
    }
    fn between_halves(&mut self, k: Kind, times: f64) {
        if self.has(k) {
            self.vector(k, times);
        }
    }
    fn alu(&mut self, times: f64) {
        self.vector(Kind::VAdd, times);
    }
    fn shuffle(&mut self, times: f64) {
        self.vector(Kind::VShufB, times);
    }
    fn has(&self, k: Kind) -> bool {
        self.cpu.supports(k, self.width)
    }
    fn split(&self, vf: u32, bytes: u32) -> f64 {
        ((vf * bytes) as f64 / self.width.bytes() as f64).max(1.0)
    }
    pub(super) fn cycles(&self) -> f64 {
        self.total.cycles(self.cpu)
    }
    fn slots(&self) -> f64 {
        self.total.slots
    }
}

pub(super) fn folds_masks(f: &Function, r: &Red) -> bool {
    let mask = |x: Value| matches!(f.def_inst(x), Some(Inst::Cast(CastOp::Sext, _, c)) if f.ty(c) == Type::B1);
    matches!(r.op, RedOp::Or | RedOp::And) && r.chain.len() == r.terms.len() + 1 && r.terms.iter().all(|(t, _)| mask(*t))
}

pub fn widths_of(cpu: &Cpu) -> impl Iterator<Item = u32> {
    let widest = cpu.vector_bytes();
    let grouped = if groups_registers(cpu) { WHOLE } else { 0 };
    [cpu.vector_width().bytes(), grouped, 64].into_iter().filter(move |w| (1..=widest).contains(w))
}

pub(super) const MOST_GROUPED: u32 = 64;

pub fn groups_registers(cpu: &Cpu) -> bool {
    cpu.arch == Arch::Rv64 && cpu.has_vectors()
}

pub fn halves_are_free(cpu: &Cpu) -> bool {
    let turns = |w: Width| {
        let mut one = Pressure::default();
        one.add(&cpu.cost(Kind::VAdd, w), 1.0);
        one.cycles(cpu)
    };
    cpu.arch == Arch::X64 && cpu.supports(Kind::VAdd, Width::B64) && turns(Width::B64) >= 2.0 * turns(Width::B32)
}

pub fn has_masks(cpu: &Cpu) -> bool {
    cpu.supports(Kind::KLogic, Width::B32)
}

pub fn loads_some_lanes(cpu: &Cpu) -> bool {
    cpu.arch == Arch::X64 && !has_masks(cpu) && cpu.features.has(dream_cpu::Feature::Avx2)
}

pub fn is_before_avx(cpu: &Cpu) -> bool {
    cpu.arch == Arch::X64 && !cpu.has_avx()
}

pub fn fuses_sums(cpu: &Cpu) -> bool {
    cpu.supports(Kind::Fma, Width::B16)
}

pub fn fused_sum(cpu: &Cpu) -> Kind {
    if fuses_sums(cpu) { Kind::Fma } else { Kind::FDivS64 }
}

pub fn converts_long(cpu: &Cpu) -> bool {
    has_masks(cpu) || matches!(cpu.arch, Arch::A64 | Arch::Rv64)
}

pub fn supported(f: &Function, op: &Inst) -> bool {
    let ty = |v: Value| f.ty(v);
    match *op {
        Inst::Bin(o, a, _) => {
            let t = ty(a);
            if t == Type::B1 {
                return matches!(o, BinOp::And | BinOp::Or | BinOp::Xor);
            }
            match o {
                BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => super::divide::supported(f, *op),
                BinOp::SMulHi | BinOp::UMulHi => t == Type::I16,
                _ => true,
            }
        }
        Inst::Ck(_, a, _) => ty(a) != Type::B1,
        Inst::Un(o, a) => {
            if ty(a) == Type::B1 {
                return o == UnOp::Not;
            }
            o != UnOp::MoveMask
        }
        Inst::Cmp(cc, a, _) => (ty(a).is_int() && ty(a) != Type::B1) || ty(a) == Type::B1 && matches!(cc, Cc::Eq | Cc::Ne),
        Inst::Fcmp(..) | Inst::Select(..) | Inst::Fma(..) => true,
        Inst::Cast(o, to, a) => {
            let from = ty(a);
            match o {
                CastOp::Zext | CastOp::Sext => !to.is_ptr(),
                CastOp::Trunc => true,
                CastOp::SiToFp | CastOp::UiToFp => from != Type::B1 && (from.scalar_bits() <= 32 || to == Type::F64),
                CastOp::FpToSi => matches!(to, Type::I8 | Type::I16 | Type::I32),
                CastOp::FpToUi => matches!(to, Type::I8 | Type::I16) || to == Type::I32 && from == Type::F32,
                CastOp::FpExt | CastOp::FpTrunc => true,
                CastOp::Bitcast => true,
                _ => false,
            }
        }
        _ => false,
    }
}

fn neon_op(r: &mut Work, f: &Function, op: &Inst, ty: Type, vf: u32) -> bool {
    let n = r.split(vf, ty.scalar_bytes());
    let sb = ty.scalar_bytes();
    let steps = |few: u32, many: u32| (0..(many / few).trailing_zeros()).map(|k| r.split(vf, few << (k + 1))).sum::<f64>();
    match *op {
        Inst::Bin(BinOp::Mul, a, _) if sb < 8 && f.ty(a) != Type::B1 => r.vector(Kind::VMul16, n),
        Inst::Bin(BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax, a, _) if sb == 8 && f.ty(a) != Type::B1 => r.alu(2.0 * n),
        Inst::Bin(BinOp::Shl, _, _) => r.alu(n),
        Inst::Bin(BinOp::LShr | BinOp::AShr, _, k) => r.alu(if f.as_iconst(k).is_some() { n } else { 2.0 * n }),
        Inst::Bin(BinOp::SAddSat | BinOp::SSubSat | BinOp::UAddSat | BinOp::USubSat, ..) => r.vector(Kind::VAddSat, n),
        Inst::Un(UnOp::Popcnt, _) => r.alu(n * (1 + sb.trailing_zeros()) as f64),
        Inst::Un(UnOp::Bitrev, _) => r.alu(if sb == 1 { n } else { 2.0 * n }),
        Inst::Un(UnOp::Clz, _) if sb < 8 => r.alu(n),
        Inst::Un(UnOp::Ctz, _) if sb < 8 => r.alu(3.0 * n),
        Inst::Un(UnOp::Abs, _) => r.vector(Kind::VAbs, n),
        Inst::Cmp(_, a, _) => r.alu(r.split(vf, f.ty(a).scalar_bytes())),
        Inst::Cast(CastOp::Zext | CastOp::Sext, to, a) if f.ty(a) != Type::B1 && f.ty(a).scalar_bytes() < to.scalar_bytes() => {
            let n = steps(f.ty(a).scalar_bytes(), to.scalar_bytes());
            r.vector(Kind::VExtend, n);
        }
        Inst::Cast(CastOp::Trunc, to, a) if to != Type::B1 && to.scalar_bytes() < f.ty(a).scalar_bytes() => {
            let n = steps(to.scalar_bytes(), f.ty(a).scalar_bytes()) / 2.0;
            r.shuffle(n.max(1.0));
        }
        _ => return false,
    }
    true
}

fn rvv_op(r: &mut Work, f: &Function, op: &Inst, ty: Type, vf: u32) -> bool {
    let n = r.split(vf, ty.scalar_bytes());
    match *op {
        Inst::Bin(_, a, _) if f.ty(a) == Type::B1 => r.alu(n),
        Inst::Bin(o, a, b) => match o {
            _ if o.is_float() => return false,
            BinOp::Mul => r.vector(Kind::VMul64, n),
            BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => {
                r.vector(Kind::VMul64, 2.0 * n);
                r.alu(3.0 * n);
            }
            BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::Rotl | BinOp::Rotr => r.alu(if f.as_iconst(a).or(f.as_iconst(b)).is_some() { n } else { 1.5 * n }),
            _ => r.alu(n),
        },
        Inst::Un(UnOp::FSqrt | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, _) => return false,
        Inst::Un(UnOp::Abs, _) => r.alu(2.0 * n),
        Inst::Un(..) => r.alu(n),
        Inst::Cmp(_, a, _) => r.alu(r.split(vf, f.ty(a).scalar_bytes())),
        Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) if f.ty(a) != Type::B1 => r.vector(Kind::VExtend, n),
        Inst::Cast(CastOp::Trunc, to, a) if to != Type::B1 && to.scalar_bytes() < f.ty(a).scalar_bytes() => {
            let steps = (f.ty(a).scalar_bytes() / to.scalar_bytes()).trailing_zeros();
            r.vector(Kind::VTrunc, (0..steps).map(|k| r.split(vf, to.scalar_bytes() << (k + 1)) * if vf * (to.scalar_bytes() << (k + 1)) > r.width.bytes() { 1.0 } else { 0.5 }).sum::<f64>().max(1.0));
        }
        _ => return false,
    }
    true
}

fn at_width(k: Kind, w: Width) -> Kind {
    match k {
        _ if w == Width::B16 => k,
        Kind::VBlendVar => Kind::VBlendMask,
        Kind::VCmpEq | Kind::VCmpGt64 => Kind::VCmpMask,
        Kind::FCmp => Kind::FCmpMask,
        k => k,
    }
}

fn vector_op(r: &mut Work, f: &Function, op: &Inst, ty: Type, vf: u32) {
    let known = match r.cpu.arch {
        Arch::A64 => neon_op(r, f, op, ty, vf),
        Arch::Rv64 => rvv_op(r, f, op, ty, vf),
        _ => false,
    };
    if known {
        return;
    }
    let n = r.split(vf, ty.scalar_bytes());
    let sb = ty.scalar_bytes();
    let wide_integers = r.has(Kind::VTernary);
    match *op {
        Inst::Bin(_, a, _) if f.ty(a) == Type::B1 => r.vector(Kind::VLogic, n.max(r.split(vf, 4))),
        Inst::Bin(o, a, b) => {
            let known = f.as_iconst(b).is_some() || f.as_iconst(a).is_some();
            match o {
                BinOp::Mul => match sb {
                    1 => {
                        r.vector(Kind::VMul16, 2.0 * n);
                        r.vector(Kind::VLogic, 3.0 * n);
                        r.vector(Kind::VShiftImm, n);
                    }
                    2 => r.vector(Kind::VMul16, n),
                    4 => r.vector(Kind::VMul32, n),
                    _ if r.has(Kind::VMul64) => r.vector(Kind::VMul64, n),
                    _ => {
                        r.vector(Kind::VMulWide, 3.0 * n);
                        r.vector(Kind::VShiftImm, 3.0 * n);
                        r.alu(2.0 * n);
                    }
                },
                BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax if sb == 8 && !wide_integers => {
                    r.vector(Kind::VCmpGt64, n);
                    r.vector(Kind::VBlendVar, n);
                    if matches!(o, BinOp::UMin | BinOp::UMax) {
                        r.vector(Kind::VLogic, 2.0 * n);
                    }
                }
                BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax => r.vector(Kind::VMinMax, n),
                BinOp::Shl | BinOp::LShr | BinOp::AShr => {
                    let direct = o != BinOp::AShr || sb < 8 || wide_integers;
                    if known && sb >= 2 {
                        r.vector(Kind::VShiftImm, n);
                        r.alu(if direct { 0.0 } else { 2.0 * n });
                    } else if sb >= 4 {
                        r.vector(Kind::VShiftVar, if direct { n } else { 2.0 * n });
                        r.vector(Kind::VLogic, if direct { n } else { 3.0 * n });
                    } else if sb == 2 && r.has(Kind::VShiftVar16) {
                        r.vector(Kind::VShiftVar16, n);
                        r.vector(Kind::VLogic, n);
                    } else {
                        r.vector(Kind::VShiftImm, n);
                        r.alu(5.0 * n);
                    }
                }
                BinOp::Rotl | BinOp::Rotr if sb >= 4 && wide_integers => r.vector(Kind::VRotate, n),
                BinOp::Rotl | BinOp::Rotr => {
                    r.vector(Kind::VShiftImm, 2.0 * n);
                    r.vector(Kind::VLogic, n);
                }
                BinOp::FAdd | BinOp::FSub => r.vector(Kind::FAdd, n),
                BinOp::FMul => r.vector(Kind::FMul, n),
                BinOp::FMin | BinOp::FMax => r.vector(Kind::FMinMax, n),
                BinOp::FDiv => r.vector(if sb == 8 { Kind::FDiv64 } else { Kind::FDiv32 }, n),
                BinOp::FCopysign => r.vector(Kind::FLogic, 3.0 * n),
                BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot => r.vector(Kind::VLogic, n),
                BinOp::SAddSat | BinOp::SSubSat | BinOp::UAddSat | BinOp::USubSat if sb <= 2 => r.vector(Kind::VAddSat, n),
                BinOp::UAddSat | BinOp::USubSat => r.alu(if sb == 8 && !wide_integers { 6.0 } else { 4.0 } * n),
                BinOp::SAddSat | BinOp::SSubSat => r.alu(8.0 * n),
                BinOp::SMulHi | BinOp::UMulHi => r.vector(Kind::VMul16, n),
                BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => {
                    if sb == 4 {
                        r.vector(Kind::VMulWide, 2.0 * n);
                    } else {
                        r.vector(Kind::VMul16, n);
                    }
                    r.alu(6.0 * n);
                }
                _ => r.alu(n),
            }
        }
        Inst::Ck(o, a, b) if o.wrapping() == BinOp::Mul => {
            vector_op(r, f, &Inst::Bin(BinOp::Mul, a, b), ty, vf);
            if sb < 8 && [a, b].iter().all(|x| f.as_iconst(*x).is_none()) {
                r.vector(if sb == 4 { Kind::VMulWide } else { Kind::VMul16 }, 2.0 * n);
                r.shuffle(n);
            }
            r.alu(4.0 * n);
        }
        Inst::Ck(o, ..) => r.alu(if signed_ck(o) { 5.0 } else { 3.0 } * n),
        Inst::Un(o, x) => match o {
            UnOp::FSqrt => r.vector(if sb == 8 { Kind::FSqrt64 } else { Kind::FSqrt32 }, n),
            UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound => r.vector(Kind::FRound, n),
            UnOp::Popcnt if r.has(if sb >= 4 { Kind::VPopcnt } else { Kind::VPopcntB }) => r.vector(if sb >= 4 { Kind::VPopcnt } else { Kind::VPopcntB }, n),
            UnOp::Popcnt => {
                r.shuffle(2.0 * n);
                r.alu(6.0 * n);
            }
            UnOp::Bitrev if r.cpu.features.has(Feature::Gfni) => {
                r.shuffle(n);
                r.vector(Kind::VMul16, n);
            }
            UnOp::Bitrev => {
                r.shuffle(3.0 * n);
                r.alu(4.0 * n);
            }
            UnOp::Clz if sb >= 4 && r.width == Width::B64 && r.cpu.features.has(Feature::Avx512cd) => r.vector(Kind::VLzcnt, n),
            UnOp::Ctz | UnOp::Clz => {
                if o == UnOp::Clz {
                    vector_op(r, f, &Inst::Un(UnOp::Bitrev, x), ty, vf);
                }
                vector_op(r, f, &Inst::Un(UnOp::Popcnt, x), ty, vf);
                r.alu(2.0 * n);
            }
            UnOp::Abs if sb == 8 && !wide_integers => r.alu(3.0 * n),
            UnOp::Abs => r.vector(Kind::VAbs, n),
            _ => r.alu(n),
        },
        Inst::Cmp(cc, a, _) => {
            let b = f.ty(a).scalar_bytes();
            let n = r.split(vf, b);
            let unsigned = matches!(cc, Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge) && b >= 4;
            r.vector(if b == 8 { Kind::VCmpGt64 } else { Kind::VCmpEq }, n);
            r.alu(if unsigned { 2.0 * n } else { 0.0 });
        }
        Inst::Fcmp(_, a, _) => r.vector(Kind::FCmp, r.split(vf, f.ty(a).scalar_bytes())),
        Inst::Select(..) => r.vector(Kind::VBlendVar, n),
        Inst::Fma(..) => r.vector(Kind::Fma, n),
        Inst::Cast(o, to, a) => {
            let from = f.ty(a);
            let (s, t) = (from.scalar_bytes(), to.scalar_bytes());
            let wide = r.split(vf, s.max(t));
            match o {
                CastOp::Zext if from == Type::B1 => r.alu(n),
                CastOp::Zext | CastOp::Sext => {
                    r.vector(Kind::VExtend, n);
                    r.between_halves(Kind::VExtract128, 0.5 * n);
                }
                CastOp::Trunc => {
                    r.shuffle(r.split(vf, s));
                    r.between_halves(Kind::VPermQ, r.split(vf, s));
                }
                CastOp::Bitcast => {}
                CastOp::FpExt => r.vector(Kind::FConvertWiden, wide),
                CastOp::FpTrunc => r.vector(Kind::FConvertNarrow, wide),
                CastOp::SiToFp | CastOp::UiToFp if s == 8 && !wide_integers && !converts_long(r.cpu) => {
                    r.alu(4.0 * wide);
                    r.vector(Kind::FAdd, 2.0 * wide);
                }
                CastOp::SiToFp if t == 8 => r.vector(Kind::FConvertWiden, wide),
                CastOp::FpToSi | CastOp::FpToUi if t < 4 => {
                    r.vector(Kind::FConvert, wide);
                    r.alu(2.0 * wide);
                    r.shuffle(wide);
                }
                CastOp::FpToUi => {
                    r.vector(Kind::FConvert, wide);
                    r.alu(6.0 * wide);
                }
                _ => r.vector(Kind::FConvert, wide),
            }
        }
        _ => r.alu(n),
    }
}

fn scalar_op(r: &mut Work, f: &Function, op: &Inst, w: f64) {
    let wide = |v: Value| f.ty(v).scalar_bytes() == 8;
    match *op {
        Inst::Load(..) => r.scalar(Kind::Load, w),
        Inst::Store(..) => r.scalar(Kind::Store, w),
        Inst::Bin(BinOp::FDiv, a, _) => r.scalar(if wide(a) { Kind::FDivS64 } else { Kind::FDivS32 }, w),
        Inst::Bin(BinOp::FMul, ..) => r.scalar(Kind::FMul, w),
        Inst::Bin(BinOp::FMin | BinOp::FMax, ..) => r.scalar(Kind::FMinMax, w),
        Inst::Bin(o, ..) if o.is_float() => r.scalar(Kind::FAdd, w),
        Inst::Fma(..) => r.scalar(fused_sum(r.cpu), w),
        Inst::Fcmp(..) => r.scalar(Kind::FComi, w),
        Inst::Un(UnOp::FSqrt, a) => r.scalar(if wide(a) { Kind::FSqrtS64 } else { Kind::FSqrt32 }, w),
        Inst::Un(UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, _) => r.scalar(Kind::FRound, w),
        Inst::Un(UnOp::Popcnt, _) => r.scalar(Kind::Popcnt, w),
        Inst::Bin(BinOp::Mul, ..) => r.scalar(Kind::Mul, w),
        Inst::Bin(o, a, b) if o.is_div() => {
            if f.as_iconst(b).is_some() {
                r.scalar(Kind::Mul, w);
                r.scalar(Kind::Alu, 2.0 * w);
            } else {
                r.scalar(if wide(a) { Kind::Div64 } else { Kind::Div32 }, w);
            }
        }
        Inst::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::Rotl | BinOp::Rotr, _, n) => r.scalar(if f.as_iconst(n).is_some() { Kind::Shift } else { Kind::ShiftX }, w),
        Inst::Ck(..) => {
            r.scalar(Kind::Alu, w);
            r.scalar(Kind::Jcc, 0.5 * w);
        }
        Inst::Check(..) => r.scalar(Kind::Jcc, w),
        Inst::Iconst(..) | Inst::Fconst(..) | Inst::Addr { .. } | Inst::Assume(_) | Inst::Valid(..) | Inst::Nop | Inst::Vconst(..) => {}
        Inst::Cast(CastOp::Zext | CastOp::Trunc, ..) => r.scalar(Kind::Extend, 0.5 * w),
        Inst::Cast(CastOp::SiToFp, ..) => r.scalar(Kind::IntToFloat, w),
        Inst::Cast(CastOp::UiToFp, _, a) if wide(a) && is_before_avx(r.cpu) => {
            r.scalar(Kind::IntToFloat, w);
            r.scalar(Kind::VShufB, 2.0 * w);
            r.scalar(Kind::FAdd, 2.0 * w);
        }
        Inst::Cast(CastOp::FpExt | CastOp::FpTrunc, ..) => r.scalar(Kind::FConvert, w),
        Inst::Select(..) => r.scalar(Kind::Cmov, w),
        _ => r.scalar(Kind::Alu, w),
    }
}

fn widths(f: &Function, p: &Plan) -> (u32, u32) {
    let mut small = 8;
    let mut big = 1;
    let mut note = |t: Type| {
        small = small.min(t.scalar_bytes());
        big = big.max(t.scalar_bytes());
    };
    for &v in &p.need {
        if f.ty(v) != Type::B1 {
            note(p.slim.get(&v).map_or(f.ty(v), |s| s.lane));
        }
    }
    for m in p.mem.values() {
        if m.store.is_some() || p.need.contains(&f.insts[m.inst].first) {
            note(m.ty);
        }
    }
    for s in &p.sums {
        note(f.ty(s.param));
    }
    for r in &p.reds {
        if r.count.is_none() {
            note(f.ty(r.param));
        }
    }
    if big < small { (8, 8) } else { (small, big) }
}

pub fn epilogue(cpu: &Cpu, f: &Function, p: &Plan, entered_often: bool, again: bool) -> Option<u32> {
    let grouped = groups_registers(cpu) && p.vector > WHOLE;
    if p.masked.is_some() {
        return None;
    }
    let (small, big) = widths(f, p);
    if p.may_be_masked() {
        return (p.trip.known.is_none_or(|k| !k.is_multiple_of(p.vf as u64))).then(|| p.vf.min(p.vector / big));
    }
    let whole = if grouped { WHOLE } else { p.vector.max(WHOLE) };
    let vf = if small == 1 { whole / 2 } else { whole / big.max(small) };
    let short = p.blocks.iter().map(|&b| f.blocks[b].insts.len()).sum::<usize>() <= SHORT_BODY;
    let much_is_left = entered_often && short && p.vf * (1 + again as u32) >= MUCH_LEFT;
    let simple = (p.conflicts.is_empty() || much_is_left) && p.start_checks.is_empty() && !p.leave_one | (p.gap && p.latch_exit.is_some() && p.limits.is_empty());
    let left = p.trip.known.map_or(u64::MAX, |k| p.left_of(k) - p.leave_one as u64);
    let vf = if again { if whole > WHOLE && much_is_left && !p.conflicts.is_empty() { vf / 2 } else { return None } } else { vf };
    (simple && vf >= 4 && p.vf >= 2 * vf && left >= vf as u64).then_some(vf)
}

const SEARCHED: u64 = 4;
const LONG_BODY: f64 = 64.0;
const WORTH_A_COPY: f64 = 0.93;
const MOST_FOR_A_SUM: f64 = 4.0;
const MOST_FOR_A_CHECKED_SUM: f64 = 6.0;
const SHORT_SEARCH: u64 = 32;

pub fn choose(pl: &mut Planner, p: &Plan, max_vf: u32) -> Option<(f64, u32, u32)> {
    let f = pl.function();
    let cpu = pl.cpu;
    let mut scalar = Work::new(cpu, cpu.vector_width().bytes());
    let mut branches = 0.0;
    for &b in &p.blocks {
        let w = if pl.unconditional(p, b) { 1.0 } else { 0.5 };
        for &i in &f.blocks[b].insts {
            scalar_op(&mut scalar, f, &f.insts[i].op, w);
        }
        if let Term::Br { then, els, .. } = f.blocks[b].term {
            scalar.scalar(Kind::Alu, 0.5 * w);
            let inner = [then, els].iter().all(|t| pl.s.n.loops.contains(p.l, t.block));
            if inner && b != p.shape.latch {
                branches += 1.5 * w;
            }
        }
    }
    let chain = p.reds.iter().map(|r| if r.bits.is_some_and(|b| b.shifts()) { 2 } else { r.terms.len() });
    let chain = chain.chain(p.scans.values().map(|s| s.steps.len())).max().unwrap_or(0) as f64;
    let scalar_cycles = scalar.cycles().max(chain * cpu.latency(Kind::Alu, Width::B16) as f64).max(added_in_order(cpu, p)).max(1.0) + branches;
    let (small, big) = widths(f, p);
    let one_by_one = !p.counted.is_empty();
    let filled = if one_by_one { big } else { small };
    let ends = p.shape.exits.iter().filter_map(|e| pl.s.most_turns(p.l, e.0, FEW_TURNS)).min();
    let most = pl.most_turns(&p.trip).min(pl.s.most_turns_in_a_slot(p.l).unwrap_or(u64::MAX)).min(ends.unwrap_or(u64::MAX));
    let before_avx = is_before_avx(cpu);
    let search = p.trip.known.is_none() && pl.searches(p);
    if search && most <= SHORT_SEARCH {
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
            eprintln!("not vectorized: a search of at most {most} turns");
        }
        return None;
    }
    let few = if search { SEARCHED } else { 1 };
    let mut best: Option<(f64, u32, u32)> = None;
    let mut slots_of_best = f64::MAX;
    for (bytes, vf) in widths_of(cpu).flat_map(|w| (1..9).map(move |k| (w, 1 << k))) {
        let whole = if p.reds.is_empty() { bytes } else { bytes.max(WHOLE) };
        let top = (4 * whole / small).min(8 * whole / big).min(max_vf);
        if groups_registers(cpu) && (vf * big > bytes || vf * big < bytes && bytes > cpu.vector_width().bytes()) {
            continue;
        }
        if vf > top || bytes > WHOLE && vf * big < bytes || !p.tables.is_empty() && vf < super::cuts::FEWEST_LANES {
            continue;
        }
        if is_crowded(cpu, p, vf, bytes) {
            continue;
        }
        if p.masked.is_some() {
            if vf * big > bytes {
                continue;
            }
            let expected = p.trip.known.unwrap_or(max_vf as u64 / 2 + 1);
            let cycles = vector_cost(cpu, f, p, vf, bytes).cycles() + MASK_OVERHEAD;
            let per = cycles * expected.div_ceil(vf as u64) as f64 / expected as f64;
            if best.is_none_or(|b| per < b.0 * 0.97) {
                best = Some((per, vf, bytes));
            }
            continue;
        }
        if vf as u64 * few > most || p.trip.known.is_some_and(|k| k < vf as u64 + p.leave_one as u64) {
            continue;
        }
        let r = vector_cost(cpu, f, p, vf, bytes);
        let waiting = |x: &Sum| r.split(vf, f.ty(x.param).scalar_bytes()) * (1 + x.steps.iter().any(|s| s.gate.is_some()) as u32) as f64;
        let held = |x: &Red| match x.count.map(|c| counted(f, p, c)) {
            Some(1..4) => 0.0,
            Some(w) => r.split(vf, w),
            None => r.split(vf, f.ty(x.param).scalar_bytes()) + if before_avx && matches!(x.overflow, Overflow::AbsSum) { r.split(vf, 8) } else { 0.0 },
        };
        let regs = p.reds.iter().map(held).sum::<f64>() + p.sums.iter().map(waiting).sum::<f64>();
        let is_busy = |x: &Red| before_avx && held(x) > if matches!(x.overflow, Overflow::AbsSum) { MOST_FOR_A_CHECKED_SUM } else { MOST_FOR_A_SUM };
        if regs <= cpu.registers_of_a_loop().1 as f64 * 0.8 && !p.reds.iter().any(is_busy) {
            let mut cycles = if p.disappears_at(vf) { r.cycles() } else { (r.cycles().max(slowest(cpu, p, r.width)) + LOOP_OVERHEAD).max(added_in_order(cpu, p) * vf as f64) };
            if let Some(k) = p.trip.known {
                let whole = k / vf as u64;
                let left = k - whole * vf as u64;
                let mut rest = scalar_cycles * left as f64;
                if left > 0 && p.may_be_masked() {
                    rest = rest.min(cycles + MASK_OVERHEAD);
                }
                cycles += rest / whole as f64;
            }
            let per = cycles / vf as f64;
            if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
                eprintln!("{vf} lanes in {bytes} bytes: {per:.3} cycles an element, one at a time {scalar_cycles:.2}");
            }
            let slots = r.slots() / vf as f64;
            let needs_less = |b: (f64, u32, u32)| bytes > b.2 && slots < slots_of_best && per < b.0 * AS_GOOD;
            let enough = |b: (f64, u32, u32)| if bytes == b.2 && b.1 * filled >= bytes && r.slots() > LONG_BODY { WORTH_A_COPY } else { 0.97 };
            if best.is_none_or(|b| if groups_registers(cpu) { per <= b.0 } else { per < b.0 * enough(b).powi(if one_by_one { (vf / b.1).max(2).ilog2() as i32 } else { 1 }) || needs_less(b) }) {
                best = Some((per, vf, bytes));
                slots_of_best = slots;
            }
        }
    }
    let (per, vf, bytes) = best?;
    if p.trip.known.is_none() && p.masked.is_none() && most <= FEW_TURNS && !pays_for_few(per * vf as f64, vf as u64, scalar_cycles, most) {
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
            eprintln!("not vectorized: at most {most} turns at vf {vf}");
        }
        return None;
    }
    if per * 1.2 > scalar_cycles {
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
            eprintln!("not vectorized: {per:.2} vector cycles per element at vf {vf}, {scalar_cycles:.2} scalar");
        }
        return None;
    }
    Some((per, vf, bytes))
}

fn is_crowded(cpu: &Cpu, p: &Plan, vf: u32, bytes: u32) -> bool {
    let held = p.tables.values().filter(|t| t.is_whole).map(|t| t.bytes.len().div_ceil(16)).max().unwrap_or(0);
    let streams = |m: &MemOp| match m.shape {
        Shape::Strided { factor, .. } => factor * (vf * m.ty.bytes()).div_ceil(bytes),
        _ => 1,
    };
    let wide = p.mem.values().map(streams).max().unwrap_or(0);
    let registers = cpu.registers_of_a_loop().1 as u32;
    wide >= registers || held > 1 && held as u32 + 2 * wide > registers
}

fn pays_for_few(cycles: f64, vf: u64, scalar: f64, most: u64) -> bool {
    let whole = most / vf;
    (whole as f64 * cycles + ENTERING) * 1.2 <= (whole * vf) as f64 * scalar
}

fn added_in_order(cpu: &Cpu, p: &Plan) -> f64 {
    let each = |s: &Sum| s.steps.len() as f64 * cpu.latency(if s.op == BinOp::FMul { Kind::FMul } else { Kind::FAdd }, Width::B16) as f64;
    p.sums.iter().filter(|s| !adds_lanes_in_order(cpu, s)).map(each).fold(0.0, f64::max)
}

fn adds_lanes_in_order(cpu: &Cpu, s: &Sum) -> bool {
    cpu.arch == Arch::Rv64 && s.op != BinOp::FMul && s.steps.len() == 1
}

fn slowest(cpu: &Cpu, p: &Plan, width: Width) -> f64 {
    let kind = |op: RedOp| match op {
        RedOp::And | RedOp::Or | RedOp::Xor => Kind::VLogic,
        RedOp::SMin | RedOp::SMax | RedOp::UMin | RedOp::UMax => Kind::VMinMax,
        RedOp::Mul => Kind::VMul32,
        _ => Kind::VAdd,
    };
    p.reds.iter().map(|r| r.terms.len() as f64 * cpu.latency(kind(r.op), width) as f64).fold(0.0, f64::max)
}

fn computed(f: &Function, mut v: Value) -> bool {
    while let Some(Inst::Cast(_, _, a)) = f.def_inst(v) {
        v = a;
    }
    matches!(f.def_inst(v), Some(Inst::Bin(..)))
}

fn joints(bytes: u32, vectors: f64) -> f64 {
    (bytes as f64 / 16.0 - vectors).max(0.0)
}

fn vector_cost<'a>(cpu: &'a Cpu, f: &Function, p: &Plan, vf: u32, bytes: u32) -> Work<'a> {
    let mut r = Work::new(cpu, bytes);
    if !p.disappears_at(vf) {
        r.scalar(Kind::AluImm, 1.0);
        r.scalar(Kind::Jcc, 1.0);
    }
    for m in p.mem.values() {
        let used = m.store.is_some() || p.need.contains(&f.insts[m.inst].first);
        if !used {
            continue;
        }
        let n = r.split(vf, m.ty.bytes());
        let access = if m.store.is_some() { Kind::VStore } else { Kind::VLoad };
        match m.shape {
            Shape::Consecutive => r.vector(access, n),
            Shape::Reverse => {
                r.vector(access, n);
                if !p.mirrored {
                    r.shuffle(1.5 * n);
                }
            }
            Shape::Uniform => {
                r.vector(access, 1.0);
                r.shuffle(1.0);
            }
            Shape::Strided { factor, group, .. } if p.grouped && m.store.is_none() => {
                if p.reads_whole_records(factor, group, m.ty.bytes(), vf) {
                    r.vector(access, 0.7 * r.split(vf, factor * m.ty.bytes()));
                    r.vector(Kind::VTrunc, factor.trailing_zeros() as f64 * r.split(vf, 2 * m.ty.bytes()));
                } else {
                    r.scalar(Kind::Load, vf as f64);
                }
            }
            Shape::Strided { factor, .. } if p.narrows(factor, m.ty.bytes(), vf) => {
                r.vector(access, n);
                r.alu(2.0 * factor.trailing_zeros() as f64 * n);
            }
            Shape::Gather if p.grouped && m.store.is_none() && m.stride != 0 => r.scalar(Kind::Load, vf as f64),
            Shape::Strided { factor, group, .. } => {
                let at_once = factor == 3 && cpu.arch == Arch::A64 && vf * m.ty.bytes() >= bytes && (m.store.is_some() || p.whole_group(group, factor));
                r.vector(access, n * match (m.store.is_some(), at_once) {
                    (true, true) => 2.0,
                    (true, false) | (_, true) => 1.0,
                    _ => 0.7 * factor as f64,
                });
                let stages = super::weave::stages(factor, m.ty.bytes(), (vf * m.ty.bytes()).min(bytes), m.store.is_none()).filter(|_| if m.store.is_some() { p.weaves(factor) } else { p.woven(group, factor) });
                r.shuffle(if at_once { n } else { stages.map_or(1.5 * (factor - 1) as f64, |s| s as f64) * n });
            }
            Shape::Table => {
                let (lookups, joins) = p.table_steps(m.inst);
                r.shuffle(lookups as f64 * n);
                r.alu(joins as f64 * n);
            }
            Shape::Gather if let Some(k) = p.held_for(f, m) => {
                let takes_many = vf as f64 / n > (1 << k) as f64;
                if takes_many && !matches!(f.def_inst(m.ptr), Some(Inst::Addr { scale, .. }) if scale == m.ty.bytes()) {
                    r.scalar(Kind::Load, (vf >> k) as f64);
                    r.shuffle(joints(vf * m.ty.bytes(), n));
                } else {
                    r.vector(access, ((vf >> k) as f64).clamp(1.0, n));
                    r.shuffle(if takes_many { 2.0 * n } else { 1.0 });
                }
            }
            Shape::Gather => {
                let near = p.near.get(&m.inst).filter(|k| k.fits(m.ty.bytes(), (vf * m.ty.bytes()).min(bytes) / m.ty.bytes()));
                let together = near.map_or(1, |k| k.count);
                let loads = vf as f64 / together as f64;
                r.scalar(if m.store.is_some() { Kind::Store } else { Kind::Load }, loads);
                let own = 1.0 - (together * m.ty.bytes()) as f64 / 16.0;
                r.scalar(Kind::VShufB, LANE_FROM_MEMORY * own * loads);
                r.shuffle(joints(vf * m.ty.bytes(), n));
                if near.is_some() {
                    r.shuffle(super::weave::stages(together, m.ty.bytes(), (vf * m.ty.bytes()).min(bytes), true).unwrap_or(together) as f64 * n);
                }
                if near.is_some_and(|k| k.member > 0) {
                    continue;
                }
                match f.def_inst(m.ptr) {
                    Some(Inst::Addr { index, .. }) if p.counted.contains(&index) => r.scalar(Kind::Alu, 2.0 * vf as f64),
                    Some(Inst::Addr { index, .. }) if p.single.contains(&index) => {
                        r.scalar(Kind::Load, vf as f64);
                        r.scalar(Kind::Alu, if computed(f, index) { vf as f64 } else { 0.0 });
                    }
                    Some(Inst::Addr { index, .. }) if p.steps.contains_key(&index) => {}
                    _ => {
                        r.scalar(Kind::VExtractLane, vf as f64);
                        let spilled = n * (vf as f64 / n - INDICES_IN_REGISTERS).max(0.0);
                        r.scalar(Kind::Store, spilled);
                        r.scalar(Kind::Load, spilled);
                    }
                }
            }
        }
        if m.store.is_some() && !m.masked && !p.same_mask.contains_key(&m.block) && m.block != p.shape.header {
            r.vector(Kind::VLoad, n);
            r.vector(Kind::VBlendVar, n);
        }
    }
    let folded: Vec<Value> = p.reds.iter().filter(|x| folds_masks(f, x)).flat_map(|x| x.terms.iter().map(|t| t.0)).collect();
    for &v in &p.need {
        let ty = f.ty(v);
        if folded.contains(&v) {
            r.vector(if has_masks(cpu) { Kind::KLogic } else { Kind::VLogic }, r.split(vf, ty.scalar_bytes()));
            continue;
        }
        if p.polys.contains_key(&v) {
            let lane = p.slim.get(&v).map_or(ty, |s| s.lane);
            r.alu(r.split(vf, lane.scalar_bytes()));
            continue;
        }
        if p.let_in.contains_key(&v) {
            r.alu(r.split(vf, 2));
            continue;
        }
        match f.values[v].def {
            Def::Inst(i, _) => {
                let op = f.insts[i].op;
                if let Some(lane) = p.slim.get(&v).map(|s| s.lane) {
                    let n = r.split(vf, lane.scalar_bytes());
                    match op {
                        Inst::Cast(o, _, a) if f.ty(a).scalar_bytes() < lane.scalar_bytes() => vector_op(&mut r, f, &Inst::Cast(o, lane, a), lane, vf),
                        Inst::Cast(..) => {}
                        Inst::Ck(..) => r.alu(n),
                        op => vector_op(&mut r, f, &op, lane, vf),
                    }
                } else if let Inst::Cast(CastOp::Trunc, Type::I8, a) = op
                    && p.cuts.contains_key(&a)
                {
                } else if let Inst::Cast(CastOp::Trunc, to, a) = op
                    && let Some(lane) = p.slim_lane(to, a)
                {
                    if to.scalar_bytes() < lane.scalar_bytes() {
                        let n = r.split(vf, lane.scalar_bytes());
                        r.shuffle(n);
                        r.between_halves(Kind::VPermQ, n);
                    }
                } else if let Some(signed) = p.of_i32.get(&v)
                    && let Inst::Cast(_, to, a) = op
                {
                    if p.slim_lane(Type::I32, a).is_none() {
                        r.shuffle(r.split(vf, 8));
                        r.between_halves(Kind::VPermQ, r.split(vf, 8));
                    }
                    let wide = r.split(vf, to.scalar_bytes());
                    if to == Type::F64 {
                        r.vector(Kind::FConvertWiden, wide);
                    } else {
                        r.vector(Kind::FConvert, wide);
                        if !signed && !p.converts_directly() {
                            r.alu(2.0 * wide);
                            r.vector(Kind::FConvert, wide);
                            r.vector(Kind::FAdd, 2.0 * wide);
                        }
                    }
                } else if p.halves.contains(&v) {
                    r.vector(Kind::VMulWide, r.split(vf, 8));
                    r.alu(if p.flagged.contains(&i) { 3.0 * r.split(vf, 8) } else { 0.0 });
                } else if p.small.contains_key(&v) && !p.converts_directly() {
                    r.alu(r.split(vf, 8));
                    r.vector(Kind::FAdd, r.split(vf, 8));
                } else if let Some(how) = p.products.get(&v) {
                    let n = r.split(vf, 4);
                    if how.small.is_some() && r.split(vf, 1) * 4.0 == n {
                        r.vector(Kind::VMadd, r.split(vf, 1));
                        r.alu(2.0 * r.split(vf, 1));
                    } else if how.summed && r.split(vf, 2) * 2.0 == n {
                        r.vector(Kind::VMadd, 0.5 * n);
                    } else {
                        r.vector(Kind::VMul16, n);
                        r.shuffle(n);
                        r.vector(Kind::VUnpack, if r.width == Width::B64 { 0.0 } else { n });
                    }
                } else if let Inst::Cast(_, _, a) = op
                    && p.products.get(&a).is_some_and(|p| p.summed)
                    && r.split(vf, 2) * 2.0 == r.split(vf, 4)
                {
                    let n = 0.5 * r.split(vf, ty.scalar_bytes());
                    r.vector(Kind::VExtend, n);
                    r.between_halves(Kind::VExtract128, 0.5 * n);
                } else if !matches!(op, Inst::Load(..)) {
                    let ck_free = matches!(op, Inst::Ck(..)) && !p.flagged.contains(&i);
                    if ck_free { vector_op(&mut r, f, &unchecked(&op), ty, vf) } else { vector_op(&mut r, f, &op, ty, vf) }
                }
            }
            Def::Param(b, _) if b != p.shape.header => r.alu(r.split(vf, ty.scalar_bytes().max(4))),
            _ => {}
        }
    }
    for c in p.cuts.values() {
        r.alu(c.operations() * r.split(vf, 1));
    }
    for (v, s) in &p.scans {
        let bytes = f.ty(*v).scalar_bytes();
        let n = r.split(vf, bytes);
        let steps = (vf.min(r.width.bytes() / bytes)).ilog2() as f64;
        r.shuffle((steps + 1.0 + (r.width == Width::B32) as u32 as f64) * n);
        let gates = s.steps.iter().filter(|x| x.gate.is_some()).count();
        r.alu((steps + 1.0 + (s.steps.len() + gates) as f64) * n);
    }
    for (h, param) in p.headers.iter().zip(&f.blocks[p.shape.header].params) {
        if let Header::Rec(v) = h
            && (p.scans.get(v).is_none_or(|s| s.param != *param) || p.need.contains(param))
        {
            r.shuffle(2.0 * r.split(vf, f.ty(*v).scalar_bytes()));
        }
    }
    for s in &p.sums {
        let steps = (s.steps.len() as u32 * vf) as f64;
        let bytes = f.ty(s.param).scalar_bytes();
        if adds_lanes_in_order(cpu, s) {
            r.vector(Kind::FAdd, 2.0 * r.split(vf, bytes));
        } else {
            r.scalar(if s.op == BinOp::FMul { Kind::FMul } else { Kind::FAdd }, steps);
            r.scalar(Kind::VShufB, steps * 0.75);
        }
        r.shuffle(joints(vf * bytes, r.split(vf, bytes)) * s.steps.len() as f64);
        let gates = s.steps.iter().filter(|x| x.gate.is_some()).count() as f64;
        r.vector(Kind::VBlendVar, gates * r.split(vf, f.ty(s.param).scalar_bytes()));
    }
    for x in &p.reds {
        let n = r.split(vf, f.ty(x.param).scalar_bytes());
        match (x.count, x.overflow) {
            (Some(CountSrc::Cond(c, _)), _) if x.bits.is_some() => {
                let n = r.split(vf, compared(f, c));
                r.vector(Kind::VMoveMask, n);
                r.scalar(Kind::Alu, 2.0 * n - 1.0);
            }
            (Some(c), _) => match counted(f, p, c) {
                w @ 1..4 => {
                    let n = r.split(vf, w);
                    r.vector(Kind::VMoveMask, n);
                    r.scalar(Kind::Alu, 2.0 * n);
                }
                w => r.alu(r.split(vf, w)),
            },
            (_, Overflow::Magnitude) => r.alu((1.0 + x.signed as u32 as f64) * n * x.terms.len() as f64),
            (_, Overflow::AbsSum) => {
                r.alu(3.0 * n * x.terms.len() as f64);
                r.shuffle(3.0 * n * x.terms.len() as f64);
            }
            _ => {}
        }
    }
    let bails = p.bails.len() as f64;
    if bails > 0.0 || !p.deferred && !p.flagged.is_empty() {
        r.alu(3.0);
        r.alu(bails * r.split(vf, 1).max(1.0));
        r.alu(p.bails.iter().filter_map(|b| b.bound).map(|b| r.split(vf, f.ty(b.index).scalar_bytes())).sum());
    }
    r
}

fn unchecked(op: &Inst) -> Inst {
    match *op {
        Inst::Ck(o, a, b) => Inst::Bin(o.wrapping(), a, b),
        op => op,
    }
}

fn counted(f: &Function, p: &Plan, c: CountSrc) -> u32 {
    let both = |b: Block| if let Term::Br { cond, then, els, .. } = f.blocks[b].term { [then, els].iter().all(|t| p.blocks.contains(&t.block)).then_some(cond) } else { None };
    let c = match c {
        CountSrc::Cond(c, _) => Some(c),
        CountSrc::Edge(..) => p.blocks.iter().find_map(|b| both(*b)),
    };
    c.map_or(4, |c| compared(f, c))
}

fn compared(f: &Function, c: Value) -> u32 {
    match f.def_inst(c) {
        Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if f.ty(a) != Type::B1 => f.ty(a).scalar_bytes(),
        Some(Inst::Bin(_, a, _) | Inst::Un(_, a) | Inst::Select(_, a, _) | Inst::Cmp(_, a, _)) => compared(f, a),
        _ => 1,
    }
}

const LANE_FROM_MEMORY: f64 = 1.4;

fn emitted(r: &mut Work, f: &Function, op: &Inst, result: Option<Type>) {
    let across = match *op {
        Inst::Store(v, ..) | Inst::Cmp(_, v, _) | Inst::Fcmp(_, v, _) => f.ty(v).bytes(),
        _ => result.map_or(0, |t| t.bytes()),
    };
    r.width = Width::of_bytes(across.max(r.cpu.vector_width().bytes()));
    match *op {
        Inst::Load(ty, ..) if ty.is_vector() => r.vector(Kind::VLoad, 1.0),
        Inst::Store(v, ..) if f.ty(v).is_vector() => r.vector(Kind::VStore, 1.0),
        Inst::Splat(_, x) if matches!(f.def_inst(x), Some(Inst::Load(..))) => {}
        Inst::Splat(_, x) => {
            r.vector(Kind::VBroadcast, 1.0);
            r.scalar(Kind::GprToV, f.ty(x).is_int() as u32 as f64);
        }
        Inst::Insert(..) => r.vector(Kind::VInsertLane, 1.0),
        Inst::Extract(..) => {
            r.shuffle(1.0);
            r.scalar(Kind::VToGpr, 1.0);
        }
        Inst::Shuffle(..) | Inst::ShuffleBytes(..) => r.shuffle(1.0),
        Inst::Addr { .. } => r.scalar(Kind::Alu, 0.5),
        _ => match result.filter(|t| t.is_vector()) {
            Some(ty) => vector_op(r, f, op, ty.scalar(), ty.lanes()),
            None => scalar_op(r, f, op, 1.0),
        },
    }
}

fn delay(cpu: &Cpu, f: &Function, op: &Inst, ty: Type) -> f64 {
    let w = if ty.is_vector() { Width::of_bytes(ty.bytes()) } else { Width::B16 };
    let wide = ty.scalar_bytes() == 8;
    let k = match *op {
        Inst::Load(..) => return if ty.is_gpr() { cpu.load_gpr } else { cpu.load_vector[w as usize] } as f64,
        Inst::Bin(BinOp::FDiv, ..) => match (ty.is_vector(), wide) {
            (true, true) => Kind::FDiv64,
            (true, false) => Kind::FDiv32,
            (false, true) => Kind::FDivS64,
            (false, false) => Kind::FDivS32,
        },
        Inst::Bin(BinOp::FMul, ..) => Kind::FMul,
        Inst::Bin(BinOp::FMin | BinOp::FMax, ..) => Kind::FMinMax,
        Inst::Bin(o, ..) if o.is_float() => Kind::FAdd,
        Inst::Fma(..) => fused_sum(cpu),
        Inst::Un(UnOp::FSqrt, _) => match (ty.is_vector(), wide) {
            (true, true) => Kind::FSqrt64,
            (false, true) => Kind::FSqrtS64,
            _ => Kind::FSqrt32,
        },
        Inst::Bin(BinOp::Mul, ..) if !ty.is_vector() => Kind::Mul,
        Inst::Bin(BinOp::Mul, ..) => if wide { Kind::VMulWide } else { Kind::VMul32 },
        Inst::Bin(o, a, _) if o.is_div() => if f.ty(a).scalar_bytes() == 8 { Kind::Div64 } else { Kind::Div32 },
        Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) => return 0.0,
        _ => return 1.0,
    };
    cpu.latency(k, w) as f64
}

pub(super) struct Turned<'a> {
    pub insts: &'a FxHashSet<InstId>,
    pub sides: &'a [(InstId, u32)],
}

pub(super) fn joined(cpu: &Cpu, f: &Function, p: &Plan, rows: u32, shared: &[InstId]) -> f64 {
    let own = vector_cost(cpu, f, p, p.vf, p.vector);
    let mut all = Work::new(cpu, p.vector);
    all.total.merge(&own.total, rows as f64);
    for m in shared.iter().filter_map(|i| p.mem.get(i)) {
        let access = if m.store.is_some() { Kind::VStore } else { Kind::VLoad };
        all.vector(access, (1.0 - rows as f64) * all.split(p.vf, m.ty.bytes()));
    }
    (all.cycles() + LOOP_OVERHEAD) / p.vf as f64
}

pub(super) fn nest_part(cpu: &Cpu, f: &Function, blocks: &[Block], ends: Option<(Block, Block)>, unrolled: bool, turned: &Turned) -> Option<f64> {
    let mut r = Work::new(cpu, cpu.vector_width().bytes());
    let mut own: FxHashSet<Value> = FxHashSet::default();
    let mut used: FxHashSet<Value> = FxHashSet::default();
    let mut counted: FxHashSet<Value> = FxHashSet::default();
    if let (true, Some((h, latch))) = (unrolled, ends) {
        let next = crate::loops::scev::edge_args(f, latch, h);
        counted.extend(f.blocks[h].params.iter().zip(next).filter(|(p, n)| matches!(f.def_inst(**n), Some(Inst::Bin(BinOp::Add, a, b)) if a == **p && f.as_iconst(b).is_some())).map(|(p, _)| *p));
    }
    for &b in blocks {
        own.extend(f.blocks[b].params.iter().copied());
        for &i in &f.blocks[b].insts {
            let node = &f.insts[i];
            if matches!(node.op, Inst::Fma(x, ..) if f.ty(x).is_vector() && !fuses_sums(cpu)) {
                return None;
            }
            if turned.insts.contains(&i) {
                own.extend(node.results());
                if let Some((_, side)) = turned.sides.iter().find(|s| s.0 == i) {
                    r.width = if cpu.arch == Arch::X64 { cpu.vector_width() } else { Width::B32 };
                    r.vector(Kind::VLoad, 1.0);
                    r.shuffle(side.trailing_zeros() as f64);
                }
                continue;
            }
            if unrolled && node.first.is_some() {
                let (mut some, mut all) = (false, true);
                f.operands(&node.op, |v| {
                    some |= counted.contains(&v);
                    all &= counted.contains(&v) || f.as_iconst(v).is_some() || matches!(node.op, Inst::Addr { .. });
                });
                if some && all {
                    counted.insert(node.first);
                    own.insert(node.first);
                    continue;
                }
            }
            emitted(&mut r, f, &node.op, node.first.is_some().then(|| f.ty(node.first)));
            f.operands(&node.op, |v| {
                used.insert(v);
            });
            own.extend(node.results());
        }
        r.scalar(Kind::Jcc, 1.0);
    }
    let Some((h, latch)) = ends else { return Some(r.cycles()) };
    let next = crate::loops::scev::edge_args(f, latch, h);
    let chain = f.blocks[h].params.iter().zip(next).map(|(p, n)| path(cpu, f, blocks, *p, *n)).fold(0.0, f64::max);
    let constant = |v: Value| matches!(f.def_inst(v), Some(Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..)));
    let (mut vectors, mut others) = (2, 1);
    for v in used.iter().filter(|v| !own.contains(v) && !constant(**v)).chain(&f.blocks[h].params) {
        if f.ty(*v).is_gpr() { others += 1 } else { vectors += 1 }
    }
    let most = cpu.registers_of_a_loop();
    if vectors > most.1 || others > most.0 {
        return None;
    }
    Some(if unrolled { r.cycles() } else { r.cycles().max(chain) + LOOP_OVERHEAD })
}

fn path(cpu: &Cpu, f: &Function, blocks: &[Block], from: Value, to: Value) -> f64 {
    let mut depth: FxHashMap<Value, f64> = FxHashMap::default();
    depth.insert(from, 0.0);
    for i in blocks.iter().flat_map(|b| &f.blocks[*b].insts) {
        let node = &f.insts[*i];
        if node.first.is_none() {
            continue;
        }
        let mut d: Option<f64> = None;
        f.operands(&node.op, |v| {
            if let Some(x) = depth.get(&v) {
                d = Some(d.map_or(*x, |d| d.max(*x)));
            }
        });
        if let Some(d) = d {
            depth.insert(node.first, d + delay(cpu, f, &node.op, f.ty(node.first)));
        }
    }
    depth.get(&to).copied().unwrap_or(0.0)
}
