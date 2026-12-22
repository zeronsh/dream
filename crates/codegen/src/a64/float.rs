use super::address::load_form;
use super::{*, MInst};
use crate::mir::*;
use dream_a64::op::*;
use dream_a64::Encode;
use dream_ir::*;

pub fn is_double(ty: Type) -> bool {
    ty.scalar() == Type::F64
}
pub fn fcc_cond(k: Fcc) -> Cond {
    match k {
        Fcc::Eq => Cond::Eq,
        Fcc::Ne => Cond::Ne,
        Fcc::Lt => Cond::Mi,
        Fcc::Le => Cond::Ls,
        Fcc::Gt => Cond::Gt,
        Fcc::Ge => Cond::Ge,
        Fcc::Ord => Cond::Vc,
        Fcc::Uno => Cond::Vs,
    }
}

impl Isel<'_, A64> {
    pub fn one_lane(&self, v: Value) -> Option<(Value, u32)> {
        if self.needed(v) || self.def_block(v) != self.cur {
            return None;
        }
        match self.def(v) {
            Some(Inst::Extract(x, k)) if k > 0 && self.ty(x).bytes() <= 16 && !self.ty(v).is_gpr() => Some((x, k as u32)),
            Some(Inst::Splat(_, x)) if !self.ty(x).is_gpr() && self.splat_bits(v).is_none() => Some(self.one_lane(x).unwrap_or((x, 0))),
            _ => None,
        }
    }
    pub fn fma(&mut self, r: Value, a: Value, b: Value, c: Value) {
        let ty = self.ty(a);
        let d = self.reg(r);
        for (p, q) in [(a, b), (b, a)] {
            if ty.is_vector()
                && let Some((v, lane)) = self.one_lane(q)
            {
                let (x, y, z) = (self.reg(p), self.reg(v), self.reg(c));
                return self.change(Kind::Fma, word(|e| e.by_lane(FMLA_LANE, super::vector::arr(ty), V, V, V, lane)), d, z, &[x, y]);
            }
        }
        let (x, y, z) = (self.reg(a), self.reg(b), self.reg(c));
        if ty.is_vector() {
            return self.change(Kind::Fma, word(|e| e.v3(FMLA, super::vector::arr(ty), V, V, V)), d, z, &[x, y]);
        }
        self.put(Kind::Fma, word(|e| e.fp4(FMADD, is_double(ty), V, V, V, V)), d, &[x, y, z]);
    }
    pub fn scalar_bin(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.ty(a);
        let double = is_double(ty);
        let d = self.reg(r);
        if o == FMul && self.multiplied_by_lane(d, ty, a, b) {
            return;
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let (kind, o) = match o {
            FAdd => (Kind::FAdd, FADD_S),
            FSub => (Kind::FAdd, FSUB_S),
            FMul => (Kind::FMul, FMUL_S),
            FDiv => (if double { Kind::FDivS64 } else { Kind::FDivS32 }, FDIV_S),
            FMin | FMax => {
                self.test(Kind::FComi, word(|e| e.fcmp(double, V, V)), &[x, y]);
                let c = if o == FMin { Cond::Mi } else { Cond::Gt };
                return self.put_if(Kind::VBlendImm, word(|e| e.fcsel(double, V, V, V, c)), d, &[x, y]);
            }
            _ => return self.copysign(ty, d, x, y),
        };
        self.put(kind, word(|e| e.fp3(o, double, V, V, V)), d, &[x, y]);
    }
    pub fn multiplied_by_lane(&mut self, d: VReg, ty: Type, a: Value, b: Value) -> bool {
        for (p, q) in [(a, b), (b, a)] {
            if let Some((v, lane)) = self.one_lane(q) {
                let (x, y) = (self.reg(p), self.reg(v));
                let code = if ty.is_vector() { word(|e| e.by_lane(FMUL_LANE, super::vector::arr(ty), V, V, V, lane)) } else { word(|e| e.s_by_lane(FMUL_LANE, is_double(ty), V, V, V, lane)) };
                self.put(Kind::FMul, code, d, &[x, y]);
                return true;
            }
        }
        false
    }
    pub fn copysign(&mut self, ty: Type, d: VReg, x: VReg, y: VReg) {
        let lane: &[u8] = if is_double(ty) { &[0, 0, 0, 0, 0, 0, 0, 0x80] } else { &[0, 0, 0, 0x80] };
        let bytes: Vec<u8> = lane.iter().copied().cycle().take(if ty.bytes() == 16 { 16 } else { 8 }).collect();
        let m = self.rodata(&bytes);
        self.choose_bits(d, m, y, x);
    }
    pub fn scalar_un(&mut self, r: Value, o: UnOp, a: Value) {
        use UnOp::*;
        let double = is_double(self.ty(a));
        let d = self.reg(r);
        let x = self.reg(a);
        let (kind, o) = match o {
            FNeg => (Kind::FLogic, FNEG_S),
            FAbs => (Kind::FLogic, FABS_S),
            FSqrt => (if double { Kind::FSqrtS64 } else { Kind::FSqrt32 }, FSQRT_S),
            FFloor => (Kind::FRound, FRINTM_S),
            FCeil => (Kind::FRound, FRINTP_S),
            FTrunc => (Kind::FRound, FRINTZ_S),
            FRound => (Kind::FRound, FRINTN_S),
            _ => unreachable!(),
        };
        self.put(kind, word(|e| e.fp2(o, double, V, V)), d, &[x]);
    }
    pub fn float_cast(&mut self, r: Value, o: CastOp, from: Type, to: Type, a: Value) {
        use CastOp::*;
        let d = self.reg(r);
        match o {
            Bitcast => {
                let x = self.reg(a);
                let w = if from.bytes() == 8 { Width::X } else { Width::W };
                match (from.is_gpr(), to.is_gpr()) {
                    (true, false) => self.put(Kind::GprToV, word(|e| e.fmov(w, V, O)), d, &[x]),
                    (false, true) => self.put(Kind::VToGpr, word(|e| e.fmov(w, O, V)), d, &[x]),
                    _ => self.copy(d, x),
                }
            }
            FpExt | FpTrunc => {
                let x = self.reg(a);
                let (kind, o, double) = if o == FpExt { (Kind::FConvertWiden, FCVT_TO_D, false) } else { (Kind::FConvertNarrow, FCVT_TO_S, true) };
                self.put(kind, word(|e| e.fp2(o, double, V, V)), d, &[x]);
            }
            SiToFp | UiToFp => self.int_to_float(d, o == SiToFp, from, to, a),
            FpToSi | FpToUi => self.float_to_int(d, o == FpToSi, from, to, a),
            _ => unreachable!(),
        }
    }
    fn int_to_float(&mut self, d: VReg, signed: bool, from: Type, to: Type, a: Value) {
        let double = is_double(to);
        if from.bytes() == to.bytes() && self.load_foldable(a) {
            let form = load_form(true, from.bytes());
            let am = self.fold_load(a, form.log2()).unwrap();
            let t = self.vec(from.bytes() as u8);
            self.load_as(form, t, am, MInst::READS);
            let o = if signed { SCVTF } else { UCVTF };
            return self.put(Kind::FConvert, word(|e| e.s2(o, form.log2(), V, V)), d, &[t]);
        }
        let x = if signed && from == Type::B1 {
            let (b, n) = (self.reg(a), self.gpr());
            self.put_from_zero(Kind::Alu, word(|e| e.alu(SUB, Width::W, O, O, O)), n, b);
            n
        } else {
            self.ext(a, signed)
        };
        self.put(Kind::IntToFloat, word(|e| e.from_int(if signed { SCVTF_G } else { UCVTF_G }, width(from), double, V, O)), d, &[x]);
    }
    fn float_to_int(&mut self, d: VReg, signed: bool, from: Type, to: Type, a: Value) {
        let double = is_double(from);
        let x = self.reg(a);
        match to.scalar_bits() {
            1 => {
                let one = if signed { -1.0f64 } else { 1.0 };
                let one = if double { self.rodata(&one.to_bits().to_le_bytes()) } else { self.rodata(&(one as f32).to_bits().to_le_bytes()) };
                self.test(Kind::FComi, word(|e| e.fcmp(double, V, V)), &[x, one]);
                self.set_from(super::compare::Cnd::Is(if signed { Cond::Ls } else { Cond::Ge }), d);
            }
            bits @ (8 | 16) => {
                let (convert, narrow) = if signed { (FCVTZS, SQXTN) } else { (FCVTZU, UQXTN) };
                let from = if double { 3 } else { 2 };
                let mut v = self.vec(8);
                self.put(Kind::FConvert, word(|e| e.s2(convert, from, V, V)), v, &[x]);
                for size in (bits.ilog2() - 3..from).rev() {
                    let t = self.vec(8);
                    self.put(Kind::VPack, word(|e| e.v2(narrow, Arr::new(size, false), V, V)), t, &[v]);
                    v = t;
                }
                self.put(Kind::VToGpr, word(|e| e.fmov(Width::W, O, V)), d, &[v]);
            }
            _ => self.put(Kind::FloatToInt, word(|e| e.to_int(if signed { FCVTZS_G } else { FCVTZU_G }, width(to), double, O, V)), d, &[x]),
        }
    }
}
