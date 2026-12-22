use crate::a64::*;

pub fn is_double(ty: Type) -> bool {
    ty.scalar() == Type::F64
}
pub fn fcc_cond(cc: Fcc) -> Cond {
    match cc {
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

impl Floats<A64> for Compiler64<'_> {
    fn fma(&mut self, v: Value, a: Value, b: Value, c: Value) {
        let ty = self.inf(v).ty;
        let x = self.reg(a);
        let y = self.reg(b);
        if ty.is_vector() {
            let d = self.take(c, v);
            self.a.v3(FMLA, self.arr(ty), d, x, y);
            self.release(a);
            self.release(b);
            return self.define(v, d);
        }
        let z = self.reg(c);
        self.release(c);
        let d = self.replace(v, a, b);
        self.a.fp4(FMADD, is_double(ty), d, x, y, z);
    }
    fn fcompare(&mut self, cc: Fcc, a: Value, b: Value) -> Cnd {
        let double = is_double(self.inf(a).ty);
        let x = self.reg(a);
        let i = *self.inf(b);
        if i.kind == Kind::Fconst && i.aux == 0 {
            self.a.fcmp_zero(double, x);
        } else {
            let y = self.reg(b);
            self.a.fcmp(double, x, y);
        }
        self.release(a);
        self.release(b);
        Cnd::Is(fcc_cond(cc))
    }
}

impl Compiler64<'_> {
    pub fn fbin(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        let double = is_double(ty);
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        let o = match op {
            FAdd => FADD_S,
            FSub => FSUB_S,
            FMul => FMUL_S,
            FDiv => FDIV_S,
            FMin | FMax => {
                self.a.fcmp(double, x, y);
                return self.a.fcsel(double, d, x, y, if op == FMin { Cond::Mi } else { Cond::Gt });
            }
            _ => return self.copysign(ty, d, x, y),
        };
        self.a.fp3(o, double, d, x, y);
    }
    pub fn copysign(&mut self, ty: Type, d: Reg, x: Reg, y: Reg) {
        if is_double(ty) {
            self.a.movi(true, V31, imm::modified(0).unwrap());
            self.a.v2(FNEG, Arr::D2, V31, V31);
        } else {
            self.a.movi(true, V31, imm::modified(0x8000_0000_8000_0000).unwrap());
        }
        self.a.v3(BSL, Arr::B16, V31, y, x);
        self.a.vmov(d, V31);
    }
    pub fn fun(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let double = is_double(self.inf(v).ty);
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        let o = match op {
            FNeg => FNEG_S,
            FAbs => FABS_S,
            FSqrt => FSQRT_S,
            FFloor => FRINTM_S,
            FCeil => FRINTP_S,
            FTrunc => FRINTZ_S,
            FRound => FRINTN_S,
            _ => unreachable!(),
        };
        self.a.fp2(o, double, d, x);
    }
    pub fn float_cast(&mut self, v: Value, op: CastOp, from: Type, to: Type, a: Value) {
        use CastOp::*;
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        match op {
            FpExt => self.a.fp2(FCVT_TO_D, false, d, x),
            FpTrunc => self.a.fp2(FCVT_TO_S, true, d, x),
            SiToFp | UiToFp => self.int_to_float(op == SiToFp, from, to, d, x),
            FpToSi | FpToUi => self.float_to_int(op == FpToSi, from, to, d, x),
            _ => unreachable!(),
        }
    }
    pub fn int_to_float(&mut self, signed: bool, from: Type, to: Type, d: Reg, x: Reg) {
        let mut s = x;
        if from.scalar_bits() < 32 {
            self.extend(FAR, x, from, signed);
            s = FAR;
        }
        self.a.from_int(if signed { SCVTF_G } else { UCVTF_G }, width_of(from), is_double(to), d, s);
    }
    pub fn float_to_int(&mut self, signed: bool, from: Type, to: Type, d: Reg, x: Reg) {
        let double = is_double(from);
        let convert = if signed { FCVTZS_G } else { FCVTZU_G };
        match to.scalar_bits() {
            1 => {
                let one = if signed { -1.0f64 } else { 1.0 };
                self.a.fmov_imm(double, V31, imm::float64(one.to_bits()).unwrap());
                self.a.fcmp(double, x, V31);
                self.a.cset(d, if signed { Cond::Ls } else { Cond::Ge });
            }
            bits @ (8 | 16) => {
                let narrow = if signed { SQXTN } else { UQXTN };
                self.a.to_int(convert, Width::W, double, FAR, x);
                self.a.fmov(Width::W, V31, FAR);
                self.a.v2(narrow, Arr::H4, V31, V31);
                if bits == 8 {
                    self.a.v2(narrow, Arr::B8, V31, V31);
                }
                self.a.fmov(Width::W, d, V31);
            }
            _ => self.a.to_int(convert, width_of(to), double, d, x),
        }
    }
}
