use crate::rv64::*;

const fn of(double: bool, single: Rrr) -> Rrr {
    Rrr(single.0 | (double as u32) << 25)
}
const fn one(double: bool, single: Rr) -> Rr {
    Rr(single.0 | (double as u32) << 25)
}

impl Floats<Rv64> for CompilerRv<'_> {
    fn fma(&mut self, v: Value, a: Value, b: Value, c: Value) {
        let double = self.inf(v).ty == Type::F64;
        let (x, y, z) = (self.reg(a), self.reg(b), self.reg(c));
        self.release(c);
        let d = self.replace(v, a, b);
        self.a.rrrr(if double { FMADD_D } else { FMADD_S }, d, x, y, z);
    }
    fn fcompare(&mut self, cc: Fcc, a: Value, b: Value) -> Cnd {
        let double = self.inf(a).ty == Type::F64;
        let (x, y) = (self.reg(a), self.reg(b));
        match cc {
            Fcc::Eq | Fcc::Ne => self.a.rrr(of(double, FEQ_S), T, x, y),
            Fcc::Lt => self.a.rrr(of(double, FLT_S), T, x, y),
            Fcc::Le => self.a.rrr(of(double, FLE_S), T, x, y),
            Fcc::Gt => self.a.rrr(of(double, FLT_S), T, y, x),
            Fcc::Ge => self.a.rrr(of(double, FLE_S), T, y, x),
            Fcc::Ord | Fcc::Uno => {
                self.a.rrr(of(double, FEQ_S), T, x, x);
                self.a.rrr(of(double, FEQ_S), U, y, y);
                self.a.rrr(AND, T, T, U);
            }
        }
        self.release(a);
        self.release(b);
        Cnd::Is(if matches!(cc, Fcc::Ne | Fcc::Uno) { BEQ } else { BNE }, T, ZERO)
    }
}

impl CompilerRv<'_> {
    pub fn fbin(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let double = self.inf(v).ty == Type::F64;
        let (x, y) = (self.reg(a), self.reg(b));
        let d = self.replace(v, a, b);
        let form = match op {
            FAdd => FADD_S,
            FSub => FSUB_S,
            FMul => FMUL_S,
            FDiv => FDIV_S,
            FCopysign => FSGNJ_S,
            _ => {
                let (s, t) = if op == FMin { (x, y) } else { (y, x) };
                self.a.rrr(of(double, FLT_S), T, s, t);
                return self.pick(d, Cnd::Is(BNE, T, ZERO), x, y);
            }
        };
        self.a.rrr(of(double, form), d, x, y);
    }
    pub fn fun(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let double = self.inf(v).ty == Type::F64;
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        let mode = match op {
            FNeg => return self.a.rrr(of(double, FSGNJN_S), d, x, x),
            FAbs => return self.a.rrr(of(double, FSGNJX_S), d, x, x),
            FSqrt => return self.a.rr(one(double, FSQRT_S), d, x),
            FFloor => DOWN,
            FCeil => UP,
            FTrunc => TOWARD_ZERO,
            _ => NEAREST,
        };
        let whole = self.a.label();
        let (bits, exponent, from) = if double { (52, 11, FMV_X_D) } else { (23, 8, FMV_X_W) };
        self.a.rr(from, T, x);
        self.a.shift(SLLI, T, T, 64 - bits - exponent);
        self.a.shift(SRLI, T, T, 64 - exponent);
        self.a.rri(ADDI, U, ZERO, (1 << (exponent - 1)) - 1 + bits as i32);
        self.copy(d, x, Type::F64);
        self.a.branch(BGEU, T, U, whole);
        self.a.rr(if double { FCVT_L_D } else { FCVT_W_S }.rounding(mode), T, d);
        self.a.rr(if double { FCVT_D_L } else { FCVT_S_W }, F31, T);
        self.a.rrr(of(double, FSGNJ_S), d, F31, d);
        self.a.bind(whole);
    }
    pub fn float_cast(&mut self, v: Value, op: CastOp, from: Type, to: Type, a: Value) {
        use CastOp::*;
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        match op {
            FpExt => self.a.rr(FCVT_D_S, d, x),
            FpTrunc => self.a.rr(FCVT_S_D, d, x),
            SiToFp | UiToFp => self.int_to_float(op == SiToFp, from, to, d, x),
            FpToSi | FpToUi => self.float_to_int(op == FpToSi, from, to, d, x),
            _ => unreachable!(),
        }
    }
    fn int_to_float(&mut self, signed: bool, from: Type, to: Type, d: Reg, x: Reg) {
        let bits = from.scalar_bits();
        let mut s = x;
        if bits < 32 {
            self.extend(T, x, from, signed);
            s = T;
        }
        let form = match (to == Type::F64, bits == 64, signed) {
            (true, true, true) => FCVT_D_L,
            (true, true, false) => FCVT_D_LU,
            (true, false, true) => FCVT_D_W,
            (true, false, false) => FCVT_D_WU,
            (false, true, true) => FCVT_S_L,
            (false, true, false) => FCVT_S_LU,
            (false, false, true) => FCVT_S_W,
            (false, false, false) => FCVT_S_WU,
        };
        self.a.rr(form, d, s);
    }
    fn float_to_int(&mut self, signed: bool, from: Type, to: Type, d: Reg, x: Reg) {
        let double = from == Type::F64;
        let bits = to.scalar_bits();
        if bits == 1 {
            let one = if signed { -1.0f64 } else { 1.0 };
            self.float_bits(F31, double, if double { one.to_bits() } else { (one as f32).to_bits() as u64 });
            let (s, t) = if signed { (x, F31) } else { (F31, x) };
            return self.a.rrr(of(double, FLE_S), d, s, t);
        }
        let form = match (bits, signed) {
            (32, true) => FCVT_W_S,
            (32, false) => FCVT_WU_S,
            (_, true) => FCVT_L_S,
            (_, false) => FCVT_LU_S,
        };
        self.a.rr(one(double, form), d, x);
        if bits < 32 {
            if signed {
                self.clamp(d, -1 << (bits - 1), BLT);
                self.clamp(d, (1 << (bits - 1)) - 1, BGE);
            } else {
                self.clamp(d, (1 << bits) - 1, BGEU);
            }
        }
        self.a.rrr(of(double, FEQ_S), T, x, x);
        self.a.rrr(SUB, T, ZERO, T);
        self.a.rrr(AND, d, d, T);
    }
}
