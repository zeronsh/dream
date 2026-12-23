use super::address::load_form;
use super::condition::Cnd;
use super::{*, MInst};
use crate::mir::*;
use dream_ir::*;
use dream_rv64::op::*;

const fn of(double: bool, single: Rrr) -> Rrr {
    Rrr(single.0 | (double as u32) << 25)
}
const fn one(double: bool, single: Rr) -> Rr {
    Rr(single.0 | (double as u32) << 25)
}

impl Isel<'_, Rv64> {
    fn is_double(&self, v: Value) -> bool {
        self.ty(v) == Type::F64
    }
    fn negated(&self, v: Value) -> Option<Value> {
        match self.takes(v)? {
            Inst::Un(UnOp::FNeg, x) => Some(x),
            _ => None,
        }
    }
    pub fn fma(&mut self, r: Value, a: Value, b: Value, c: Value) {
        let d = self.reg(r);
        let product = [self.negated(a), self.negated(b)];
        let sum = self.negated(c);
        let form = match (product[0].is_some() != product[1].is_some(), sum.is_some()) {
            (false, false) => FMADD_S,
            (false, true) => FMSUB_S,
            (true, false) => FNMSUB_S,
            (true, true) => FNMADD_S,
        };
        let uses = [product[0].unwrap_or(a), product[1].unwrap_or(b), sum.unwrap_or(c)].map(|v| self.reg(v));
        self.rrrr(Rrrr(form.0 | (self.is_double(r) as u32) << 25), d, uses);
    }
    pub fn fcompare(&mut self, k: Fcc, a: Value, b: Value) -> Cnd {
        let double = self.is_double(a);
        let (x, y) = (self.reg(a), self.reg(b));
        let t = self.gpr();
        match k {
            Fcc::Eq | Fcc::Ne => self.rrr(of(double, FEQ_S), t, x, y),
            Fcc::Lt => self.rrr(of(double, FLT_S), t, x, y),
            Fcc::Le => self.rrr(of(double, FLE_S), t, x, y),
            Fcc::Gt => self.rrr(of(double, FLT_S), t, y, x),
            Fcc::Ge => self.rrr(of(double, FLE_S), t, y, x),
            Fcc::Ord | Fcc::Uno if a == b => self.rrr(of(double, FEQ_S), t, x, x),
            Fcc::Ord | Fcc::Uno => {
                let (s, u) = (self.gpr(), self.gpr());
                self.rrr(of(double, FEQ_S), s, x, x);
                self.rrr(of(double, FEQ_S), u, y, y);
                self.rrr(AND, t, s, u);
            }
        }
        Cnd::Truth(t, !matches!(k, Fcc::Ne | Fcc::Uno))
    }
    fn is_past_doubt(&self, o: BinOp, last: Value) -> bool {
        let Some(Inst::Fconst(ty, bits)) = self.def(last) else { return false };
        let sign = if ty == Type::F32 { bits as u32 >> 31 != 0 } else { bits >> 63 != 0 };
        let number = if ty == Type::F32 { f32::from_bits(bits as u32) as f64 } else { f64::from_bits(bits as u64) };
        !number.is_nan() && (number != 0.0 || sign == (o == BinOp::FMin))
    }
    fn is_number(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Bin(BinOp::FMin | BinOp::FMax, _, x)) => matches!(self.def(x), Some(Inst::Fconst(ty, bits)) if if ty == Type::F32 { !f32::from_bits(bits as u32).is_nan() } else { !f64::from_bits(bits as u64).is_nan() }),
            Some(Inst::Cast(CastOp::SiToFp | CastOp::UiToFp, ..)) => true,
            _ => false,
        }
    }
    pub fn float_bin(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let double = self.is_double(r);
        let d = self.reg(r);
        let form = match o {
            FAdd => FADD_S,
            FSub => FSUB_S,
            FMul => FMUL_S,
            FDiv => FDIV_S,
            FCopysign => match self.negated(b) {
                Some(b) => {
                    let (x, y) = (self.reg(a), self.reg(b));
                    return self.rrr(of(double, FSGNJN_S), d, x, y);
                }
                None => FSGNJ_S,
            },
            _ if self.is_past_doubt(o, b) => if o == FMin { FMIN_S } else { FMAX_S },
            _ => {
                let (x, y) = (self.reg(a), self.reg(b));
                let (s, t) = if o == FMin { (x, y) } else { (y, x) };
                let less = self.gpr();
                self.rrr(of(double, FLT_S), less, s, t);
                return self.choose(d, Cnd::Truth(less, true), x, y);
            }
        };
        let (x, y) = (self.reg(a), self.reg(b));
        self.rrr(of(double, form), d, x, y);
    }
    pub fn float_un(&mut self, r: Value, o: UnOp, a: Value) {
        use UnOp::*;
        let double = self.is_double(a);
        let (d, x) = (self.reg(r), self.reg(a));
        let mode = match o {
            FNeg => return self.rrr(of(double, FSGNJN_S), d, x, x),
            FAbs => return self.rrr(of(double, FSGNJX_S), d, x, x),
            FSqrt => return self.rr(one(double, FSQRT_S), d, x),
            FFloor => DOWN,
            FCeil => UP,
            FTrunc => TOWARD_ZERO,
            _ => NEAREST,
        };
        if self.has(Feature::Zfa) {
            return self.rr(one(double, FROUND_S).rounding(mode), d, x);
        }
        self.push(MInst { sub: mode as u8, ..MInst::new(Op::Round, if double { 8 } else { 4 }) }, &[Opnd::reg(d)], &[Opnd::reg(x)]);
    }
    pub fn float_cast(&mut self, d: VReg, o: CastOp, from: Type, to: Type, a: Value) {
        use CastOp::*;
        match o {
            Bitcast => {
                if let Some(am) = self.fold_load(a) {
                    return self.load_as(load_form(!to.is_gpr(), to.bytes()), d, am, MInst::READS);
                }
                let x = self.reg(a);
                let form = match (to.is_gpr(), to.bytes()) {
                    (true, 4) => FMV_X_W,
                    (true, _) => FMV_X_D,
                    (false, 4) => FMV_W_X,
                    (false, _) => FMV_D_X,
                };
                if to.is_gpr() == from.is_gpr() { self.copy(d, x) } else { self.rr(form, d, x) }
            }
            FpExt | FpTrunc => {
                let x = self.reg(a);
                self.rr(if o == FpExt { FCVT_D_S } else { FCVT_S_D }, d, x);
            }
            SiToFp | UiToFp => {
                let signed = o == SiToFp || from.scalar_bits() < 32 && from != Type::B1 || from == Type::I32 && self.upper_zero(a);
                let x = self.ext(a, o == SiToFp);
                if from == Type::B1 && o == SiToFp {
                    let t = self.gpr();
                    self.from_zero(SUB, t, x);
                    return self.rr(if to == Type::F64 { FCVT_D_W } else { FCVT_S_W }, d, t);
                }
                let form = match (to == Type::F64, from.scalar_bits() == 64, signed) {
                    (true, true, true) => FCVT_D_L,
                    (true, true, false) => FCVT_D_LU,
                    (true, false, true) => FCVT_D_W,
                    (true, false, false) => FCVT_D_WU,
                    (false, true, true) => FCVT_S_L,
                    (false, true, false) => FCVT_S_LU,
                    (false, false, true) => FCVT_S_W,
                    (false, false, false) => FCVT_S_WU,
                };
                self.rr(form, d, x);
            }
            FpToSi | FpToUi => self.to_int(d, o == FpToSi, from == Type::F64, to, a),
            _ => unreachable!("{o:?} from {from} to {to}"),
        }
    }
    fn to_int(&mut self, d: VReg, signed: bool, double: bool, to: Type, a: Value) {
        let bits = to.scalar_bits();
        let x = self.reg(a);
        if bits == 1 {
            let limit = if signed { -1.0f64 } else { 1.0 };
            let limit = if double { self.rodata(&limit.to_le_bytes()) } else { self.rodata(&(limit as f32).to_le_bytes()) };
            let (s, t) = if signed { (x, limit) } else { (limit, x) };
            return self.rrr(of(double, FLE_S), d, s, t);
        }
        let form = match (bits, signed) {
            (32, true) => FCVT_W_S,
            (32, false) => FCVT_WU_S,
            (64, true) => FCVT_L_S,
            (64, false) => FCVT_LU_S,
            (_, true) => FCVT_W_S,
            _ => FCVT_WU_S,
        };
        let mut v = self.gpr();
        self.rr(one(double, form), v, x);
        if bits < 32 {
            let mut limit = |s: &mut Self, o: BinOp, most: i64| {
                let (most, t) = (s.int(most), s.gpr());
                s.min_max(t, o, v, most);
                v = t;
            };
            if signed {
                limit(self, BinOp::SMax, -1 << (bits - 1));
                limit(self, BinOp::SMin, (1 << (bits - 1)) - 1);
            } else {
                limit(self, BinOp::UMin, (1 << bits) - 1);
            }
        }
        if self.is_number(a) {
            return self.copy(d, v);
        }
        let number = self.gpr();
        self.rrr(of(double, FEQ_S), number, x, x);
        self.keep_if(d, Cnd::Truth(number, true), v);
    }
}
