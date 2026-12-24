use super::*;
use dream_ir::*;
use dream_rv64::op::*;

const EXPONENT_AT: u32 = 52;
const BIAS: i64 = 1023;
const PAIRS: u64 = 0x5555_5555_5555_5555;
const FOURS: u64 = 0x3333_3333_3333_3333;
const HALVES: u64 = 0x0f0f_0f0f_0f0f_0f0f;
const BYTES: u64 = 0x00ff_00ff_00ff_00ff;
const SHORTS: u64 = 0x0000_ffff_0000_ffff;
const ONES: u64 = 0x0101_0101_0101_0101;

impl Isel<'_, Rv64> {
    fn field(&mut self, all: u64, word: bool) -> VReg {
        self.int(if word { all as i32 as i64 } else { all as i64 })
    }
    pub fn count(&mut self, d: VReg, a: Value) {
        let x = self.ext(a, false);
        let word = self.ty(a).scalar_bits() <= 32;
        if self.has(Feature::Zbb) {
            return self.rr(if word { CPOPW } else { CPOP }, d, x);
        }
        let (down, sub, add) = if word { (SRLIW, SUBW, ADDW) } else { (SRLI, SUB, ADD) };
        let [p, f, h, o] = [PAIRS, FOURS, HALVES, ONES].map(|m| self.field(m, word));
        let [a, b, c, e, g, i, j, k, l, m] = [(); 10].map(|()| self.gpr());
        self.by(down, a, x, 1);
        self.rrr(AND, b, a, p);
        self.rrr(sub, c, x, b);
        self.by(down, e, c, 2);
        self.rrr(AND, g, e, f);
        self.rrr(AND, i, c, f);
        self.rrr(add, j, i, g);
        self.by(down, k, j, 4);
        self.rrr(add, l, j, k);
        self.rrr(AND, m, l, h);
        let n = self.gpr();
        self.rrr(if word { MULW } else { MUL }, n, m, o);
        self.by(down, d, n, if word { 24 } else { 56 });
    }
    fn exponent(&mut self, x: VReg) -> VReg {
        let (number, bits, e) = (self.vec(8), self.gpr(), self.gpr());
        self.rr(FCVT_D_LU.rounding(TOWARD_ZERO), number, x);
        self.rr(FMV_X_D, bits, number);
        self.by(SRLI, e, bits, EXPONENT_AT);
        e
    }
    pub fn leading_zeros(&mut self, d: VReg, a: Value) {
        let bits = self.ty(a).scalar_bits();
        if self.has(Feature::Zbb) {
            if bits >= 32 {
                let x = self.reg(a);
                return self.rr(if bits == 32 { CLZW } else { CLZ }, d, x);
            }
            let (x, t) = (self.ext(a, false), self.gpr());
            self.rr(CLZ, t, x);
            return self.rri(ADDI, d, t, bits as i64 - 64);
        }
        let x = self.reg(a);
        if bits == 64 {
            let e = self.exponent(x);
            let (most, t, limit) = (self.int(BIAS + 63), self.gpr(), self.int(64));
            self.rrr(SUB, t, most, e);
            return self.min_max(d, BinOp::UMin, t, limit);
        }
        let (high, below, some) = (self.gpr(), self.gpr(), self.gpr());
        self.by(SLLI, high, x, 64 - bits);
        self.by(SRLI, below, high, 63 - bits);
        self.rri(ORI, some, below, 1);
        let e = self.exponent(some);
        let most = self.int(BIAS + bits as i64);
        self.rrr(SUB, d, most, e);
    }
    pub fn trailing_zeros(&mut self, d: VReg, a: Value) {
        let bits = self.ty(a).scalar_bits();
        let mut x = self.reg(a);
        let zbb = self.has(Feature::Zbb);
        if zbb && bits >= 32 {
            return self.rr(if bits == 32 { CTZW } else { CTZ }, d, x);
        }
        if bits < 64 {
            let t = self.gpr();
            self.or_constant(true, t, x, 1 << bits);
            x = t;
        }
        if zbb {
            return self.rr(CTZ, d, x);
        }
        let (less, lowest) = (self.gpr(), self.gpr());
        self.from_zero(SUB, less, x);
        self.rrr(AND, lowest, x, less);
        let e = self.exponent(lowest);
        if bits < 64 {
            return self.rri(ADDI, d, e, -BIAS);
        }
        let (t, limit) = (self.gpr(), self.int(64));
        self.rri(ADDI, t, e, -BIAS);
        self.min_max(d, BinOp::UMin, t, limit);
    }
    fn exchange(&mut self, x: VReg, keeps: u64, by: u32, word: bool) -> VReg {
        let k = self.field(keeps, word);
        let [down, high, low, up, d] = [(); 5].map(|()| self.gpr());
        self.by(SRLI, down, x, by);
        self.rrr(AND, high, down, k);
        self.rrr(AND, low, x, k);
        self.by(if word { SLLIW } else { SLLI }, up, low, by);
        self.rrr(OR, d, high, up);
        d
    }
    fn halves_exchanged(&mut self, d: VReg, x: VReg, word: bool) {
        let by = if word { 16 } else { 32 };
        let (up, down) = (self.gpr(), self.gpr());
        self.by(if word { SLLIW } else { SLLI }, up, x, by);
        self.by(if word { SRLIW } else { SRLI }, down, x, by);
        self.rrr(OR, d, up, down);
    }
    pub fn turn_bytes(&mut self, d: VReg, a: Value) {
        let bits = self.ty(a).scalar_bits();
        let x = self.reg(a);
        if bits == 8 {
            return self.copy(d, x);
        }
        if self.has(Feature::Zbb) {
            if bits == 64 {
                return self.rr(REV8, d, x);
            }
            let t = self.gpr();
            self.rr(REV8, t, x);
            return self.by(SRAI, d, t, 64 - bits);
        }
        if bits == 16 {
            let [high, low, up] = [(); 3].map(|()| self.gpr());
            self.by(SLLI, high, x, 48);
            self.by(SRLI, low, high, 56);
            self.by(SLLI, up, x, 8);
            return self.rrr(OR, d, up, low);
        }
        let word = bits == 32;
        let mut t = self.exchange(x, BYTES, 8, word);
        if !word {
            t = self.exchange(t, SHORTS, 16, word);
        }
        self.halves_exchanged(d, t, word);
    }
    pub fn turn_bits(&mut self, d: VReg, a: Value) {
        let bits = self.ty(a).scalar_bits();
        let word = bits <= 32;
        let mut t = self.gpr();
        self.turn_bytes(t, a);
        for (keeps, by) in [(HALVES, 4), (FOURS, 2), (PAIRS, 1)] {
            t = self.exchange(t, keeps, by, word);
        }
        self.copy(d, t);
    }
}
