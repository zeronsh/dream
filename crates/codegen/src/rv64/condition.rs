use super::{*, MInst};
use crate::isel::Isel;
use crate::mir::VReg;
use dream_ir::*;
use dream_rv64::imm::fits12;
use dream_rv64::op::*;

#[derive(Clone, Copy, Debug)]
pub enum Cnd {
    Is(Branch, VReg, VReg),
    Truth(VReg, bool),
    Known(bool),
}
impl Cnd {
    pub fn negate(self) -> Cnd {
        match self {
            Cnd::Is(o, x, y) => Cnd::Is(o.negate(), x, y),
            Cnd::Truth(v, yes) => Cnd::Truth(v, !yes),
            Cnd::Known(yes) => Cnd::Known(!yes),
        }
    }
}

const FURTHEST_ANDI: u32 = 10;

pub fn is_signed(k: Cc) -> bool {
    matches!(k, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge)
}
pub fn branch(k: Cc, x: VReg, y: VReg) -> Cnd {
    match k {
        Cc::Eq => Cnd::Is(BEQ, x, y),
        Cc::Ne => Cnd::Is(BNE, x, y),
        Cc::Slt => Cnd::Is(BLT, x, y),
        Cc::Sge => Cnd::Is(BGE, x, y),
        Cc::Sgt => Cnd::Is(BLT, y, x),
        Cc::Sle => Cnd::Is(BGE, y, x),
        Cc::Ult => Cnd::Is(BLTU, x, y),
        Cc::Uge => Cnd::Is(BGEU, x, y),
        Cc::Ugt => Cnd::Is(BLTU, y, x),
        Cc::Ule => Cnd::Is(BGEU, y, x),
    }
}

impl Isel<'_, Rv64> {
    pub fn jump_if(&mut self, c: Cnd) {
        self.on(Op::Jcc, c, 0);
    }
    pub fn in_registers(&mut self, c: Cnd) -> Option<(Branch, VReg, VReg)> {
        Some(match c {
            Cnd::Is(o, x, y) => (o, x, y),
            Cnd::Truth(v, yes) => (if yes { BNE } else { BEQ }, v, self.int(0)),
            Cnd::Known(_) => return None,
        })
    }
    pub fn on(&mut self, op: Op, c: Cnd, imm: i32) {
        let flags = if op == Op::TrapIf { MInst::EFFECT } else { 0 };
        let i = MInst { imm, flags, ..MInst::new(op, 8) };
        match self.in_registers(c) {
            Some((o, x, y)) => {
                let uses = [self.or_zero(x), self.or_zero(y)];
                self.push(MInst { vop: Code(o.0), ..i }, &[], &uses);
            }
            None if matches!(c, Cnd::Known(true)) => self.push(MInst { sub: ALWAYS, ..i }, &[], &[]),
            None => {}
        }
    }
    pub fn trap_on(&mut self, c: Cnd, code: TrapCode) {
        if let Cnd::Known(false) = c {
            return;
        }
        let t = self.trap(code);
        self.on(Op::TrapIf, c, t);
    }

    fn known(&self, v: VReg) -> Option<i64> {
        match self.out.remat(v) {
            Some(Remat::Int(c)) => Some(c),
            _ => None,
        }
    }
    pub fn set_from(&mut self, c: Cnd, d: VReg) {
        let (o, x, y) = match c {
            Cnd::Known(yes) => {
                let k = self.int(yes as i64);
                return self.copy(d, k);
            }
            Cnd::Truth(v, true) => return self.copy(d, v),
            Cnd::Truth(v, false) => return self.rri(XORI, d, v, 1),
            Cnd::Is(o, x, y) => (o, x, y),
        };
        if matches!(o, BEQ | BNE) {
            let (x, y) = if self.known(x).is_some() { (y, x) } else { (x, y) };
            let mut s = x;
            if self.known(y) != Some(0) {
                s = self.gpr();
                match self.known(y).filter(|c| fits12(c.wrapping_neg())) {
                    Some(c) => self.rri(ADDI, s, x, -c),
                    None => self.rrr(XOR, s, x, y),
                }
            }
            return if o == BEQ { self.rri(SLTIU, d, s, 1) } else { self.from_zero(SLTU, d, s) };
        }
        let signed = matches!(o, BLT | BGE);
        let below = matches!(o, BLT | BLTU);
        let (less, with) = if signed { (SLT, SLTI) } else { (SLTU, SLTIU) };
        let turned = |s: &mut Self, make: &mut dyn FnMut(&mut Self, VReg)| {
            let t = s.gpr();
            make(s, t);
            s.rri(XORI, d, t, 1);
        };
        if let Some(c) = self.known(y).filter(|c| fits12(*c) && *c != 0) {
            return if below { self.rri(with, d, x, c) } else { turned(self, &mut |s, t| s.rri(with, t, x, c)) };
        }
        if let Some(c) = self.known(x).filter(|c| fits12(c.wrapping_add(1)) && (signed || *c != -1) && !(below && *c == 0)) {
            return if below { turned(self, &mut |s, t| s.rri(with, t, y, c + 1)) } else { self.rri(with, d, y, c + 1) };
        }
        if below { self.rrr(less, d, x, y) } else { turned(self, &mut |s, t| s.rrr(less, t, x, y)) }
    }

    pub fn bit(&mut self, v: Value, at: u32, set: bool) -> Cnd {
        let word = self.ty(v).scalar_bits() == 32;
        let x = self.reg(v);
        let zero = self.int(0);
        if at == 63 || word && at == 31 {
            return Cnd::Is(if set { BLT } else { BGE }, x, zero);
        }
        let t = self.gpr();
        if at <= FURTHEST_ANDI {
            self.rri(ANDI, t, x, 1 << at);
            return if at == 0 { Cnd::Truth(t, set) } else { Cnd::Is(if set { BNE } else { BEQ }, t, zero) };
        }
        self.by(SLLI, t, x, 63 - at);
        Cnd::Is(if set { BLT } else { BGE }, t, zero)
    }
    pub fn take_bit(&mut self, d: VReg, v: Value, at: u32) {
        let x = self.reg(v);
        let word = self.ty(v).scalar_bits() == 32;
        match at {
            0 => self.rri(ANDI, d, x, 1),
            63 => self.by(SRLI, d, x, 63),
            31 if word => self.by(SRLIW, d, x, 31),
            _ if self.has(Feature::Zbs) => self.by(BEXTI, d, x, at),
            _ => {
                let t = self.gpr();
                self.by(SRLI, t, x, at);
                self.rri(ANDI, d, t, 1);
            }
        }
    }

    fn compares(&self, v: Value) -> bool {
        matches!(self.def(v), Some(Inst::Cmp(..) | Inst::Fcmp(..)))
    }
    fn keep_operands(&mut self, v: Value) {
        if (self.needed(v) || !self.single(v))
            && let Some(op) = self.def(v)
        {
            let f = self.f;
            f.operands(&op, |x| _ = self.reg(x));
        }
    }
    pub fn cond(&mut self, v: Value) -> Cnd {
        if self.needed(v) && !matches!(self.def(v), Some(Inst::Cmp(..) | Inst::Iconst(..))) {
            return self.truth(v);
        }
        if matches!(self.def(v), Some(Inst::Un(UnOp::Not, _) | Inst::Bin(BinOp::Xor, ..) | Inst::Cmp(..) | Inst::Fcmp(..))) {
            self.keep_operands(v);
        }
        match self.def(v) {
            Some(Inst::Iconst(_, k)) => return Cnd::Known(k & 1 != 0),
            Some(Inst::Cmp(k, a, b)) if self.compares(v) => {
                self.mark_folding(v);
                return self.compare(k, a, b);
            }
            Some(Inst::Fcmp(k, a, b)) => {
                self.mark_folding(v);
                return self.fcompare(k, a, b);
            }
            Some(Inst::Un(UnOp::Not, a)) => {
                self.mark_folding(v);
                return self.cond(a).negate();
            }
            Some(Inst::Bin(BinOp::Xor, a, b)) if self.iconst(b).is_some_and(|k| k & 1 != 0) => {
                self.mark_folding(v);
                return self.cond(a).negate();
            }
            Some(Inst::Cast(CastOp::Trunc, _, a)) => {
                if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, n)) = self.def(a)
                    && let Some(n) = self.iconst(n).filter(|n| (0..self.ty(x).scalar_bits() as i64).contains(n))
                {
                    return self.bit(x, n as u32, true);
                }
                return self.bit(a, 0, true);
            }
            _ => {}
        }
        if let Def::Inst(i, _) = self.f.values[v].def
            && let Some(k) = self.sink_outcome(i, v)
        {
            return k;
        }
        self.truth(v)
    }
    fn truth(&mut self, v: Value) -> Cnd {
        if self.ty(v) != Type::B1 {
            return self.bit(v, 0, true);
        }
        Cnd::Truth(self.reg(v), true)
    }
    fn sink_outcome(&mut self, i: InstId, v: Value) -> Option<Cnd> {
        let first = self.f.insts[i].first;
        match self.f.insts[i].op {
            Inst::Ovf(o, a, b) if v.0 == first.0 + 1 && self.can_sink(i) => {
                self.mark_done(i);
                Some(self.overflows(o, a, b, first))
            }
            Inst::CmpXchg(p, e, n, o) if v.0 == first.0 + 1 && self.can_sink_effect(i) => {
                self.mark_done(i);
                Some(self.cmpxchg(first, p, e, n, o))
            }
            Inst::MemEq(a, b, n) if self.can_sink_effect(i) && self.single(v) => {
                self.mark_done(i);
                Some(self.mem_eq(a, b, n))
            }
            _ => None,
        }
    }

    pub fn compare(&mut self, k: Cc, a: Value, b: Value) -> Cnd {
        if self.iconst(a).is_some() && self.iconst(b).is_none() {
            return self.compare(k.swap(), b, a);
        }
        let ty = self.ty(a);
        let bits = ty.scalar_bits();
        let k = if bits == 1 && is_signed(k) { k.swap().unsigned() } else { k };
        let signed = is_signed(k);
        let Some(c) = self.iconst(b) else {
            if matches!(k, Cc::Eq | Cc::Ne) && matches!(bits, 8 | 16) && !(self.upper_zero(a) && self.upper_zero(b)) {
                let (x, y, t) = (self.reg(a), self.reg(b), self.gpr());
                self.rrr(XOR, t, x, y);
                return self.low_bits_are(k, t, bits);
            }
            let (x, y) = (self.ext(a, signed), self.ext(b, signed));
            return branch(k, x, y);
        };
        let c = match (bits, signed) {
            (64, _) => c,
            (32, _) => c as i32 as i64,
            (_, true) => c << (64 - bits) >> (64 - bits),
            _ => c & ((1 << bits) - 1),
        };
        let (k, c) = match (k, c) {
            (Cc::Ult, 0) => return Cnd::Known(false),
            (Cc::Uge, 0) => return Cnd::Known(true),
            (Cc::Ult, 1) => (Cc::Eq, 0),
            (Cc::Uge, 1) => (Cc::Ne, 0),
            (Cc::Ule, 0) => (Cc::Eq, 0),
            (Cc::Ugt, 0) => (Cc::Ne, 0),
            (Cc::Slt, 1) => (Cc::Sle, 0),
            (Cc::Sge, 1) => (Cc::Sgt, 0),
            (Cc::Sle, -1) => (Cc::Slt, 0),
            (Cc::Sgt, -1) => (Cc::Sge, 0),
            k => k,
        };
        if matches!(k, Cc::Eq | Cc::Ne) {
            return self.equal_to(k, a, c, bits);
        }
        if c == 0 && matches!(k, Cc::Slt | Cc::Sge) && matches!(bits, 8 | 16) && !self.upper_sign(a) {
            let (x, t, zero) = (self.reg(a), self.gpr(), self.int(0));
            self.by(SLLI, t, x, 64 - bits);
            return branch(k, t, zero);
        }
        let (x, y) = (self.ext(a, signed), self.int(c));
        branch(k, x, y)
    }
    fn low_bits_are(&mut self, k: Cc, x: VReg, bits: u32) -> Cnd {
        let (t, zero) = (self.gpr(), self.int(0));
        if bits == 8 { self.rri(ANDI, t, x, 255) } else { self.by(SLLI, t, x, 64 - bits) }
        branch(k, t, zero)
    }
    pub fn equal_to(&mut self, k: Cc, a: Value, c: i64, bits: u32) -> Cnd {
        let zero = self.int(0);
        if bits == 1 {
            return Cnd::Truth(self.reg(a), (c != 0) == (k == Cc::Eq));
        }
        if c == 0
            && let Some(Inst::Bin(BinOp::And, x, y)) = self.def(a)
            && self.single(a)
            && !self.needed(a)
            && let Some(m) = self.iconst(y)
        {
            let m = m as u64 & u64::MAX >> (64 - bits);
            if m.count_ones() == 1 {
                return self.bit(x, m.trailing_zeros(), k == Cc::Ne);
            }
            if m != 0 && m & m.wrapping_add(1) == 0 && !fits12(m as i64) {
                let (x, t) = (self.reg(x), self.gpr());
                self.by(SLLI, t, x, m.leading_zeros());
                return branch(k, t, zero);
            }
            if m != 0 && m >> m.trailing_zeros() == u64::MAX >> (64 - bits) >> m.trailing_zeros() && !fits12(self.word_of(m as i64, bits)) {
                let (at, t) = (m.trailing_zeros(), self.gpr());
                let x = self.ext(x, false);
                self.by(if bits == 32 { SRLIW } else { SRLI }, t, x, at);
                return branch(k, t, zero);
            }
        }
        if c == 0 && matches!(bits, 8 | 16) && !self.upper_zero(a) && !self.upper_sign(a) {
            let x = self.reg(a);
            return self.low_bits_are(k, x, bits);
        }
        let sign = matches!(bits, 8 | 16) && self.upper_sign(a) && !self.upper_zero(a);
        let x = self.ext(a, sign);
        let c = if sign { c << (64 - bits) >> (64 - bits) } else { c };
        let y = self.int(c);
        branch(k, x, y)
    }
    fn word_of(&self, m: i64, bits: u32) -> i64 {
        if bits == 32 { m as i32 as i64 } else { m }
    }

    pub fn select(&mut self, r: Value, k: Value, a: Value, b: Value) {
        let d = self.reg(r);
        let ty = self.ty(a);
        if ty.is_gpr() && self.select_without_choice(d, ty, k, a, b) {
            return;
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let c = self.cond(k);
        self.choose(d, c, x, y);
    }
    fn select_without_choice(&mut self, d: VReg, ty: Type, k: Value, a: Value, b: Value) -> bool {
        let known = |s: &Self, v: Value| {
            s.iconst(v).map(|c| match ty.scalar_bits() {
                1 => c & 1,
                ..=32 => c as i32 as i64,
                _ => c,
            })
        };
        if let (Some(x), Some(y)) = (known(self, a), known(self, b)) {
            let (yes, no, base) = (x.wrapping_sub(y), y.wrapping_sub(x), if ty == Type::I32 { ADDIW } else { ADDI });
            for (step, low, turned) in [(yes, y, false), (no, x, true)] {
                if step > 0 && (step as u64).is_power_of_two() && fits12(low) {
                    let c = self.cond(k);
                    let c = if turned { c.negate() } else { c };
                    let by = step.trailing_zeros();
                    let one = if by == 0 && low == 0 { d } else { self.gpr() };
                    self.set_from(c, one);
                    let mut t = one;
                    if by != 0 {
                        t = if low == 0 { d } else { self.gpr() };
                        self.by(if ty == Type::I32 { SLLIW } else { SLLI }, t, one, by);
                    }
                    if low != 0 {
                        self.rri(base, d, t, low);
                    }
                    return true;
                }
            }
        }
        for (v, other, turned) in [(a, b, false), (b, a, true)] {
            let step = match self.takes(v) {
                Some(Inst::Bin(BinOp::Add, x, k)) if x == other => self.iconst(k),
                Some(Inst::Bin(BinOp::Sub, x, k)) if x == other => self.iconst(k).map(i64::wrapping_neg),
                _ => None,
            };
            if let Some(step @ (1 | -1)) = step.filter(|_| ty != Type::B1) {
                let x = self.reg(other);
                let c = self.cond(k);
                let one = self.gpr();
                self.set_from(if turned { c.negate() } else { c }, one);
                let o = match (step, ty == Type::I32) {
                    (1, true) => ADDW,
                    (1, false) => ADD,
                    (_, true) => SUBW,
                    _ => SUB,
                };
                self.rrr(o, d, x, one);
                return true;
            }
        }
        let zicond = self.has(Feature::Zicond);
        for (v, other, turned) in [(a, b, false), (b, a, true)] {
            if known(self, other) == Some(0) {
                let x = self.reg(v);
                let c = self.cond(k);
                self.keep_if(d, if turned { c.negate() } else { c }, x);
                return true;
            }
        }
        if !zicond {
            return false;
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let c = self.cond(k);
        let Some((v, yes)) = self.outcome(c) else {
            self.choose(d, c, x, y);
            return true;
        };
        let (s, t) = (self.gpr(), self.gpr());
        let (first, second) = if yes { (CZERO_EQZ, CZERO_NEZ) } else { (CZERO_NEZ, CZERO_EQZ) };
        self.rrr(first, s, x, v);
        self.rrr(second, t, y, v);
        self.rrr(OR, d, s, t);
        true
    }
    fn outcome(&mut self, c: Cnd) -> Option<(VReg, bool)> {
        Some(match c {
            Cnd::Known(_) => return None,
            Cnd::Truth(v, yes) => (v, yes),
            Cnd::Is(o @ (BEQ | BNE), x, y) if self.known(y) == Some(0) => (x, o == BNE),
            Cnd::Is(BGE | BGEU, ..) if !matches!(c, Cnd::Is(_, x, _) if self.known(x).is_some()) => {
                let t = self.gpr();
                self.set_from(c.negate(), t);
                (t, false)
            }
            Cnd::Is(BEQ | BNE, x, y) => {
                let t = self.gpr();
                match self.known(y).filter(|c| fits12(c.wrapping_neg())) {
                    Some(c) => self.rri(ADDI, t, x, -c),
                    None => self.rrr(XOR, t, x, y),
                }
                (t, matches!(c, Cnd::Is(BNE, ..)))
            }
            _ => {
                let t = self.gpr();
                self.set_from(c, t);
                (t, true)
            }
        })
    }
    pub fn keep_if(&mut self, d: VReg, c: Cnd, x: VReg) {
        if let Cnd::Known(yes) = c {
            let from = if yes { x } else { self.int(0) };
            return self.copy(d, from);
        }
        if self.has(Feature::Zicond) {
            let (v, yes) = self.outcome(c).unwrap();
            return self.rrr(if yes { CZERO_EQZ } else { CZERO_NEZ }, d, x, v);
        }
        let (one, mask) = (self.gpr(), self.gpr());
        match c {
            Cnd::Truth(v, false) => self.rri(ADDI, mask, v, -1),
            Cnd::Is(BGE | BGEU, ..) => {
                self.set_from(c.negate(), one);
                self.rri(ADDI, mask, one, -1);
            }
            _ => {
                self.set_from(c, one);
                self.from_zero(SUB, mask, one);
            }
        }
        self.rrr(AND, d, x, mask);
    }
    pub fn choose(&mut self, d: VReg, c: Cnd, x: VReg, y: VReg) {
        let Some((o, s, t)) = self.in_registers(c) else {
            let from = if matches!(c, Cnd::Known(true)) { x } else { y };
            return self.copy(d, from);
        };
        if x == y {
            return self.copy(d, x);
        }
        let is_apart = |v: VReg| v != x && v != y;
        let uses = [s, t, x, y].map(|v| self.or_zero(v)).map(|o| if is_apart(o.v) && !o.has(Opnd::ZERO) { o.late() } else { o });
        self.push(MInst { vop: Code(o.0), ..MInst::new(Op::Choose, 8) }, &[Opnd::reg(d)], &uses);
    }
}
