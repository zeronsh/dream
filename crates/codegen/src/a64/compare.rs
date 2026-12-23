use super::address::add_field;
use super::{*, MInst};
use crate::isel::alu_size;
use crate::mir::{Class, VReg};
use dream_a64::op::*;
use dream_a64::{Encode, imm};
use dream_ir::*;

#[derive(Clone, Copy, Debug)]
pub enum Cnd {
    Is(Cond),
    Zero { size: u8, reg: VReg, not: bool },
    Bit { reg: VReg, bit: u8, set: bool },
    Known(bool),
}
impl Cnd {
    pub fn negate(self) -> Cnd {
        match self {
            Cnd::Is(c) => Cnd::Is(c.negate()),
            Cnd::Zero { size, reg, not } => Cnd::Zero { size, reg, not: !not },
            Cnd::Bit { reg, bit, set } => Cnd::Bit { reg, bit, set: !set },
            Cnd::Known(b) => Cnd::Known(!b),
        }
    }
}

pub const ZERO: u8 = 16;
pub const NOT_ZERO: u8 = 17;
pub const CLEAR: u8 = 18;
pub const SET: u8 = 19;

pub fn cond_of(k: Cc) -> Cond {
    match k {
        Cc::Eq => Cond::Eq,
        Cc::Ne => Cond::Ne,
        Cc::Slt => Cond::Lt,
        Cc::Sle => Cond::Le,
        Cc::Sgt => Cond::Gt,
        Cc::Sge => Cond::Ge,
        Cc::Ult => Cond::Lo,
        Cc::Ule => Cond::Ls,
        Cc::Ugt => Cond::Hi,
        Cc::Uge => Cond::Hs,
    }
}
fn flags_for(c: Cond) -> u32 {
    match c {
        Cond::Eq | Cond::Le => 4,
        Cond::Hs | Cond::Hi => 2,
        Cond::Mi | Cond::Lt => 8,
        Cond::Vs => 1,
        _ => 0,
    }
}
pub fn is_signed(k: Cc) -> bool {
    matches!(k, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge)
}

#[derive(Clone, Copy)]
pub struct Under {
    when: Cond,
    otherwise: u32,
}

#[derive(Clone, Copy)]
pub struct Choice {
    ty: Type,
    d: VReg,
    t: Value,
    e: Value,
}

impl Isel<'_, A64> {
    pub fn jump_if(&mut self, c: Cnd) {
        self.on(Op::Jcc, c, 0);
    }
    pub fn on(&mut self, op: Op, c: Cnd, imm: i32) {
        let flags = if op == Op::TrapIf { MInst::EFFECT } else { 0 };
        let i = MInst { imm, flags, ..MInst::new(op, 8) };
        match c {
            Cnd::Is(c) => self.push(MInst { sub: c as u8, ..i }, &[], &[]),
            Cnd::Zero { size, reg, not } => self.push(MInst { sub: if not { NOT_ZERO } else { ZERO }, size, ..i }, &[], &[Opnd::reg(reg)]),
            Cnd::Bit { reg, bit, set } => self.push(MInst { sub: if set { SET } else { CLEAR }, disp: bit as i32, ..i }, &[], &[Opnd::reg(reg)]),
            Cnd::Known(true) => self.push(MInst { sub: ALWAYS, ..i }, &[], &[]),
            Cnd::Known(false) => {}
        }
    }
    pub fn trap_on(&mut self, c: Cnd, code: TrapCode) {
        if let Cnd::Known(false) = c {
            return;
        }
        let t = self.trap(code);
        self.on(Op::TrapIf, c, t);
    }

    pub fn in_flags(&mut self, c: Cnd) -> Cnd {
        match c {
            Cnd::Zero { size, reg, not } => {
                self.test(Kind::AluImm, word(|e| e.alu_imm12(SUBS, width_of(size), O, O, 0)), &[reg]);
                Cnd::Is(if not { Cond::Ne } else { Cond::Eq })
            }
            Cnd::Bit { reg, bit, set } => {
                self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, Width::X, O, O, imm::logical(1 << bit, 64).unwrap())), &[reg]);
                Cnd::Is(if set { Cond::Ne } else { Cond::Eq })
            }
            c => c,
        }
    }
    pub fn set_from(&mut self, c: Cnd, d: VReg) {
        match c {
            Cnd::Known(b) => {
                let k = self.int(b as i64);
                self.copy(d, k);
            }
            Cnd::Bit { reg, bit, set: true } => self.put(Kind::Bzhi, word(|e| e.field(UBFM, Width::X, O, O, bit as u32, 1)), d, &[reg]),
            c => {
                let Cnd::Is(c) = self.in_flags(c) else { unreachable!() };
                self.push(MInst { flags: TESTS, ..plain(Kind::Setcc, word(|e| e.cset(O, c))) }, &[Opnd::reg(d)], &[]);
            }
        }
    }

    pub fn spread_from(&mut self, c: Cnd, w: Width, d: VReg) {
        match c {
            Cnd::Known(b) => {
                let k = self.int(if w == Width::X { -(b as i64) } else { b as i64 * 0xffff_ffff });
                self.copy(d, k);
            }
            Cnd::Bit { reg, bit, set: true } if w == Width::X || bit < 32 => self.put(Kind::SignExtend, word(|e| e.field(SBFM, w, O, O, bit as u32, 1)), d, &[reg]),
            c => {
                let Cnd::Is(c) = self.in_flags(c) else { unreachable!() };
                self.push(MInst { flags: TESTS, ..plain(Kind::Setcc, word(|e| e.sel(CSINV, w, O, R::ZR, R::ZR, c.negate()))) }, &[Opnd::reg(d)], &[]);
            }
        }
    }

    fn compares(&self, v: Value) -> bool {
        matches!(self.def(v), Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if !self.ty(a).is_vector())
    }
    fn joins(&self, v: Value) -> bool {
        self.ty(v) == Type::B1 && matches!(self.def(v), Some(Inst::Bin(BinOp::And | BinOp::Or, x, y)) if self.last_part(x) || self.last_part(y))
    }
    fn last_part(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Cmp(_, a, b)) => !self.ty(a).is_vector() && self.iconst(a).is_none() && self.iconst(b) != Some(0) || !self.needed(v) && !self.ty(a).is_vector(),
            Some(Inst::Fcmp(_, a, _)) => !self.ty(a).is_vector(),
            _ => false,
        }
    }
    pub fn is_chain(&self, x: Value, y: Value) -> bool {
        self.last_part(x) && (self.compares(y) || self.joins(y)) || self.last_part(y) && (self.compares(x) || self.joins(x))
    }
    fn chain(&mut self, v: Value, negated: bool) -> Cnd {
        if self.joins(v) && !self.needed(v) && self.single(v)
            && let Some(Inst::Bin(o, x, y)) = self.def(v)
        {
            self.mark_folding(v);
            return self.join(o == BinOp::And, x, y, negated);
        }
        let c = if self.compares(v) { self.condition(v, None) } else { self.cond(v) };
        if negated { c.negate() } else { c }
    }
    pub fn join(&mut self, and: bool, x: Value, y: Value, negated: bool) -> Cnd {
        let (x, y) = if self.last_part(y) && !(self.last_part(x) && self.joins(y)) { (x, y) } else { (y, x) };
        let first = self.chain(x, !and);
        let first = match first {
            Cnd::Known(false) => return Cnd::Known(!and ^ negated),
            Cnd::Known(true) => {
                let c = self.condition(y, None);
                return if negated { c.negate() } else { c };
            }
            c => c,
        };
        let Cnd::Is(when) = self.in_flags(first) else { unreachable!() };
        let under = |c: Cond| Under { when, otherwise: flags_for(if and { c.negate() } else { c }) };
        let c = self.condition(y, Some(&under));
        if negated { c.negate() } else { c }
    }
    fn condition(&mut self, v: Value, under: Option<&dyn Fn(Cond) -> Under>) -> Cnd {
        self.keep_operands(v);
        self.mark_folding(v);
        match self.def(v) {
            Some(Inst::Cmp(k, a, b)) => self.compare(k, a, b, under),
            Some(Inst::Fcmp(k, a, b)) => self.fcompare(k, a, b, under),
            _ => unreachable!(),
        }
    }

    fn keep_operands(&mut self, v: Value) {
        if (self.needed(v) || !self.single(v))
            && let Some(op) = self.def(v)
        {
            let f = self.f;
            f.operands(&op, |x| {
                self.reg(x);
            });
        }
    }
    pub fn cond(&mut self, v: Value) -> Cnd {
        if self.needed(v) && !matches!(self.def(v), Some(Inst::Cmp(..) | Inst::Iconst(..))) {
            return self.truth(v);
        }
        if matches!(self.def(v), Some(Inst::Un(UnOp::Not, _) | Inst::Bin(BinOp::Xor, ..))) {
            self.keep_operands(v);
        }
        match self.def(v) {
            Some(Inst::Iconst(_, k)) => return Cnd::Known(k & 1 != 0),
            Some(Inst::Cmp(..) | Inst::Fcmp(..)) if self.compares(v) => return self.condition(v, None),
            Some(Inst::Un(UnOp::Not, a)) => {
                self.mark_folding(v);
                return self.cond(a).negate();
            }
            Some(Inst::Bin(BinOp::Xor, a, b)) if self.iconst(b) == Some(1) => {
                self.mark_folding(v);
                return self.cond(a).negate();
            }
            Some(Inst::Bin(o @ (BinOp::And | BinOp::Or), x, y)) if self.single(v) && self.joins(v) => {
                self.mark_folding(v);
                return self.join(o == BinOp::And, x, y, false);
            }
            Some(Inst::Cast(CastOp::Trunc, _, a)) => {
                if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, n)) = self.def(a)
                    && let Some(n) = self.iconst(n).filter(|n| (0..self.ty(x).scalar_bits() as i64).contains(n))
                {
                    return Cnd::Bit { reg: self.reg(x), bit: n as u8, set: true };
                }
                return Cnd::Bit { reg: self.reg(a), bit: 0, set: true };
            }
            _ => {}
        }
        if let Def::Inst(i, _) = self.f.values[v].def
            && let Some(k) = self.sink_flags(i, v)
        {
            return k;
        }
        self.truth(v)
    }
    fn truth(&mut self, v: Value) -> Cnd {
        Cnd::Bit { reg: self.reg(v), bit: 0, set: true }
    }

    fn sink_flags(&mut self, i: InstId, v: Value) -> Option<Cnd> {
        let first = self.f.insts[i].first;
        match self.f.insts[i].op {
            Inst::Ovf(o, a, b) if v.0 == first.0 + 1 => {
                if !self.can_sink(i) {
                    return None;
                }
                self.mark_done(i);
                Some(self.overflows(o, a, b, first))
            }
            Inst::Carry(subtracts, a, b, c) if v.0 == first.0 + 1 => {
                if !self.can_sink(i) {
                    return None;
                }
                self.mark_done(i);
                Some(self.add_with_carry(subtracts, a, b, c, first))
            }
            Inst::CmpXchg(p, e, n, o) if v.0 == first.0 + 1 => {
                if !self.can_sink_effect(i) {
                    return None;
                }
                self.mark_done(i);
                Some(self.cmpxchg(first, p, e, n, o))
            }
            Inst::MemEq(a, b, n) => {
                if !self.can_sink_effect(i) || !self.single(v) {
                    return None;
                }
                self.mark_done(i);
                Some(self.mem_eq(a, b, n))
            }
            _ => None,
        }
    }

    pub fn compare_imm(&mut self, size: u8, x: VReg, c: i64) {
        let w = width_of(size);
        match add_field(size, c) {
            Some((o, field)) => self.test(Kind::AluImm, word(|e| e.alu_imm12(if o == ADD { SUBS } else { ADDS }, w, O, O, field)), &[x]),
            None => {
                let k = self.int(if size == 4 { c as u32 as i64 } else { c });
                self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, k]);
            }
        }
    }

    pub fn compare(&mut self, k: Cc, a: Value, b: Value, under: Option<&dyn Fn(Cond) -> Under>) -> Cnd {
        if self.iconst(a).is_some() && self.iconst(b).is_none() {
            return self.compare(k.swap(), b, a, under);
        }
        let ty = self.ty(a);
        let bits = ty.scalar_bits();
        let k = if bits == 1 && is_signed(k) { k.swap() } else { k };
        let signed = is_signed(k) && bits > 1;
        let size = alu_size(ty);
        let c = self.iconst(b).map(|c| match (bits, signed) {
            (64, _) => c,
            (_, true) => c << (64 - bits) >> (64 - bits),
            _ => c & ((1 << bits) - 1),
        });
        let is = cond_of(k);
        if c == Some(0) && under.is_none() {
            match k {
                Cc::Ult => return Cnd::Known(false),
                Cc::Uge => return Cnd::Known(true),
                Cc::Eq | Cc::Ne | Cc::Ugt | Cc::Ule => return self.compare_zero(a, size, bits, matches!(k, Cc::Ne | Cc::Ugt)),
                Cc::Slt | Cc::Sge if bits > 1 => {
                    let reg = self.reg(a);
                    return Cnd::Bit { reg, bit: bits as u8 - 1, set: k == Cc::Slt };
                }
                _ => {}
            }
        }
        let w = width_of(size);
        if let Some(under) = under {
            let Under { when, otherwise } = under(is);
            let x = self.ext(a, signed);
            let i = |code: Code| MInst { disp: NO_RESULT, flags: SETS | TESTS, ..plain(Kind::Alu, code) };
            return match c {
                Some(c @ 0..=31) => {
                    self.push(i(word(|e| e.ccmp_imm(CCMP, w, O, c as u32, otherwise, when))), &[], &[Opnd::reg(x)]);
                    Cnd::Is(is)
                }
                Some(c @ -31..=-1) => {
                    self.push(i(word(|e| e.ccmp_imm(CCMN, w, O, -c as u32, otherwise, when))), &[], &[Opnd::reg(x)]);
                    Cnd::Is(is)
                }
                _ => {
                    let y = self.ext(b, signed);
                    self.push(i(word(|e| e.ccmp(CCMP, w, O, O, otherwise, when))), &[], &[Opnd::reg(x), Opnd::reg(y)]);
                    Cnd::Is(is)
                }
            };
        }
        if let Some(c) = c {
            if c == 0
                && size >= 4
                && bits >= 32
                && let Some(Inst::Bin(BinOp::And, x, y)) = self.def(a)
                && self.single(a)
                && !self.needed(a)
            {
                self.test_and(x, y, size);
                return Cnd::Is(is);
            }
            let x = self.ext(a, signed);
            self.compare_imm(size, x, c);
            return Cnd::Is(is);
        }
        let x = self.ext(a, signed);
        if bits < 32 && !(self.iconst(b).is_some() || !signed && self.upper_zero(b)) {
            let y = self.reg(b);
            let extend = match (bits, signed) {
                (16, true) => Extend::Sxth,
                (16, false) => Extend::Uxth,
                (_, true) => Extend::Sxtb,
                (_, false) => Extend::Uxtb,
            };
            self.test(Kind::Lea2, word(|e| e.alu_extend(SUBS, Width::W, O, O, O, extend, 0)), &[x, y]);
            return Cnd::Is(is);
        }
        if bits < 32 {
            let y = self.ext(b, signed);
            self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, y]);
            return Cnd::Is(is);
        }
        let (kind, code, y) = self.second(SUBS, w, b, true);
        self.test(kind, code, &[x, y]);
        Cnd::Is(is)
    }
    fn test_and(&mut self, x: Value, y: Value, size: u8) {
        let w = width_of(size);
        if let Some(c) = self.iconst(y)
            && let Some(field) = imm::logical(masked(c, size), w.bits())
        {
            let x = self.reg(x);
            return self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, w, O, O, field)), &[x]);
        }
        let x = self.reg(x);
        let (kind, code, y) = self.second(ANDS, w, y, false);
        self.test(kind, code, &[x, y]);
    }
    fn compare_zero(&mut self, a: Value, size: u8, bits: u32, not: bool) -> Cnd {
        if bits == 1 {
            let reg = self.reg(a);
            return Cnd::Bit { reg, bit: 0, set: not };
        }
        let is = Cnd::Is(if not { Cond::Ne } else { Cond::Eq });
        if let Some(Inst::Bin(BinOp::And, x, y)) = self.def(a)
            && self.single(a)
            && !self.needed(a)
        {
            match self.iconst(y) {
                Some(m) => {
                    let m = m as u64 & (u64::MAX >> (64 - bits));
                    if m.count_ones() == 1 {
                        let reg = self.reg(x);
                        return Cnd::Bit { reg, bit: m.trailing_zeros() as u8, set: not };
                    }
                    if let Some(field) = imm::logical(m, width_of(size).bits()) {
                        let x = self.reg(x);
                        self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, width_of(size), O, O, field)), &[x]);
                        return is;
                    }
                }
                None if bits >= 32 => {
                    self.test_and(x, y, size);
                    return is;
                }
                None => {}
            }
        }
        if bits >= 32
            && let Def::Inst(i, 0) = self.f.values[a].def
            && let Inst::Bin(BinOp::Add, x, k) = self.f.insts[i].op
            && let Some((o, field)) = self.iconst(k).and_then(|k| add_field(size, k))
            && self.can_sink(i)
        {
            self.mark_done(i);
            let (d, x) = (self.reg(a), self.reg(x));
            self.put(Kind::AluImm, word(|e| e.alu_imm12(if o == ADD { ADDS } else { SUBS }, width_of(size), O, O, field)), d, &[x]);
            self.group.last_mut().unwrap().flags |= SETS;
            return is;
        }
        if bits < 32 && !self.upper_zero(a) {
            let reg = self.reg(a);
            let field = imm::logical((1 << bits) - 1, 32).unwrap();
            self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, Width::W, O, O, field)), &[reg]);
            return is;
        }
        Cnd::Zero { size, reg: self.reg(a), not }
    }
    pub fn fcompare(&mut self, k: Fcc, a: Value, b: Value, under: Option<&dyn Fn(Cond) -> Under>) -> Cnd {
        let double = self.ty(a) == Type::F64;
        let is = super::float::fcc_cond(k);
        let x = self.reg(a);
        if let Some(under) = under {
            let Under { when, otherwise } = under(is);
            let y = self.reg(b);
            let code = word(|e| e.fccmp(double, V, V, otherwise, when));
            self.push(MInst { disp: NO_RESULT, flags: SETS | TESTS, ..plain(Kind::FComi, code) }, &[], &[Opnd::reg(x), Opnd::reg(y)]);
            return Cnd::Is(is);
        }
        if matches!(self.def(b), Some(Inst::Fconst(_, 0))) {
            self.test(Kind::FComi, word(|e| e.fcmp_zero(double, V)), &[x]);
        } else {
            let y = self.reg(b);
            self.test(Kind::FComi, word(|e| e.fcmp(double, V, V)), &[x, y]);
        }
        Cnd::Is(is)
    }

    pub fn select(&mut self, r: Value, k: Value, a: Value, b: Value) {
        let s = Choice { ty: self.ty(a), d: self.reg(r), t: a, e: b };
        self.prepare(&s);
        let siblings = self.sibling_selects(k, &[a, b]);
        let c = self.cond(k);
        let c = if matches!(c, Cnd::Known(_)) { c } else { self.in_flags(c) };
        for s in siblings {
            self.select_by(c, s);
        }
        self.select_by(c, s);
    }
    fn prepare(&mut self, s: &Choice) {
        for v in [s.t, s.e] {
            if self.stepped(v).is_none() && self.from_nothing(v).is_none() {
                self.reg(v);
            }
        }
    }
    fn sibling_selects(&mut self, k: Value, used: &[Value]) -> Vec<Choice> {
        const WINDOW: usize = 12;
        let mut found = vec![];
        if self.single(k) {
            return found;
        }
        let mut used = used.to_vec();
        let f = self.f;
        let insts = &f.blocks[self.cur].insts;
        let end = (self.root_pos as usize - 1).min(insts.len());
        for &i in insts[end.saturating_sub(WINDOW)..end].iter().rev() {
            let r = f.insts[i].first;
            let Inst::Select(c, a, b) = f.insts[i].op else { continue };
            if c != k || !self.needed(r) || used.contains(&r) || !self.can_sink(i) {
                continue;
            }
            self.mark_done(i);
            used.extend([a, b]);
            let s = Choice { ty: self.ty(a), d: self.reg(r), t: a, e: b };
            for v in [a, b] {
                self.reg(v);
            }
            found.push(s);
        }
        found
    }
    pub fn sink_selects(&mut self, k: Value) -> Vec<Choice> {
        self.sibling_selects(k, &[])
    }

    fn stepped(&self, v: Value) -> Option<(Sel, Value)> {
        if self.needed(v) || !self.single(v) || !self.ty(v).is_gpr() || self.ty(v) == Type::B1 {
            return None;
        }
        match self.def(v)? {
            Inst::Bin(BinOp::Add, x, k) if self.iconst(k) == Some(1) => Some((CSINC, x)),
            Inst::Bin(BinOp::Sub, x, k) if self.iconst(k) == Some(-1) => Some((CSINC, x)),
            Inst::Un(UnOp::Not, x) => Some((CSINV, x)),
            Inst::Bin(BinOp::Xor, x, k) if self.iconst(k) == Some(-1) => Some((CSINV, x)),
            Inst::Un(UnOp::Neg, x) => Some((CSNEG, x)),
            _ => None,
        }
    }
    fn from_nothing(&self, v: Value) -> Option<Sel> {
        let ty = self.ty(v);
        let k = self.constant_of(v).filter(|_| ty.is_gpr() && ty != Type::B1)?;
        let all = masked(-1, alu_size(ty));
        [(1, CSINC), (all, CSINV)].into_iter().find(|x| x.0 == masked(k, alu_size(ty))).map(|x| x.1)
    }
    pub fn select_by(&mut self, c: Cnd, s: Choice) {
        let Choice { ty, d, t, e } = s;
        let w = width(ty);
        let c = match c {
            Cnd::Known(yes) => {
                let s = self.reg(if yes { t } else { e });
                return if ty == Type::I32 { self.mov32(d, s) } else { self.copy(d, s) };
            }
            Cnd::Is(c) => c,
            _ => unreachable!("a condition of a select is in the flags"),
        };
        if !ty.is_gpr() {
            return self.select_vector(ty, d, t, e, c);
        }
        if let (Some(x), Some(y)) = (self.constant_of(t), self.constant_of(e)) {
            let next = |x: i64, y: i64| masked(x.wrapping_add(1), alu_size(ty)) == masked(y, alu_size(ty));
            let not = |x: i64, y: i64| masked(!x, alu_size(ty)) == masked(y, alu_size(ty));
            let found = [(next(y, x), CSINC, y, c.negate()), (next(x, y), CSINC, x, c), (not(y, x), CSINV, y, c.negate()), (not(x, y), CSINV, x, c)];
            if let Some(&(_, o, k, c)) = found.iter().find(|f| f.0 && f.2 == 0).or(found.iter().find(|f| f.0)) {
                let k = self.int(k);
                return self.put_if(Kind::Cmov, word(|m| m.sel(o, w, O, O, O, c)), d, &[k, k]);
            }
        }
        for (v, other, c) in [(e, t, c), (t, e, c.negate())] {
            if let Some((o, x)) = self.stepped(v) {
                let (x, y) = (self.reg(other), self.reg(x));
                return self.put_if(Kind::Cmov, word(|m| m.sel(o, w, O, O, O, c)), d, &[x, y]);
            }
        }
        for (v, other, c) in [(e, t, c), (t, e, c.negate())] {
            if let Some(o) = self.from_nothing(v).filter(|_| self.constant_of(other) != Some(0)) {
                let x = self.reg(other);
                return self.push(MInst { flags: TESTS, ..plain(Kind::Cmov, word(|m| m.sel(o, w, O, O, R::ZR, c))) }, &[Opnd::reg(d)], &[Opnd::reg(x)]);
            }
        }
        let (x, y) = (self.reg(t), self.reg(e));
        self.put_if(Kind::Cmov, word(|m| m.sel(CSEL, w, O, O, O, c)), d, &[x, y]);
    }
    fn constant_of(&self, v: Value) -> Option<i64> {
        let ty = self.ty(v);
        self.iconst(v).map(|c| if ty == Type::B1 { c & 1 } else if ty.bytes() < 8 { c as u32 as i64 } else { c })
    }
    fn select_vector(&mut self, ty: Type, d: VReg, t: Value, e: Value, c: Cond) {
        let (x, y) = (self.reg(t), self.reg(e));
        debug_assert!(self.out.class(d) == Class::Vec);
        if ty.bytes() <= 8 {
            return self.put_if(Kind::VBlendImm, word(|m| m.fcsel(true, V, V, V, c)), d, &[x, y]);
        }
        let (g, m) = (self.gpr(), self.vec(16));
        self.push(MInst { flags: TESTS, ..plain(Kind::Setcc, word(|m| m.sel(CSINV, Width::X, O, R::ZR, R::ZR, c.negate()))) }, &[Opnd::reg(g)], &[]);
        self.put(Kind::VBroadcastGpr, word(|m| m.dup(Arr::D2, V, O)), m, &[g]);
        self.choose_bits(d, m, x, y);
    }
    pub fn choose_bits(&mut self, d: VReg, mask: VReg, x: VReg, y: VReg) {
        let i = MInst { disp: CHANGED, imm: BY_MASK, ..plain(Kind::VBlendVar, word(|e| e.v3(BSL, Arr::B16, V, V, V))) };
        self.push(i, &[Opnd::tied(d, 0b111)], &[Opnd::reg(mask), Opnd::reg(x), Opnd::reg(y)]);
    }
}

pub const BY_MASK: i32 = 1;
pub fn masked(c: i64, size: u8) -> u64 {
    if size == 4 { c as u32 as u64 } else { c as u64 }
}

