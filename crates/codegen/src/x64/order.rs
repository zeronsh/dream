use super::X64;
use crate::isel::*;
use crate::mir::*;
use dream_ir::*;
use dream_x64::asm::{Alu, Cond};

const DEPTH: u32 = 5;

#[derive(Clone, Copy, PartialEq)]
enum At {
    Is(bool),
    Low(Value, bool),
}
impl At {
    fn not(self) -> At {
        match self {
            At::Is(b) => At::Is(!b),
            At::Low(v, b) => At::Low(v, !b),
        }
    }
    fn and(self, o: At) -> Option<At> {
        match (self, o) {
            (At::Is(false), _) | (_, At::Is(false)) => Some(At::Is(false)),
            (At::Is(true), x) | (x, At::Is(true)) => Some(x),
            (x, y) => (x == y).then_some(x),
        }
    }
    fn or(self, o: At) -> Option<At> {
        self.not().and(o.not()).map(At::not)
    }
}

#[derive(Clone, Copy)]
pub struct Order {
    less: Value,
    more: Value,
    low: Value,
    pub signed: bool,
    pub upright: bool,
}

impl Isel<'_, X64> {
    fn inner(&self, v: Value) -> bool {
        self.single(v) && !self.needed(v)
    }
    fn pairs(&self, v: Value, depth: u32, out: &mut Vec<(Value, Value)>) {
        match self.def(v) {
            Some(Inst::Cmp(_, a, b)) if self.ty(a).is_gpr() && self.ty(a) != Type::B1 => out.push((a, b)),
            Some(Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot, a, b)) if depth > 0 => {
                self.pairs(a, depth - 1, out);
                self.pairs(b, depth - 1, out);
            }
            Some(Inst::Un(UnOp::Not, a)) if depth > 0 => self.pairs(a, depth - 1, out),
            Some(Inst::Select(k, a, b)) if depth > 0 => [k, a, b].into_iter().for_each(|x| self.pairs(x, depth - 1, out)),
            _ => {}
        }
    }
    fn by_case(&self, v: Value, high: (Value, Value), signed: &mut Option<bool>, depth: u32) -> Option<[At; 3]> {
        let zip = |a: [At; 3], b: [At; 3], f: fn(At, At) -> Option<At>| Some([f(a[0], b[0])?, f(a[1], b[1])?, f(a[2], b[2])?]);
        let op = self.def(v)?;
        if let Inst::Iconst(_, k) = op {
            return Some([At::Is(k & 1 != 0); 3]);
        }
        if let Inst::Cmp(k, a, b) = op
            && ((a, b) == high || (b, a) == high)
        {
            let k = if (a, b) == high { k } else { k.swap() };
            let (cases, sign) = match k {
                Cc::Eq => ([false, true, false], None),
                Cc::Ne => ([true, false, true], None),
                Cc::Slt => ([true, false, false], Some(true)),
                Cc::Ult => ([true, false, false], Some(false)),
                Cc::Sle => ([true, true, false], Some(true)),
                Cc::Ule => ([true, true, false], Some(false)),
                Cc::Sgt => ([false, false, true], Some(true)),
                Cc::Ugt => ([false, false, true], Some(false)),
                Cc::Sge => ([false, true, true], Some(true)),
                Cc::Uge => ([false, true, true], Some(false)),
            };
            if sign.is_some() && signed.is_some_and(|s| Some(s) != sign) {
                return None;
            }
            *signed = signed.or(sign);
            return Some(cases.map(At::Is));
        }
        let mut below = vec![];
        self.pairs(v, depth, &mut below);
        let apart = !below.iter().any(|p| *p == high || (p.1, p.0) == high);
        let turned = matches!(op, Inst::Un(UnOp::Not, _)) || matches!(op, Inst::Bin(BinOp::Xor, _, b) if self.iconst(b).is_some());
        if apart && !turned {
            return Some([At::Low(v, true); 3]);
        }
        if depth == 0 || depth < DEPTH && !self.inner(v) {
            return None;
        }
        let mut part = |x: Value| self.by_case(x, high, signed, depth - 1);
        match op {
            Inst::Bin(BinOp::And, a, b) => zip(part(a)?, part(b)?, At::and),
            Inst::Bin(BinOp::AndNot, a, b) => zip(part(a)?, part(b)?.map(At::not), At::and),
            Inst::Bin(BinOp::Or, a, b) => zip(part(a)?, part(b)?, At::or),
            Inst::Bin(BinOp::Xor, a, b) if self.iconst(b).is_some_and(|k| k & 1 != 0) => Some(part(a)?.map(At::not)),
            Inst::Un(UnOp::Not, a) => Some(part(a)?.map(At::not)),
            Inst::Select(k, a, b) => {
                let (k, a, b) = (part(k)?, part(a)?, part(b)?);
                let one = |n: usize| match k[n] {
                    At::Is(true) => Some(a[n]),
                    At::Is(false) => Some(b[n]),
                    _ => None,
                };
                Some([one(0)?, one(1)?, one(2)?])
            }
            _ => None,
        }
    }

    pub fn order(&self, v: Value) -> Option<Order> {
        if self.ty(v) != Type::B1 || !matches!(self.def(v), Some(Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, ..) | Inst::Un(UnOp::Not, _) | Inst::Select(..))) {
            return None;
        }
        let mut pairs = vec![];
        self.pairs(v, DEPTH, &mut pairs);
        for (n, &(a, b)) in pairs.iter().enumerate() {
            if !pairs[n + 1..].iter().any(|p| *p == (a, b) || *p == (b, a)) {
                continue;
            }
            let mut signed = None;
            let Some([below, At::Low(low, straight), above]) = self.by_case(v, (a, b), &mut signed, DEPTH) else { continue };
            let (less, more) = match (below, above) {
                (At::Is(true), At::Is(false)) => (a, b),
                (At::Is(false), At::Is(true)) => (b, a),
                _ => continue,
            };
            if !self.carries(low) {
                continue;
            }
            let upright = self.sets_carry(low) == straight;
            let (less, more) = if upright { (less, more) } else { (more, less) };
            return Some(Order { less, more, signed: signed?, low, upright });
        }
        None
    }

    fn mark_order(&mut self, v: Value, o: &Order) {
        self.mark_folding(v);
        if v == o.low {
            return;
        }
        match self.def(v) {
            Some(Inst::Bin(_, a, b)) => [a, b].into_iter().for_each(|x| self.mark_order(x, o)),
            Some(Inst::Un(_, a)) => self.mark_order(a, o),
            Some(Inst::Select(k, a, b)) => [k, a, b].into_iter().for_each(|x| self.mark_order(x, o)),
            _ => {}
        }
    }
    pub fn compare_in_order(&mut self, v: Value, o: Order) -> u8 {
        self.mark_order(v, &o);
        let (bytes, signed) = (self.ty(o.less).bytes(), o.signed);
        let size = if bytes == 8 { 8 } else { 4 };
        let mut x = if bytes >= 4 { self.reg(o.less) } else { self.ext(o.less, signed) };
        if self.out.vregs[x].is_remat() {
            let held = self.gpr();
            self.copy(held, x);
            x = held;
        }
        let y = if bytes < 4 { Src::R(self.ext(o.more, signed)) } else { self.imm32(o.more).map_or_else(|| self.rm(o.more), Src::I) };
        let set = self.carry(o.low);
        debug_assert!(set == self.sets_carry(o.low));
        let t = self.gpr();
        self.alu_src(Alu::Sbb, size, t, x, y);
        self.use_flags();
        match (signed, o.upright) {
            (true, true) => Cond::L as u8,
            (true, false) => Cond::Ge as u8,
            (false, true) => Cond::B as u8,
            (false, false) => Cond::Ae as u8,
        }
    }
}
