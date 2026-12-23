use super::X64;
use crate::isel::*;
use crate::mir::*;
use dream_ir::*;
use dream_x64::asm::{Vop, vop};

const DEPTH: u32 = 6;

impl Isel<'_, X64> {
    pub fn narrow_in_one(&mut self, r: Value, to: Type, a: Value) -> bool {
        let (fb, tb) = (self.ty(a).scalar_bytes(), to.scalar_bytes());
        if self.wide || fb != 2 * tb || tb > 2 || to.bytes() < 8 || to.scalar() == Type::B1 {
            return false;
        }
        if let Some((x, y)) = self.rounded_mean(a, to) {
            let w = self.width(to);
            for k in 0..self.parts_of(to) {
                let (d, x, y) = (self.part(r, k), self.part(x, k), self.part(y, k));
                self.v3(if tb == 1 { vop::VPAVGB } else { vop::VPAVGW }, w, d, x, y);
            }
            return true;
        }
        let Some((op, sources)) = self.packed(tb, &[a]) else { return false };
        for k in 0..self.parts_of(to) {
            let d = self.part(r, k);
            if to.bytes() >= 32 {
                let (p, q) = (self.part(sources[0], 2 * k), self.part(sources[0], 2 * k + 1));
                self.pack_in_order(op, d, p, q);
                continue;
            }
            let low = self.part(sources[0], 0);
            let high = if to.bytes() == 16 { self.high_half(low) } else { low };
            self.v3(op, 16, d, low, high);
        }
        true
    }
    pub fn narrow_both(&mut self, r: Value, a: Value, b: Value, m: ConstId) -> bool {
        let Some((x, y)) = self.both_narrowed(a, b, m) else { return false };
        let to = self.ty(r);
        if self.wide || to.bytes() < 16 {
            return false;
        }
        let tb = to.scalar_bytes();
        let known = self.packed(tb, &[x, y]);
        if known.is_none() && to.bytes() < 32 {
            return false;
        }
        let (op, sources) = known.clone().unwrap_or((if tb == 1 { vop::VPACKUSWB } else { vop::VPACKUSDW }, vec![x, y]));
        let mut parts: Vec<VReg> = vec![];
        for x in sources {
            parts.extend((0..self.parts_of(self.ty(x))).map(|k| self.part(x, k)));
        }
        if known.is_none() {
            let low: Vec<u8> = (0..32).map(|i| if i % (2 * tb) < tb { 255 } else { 0 }).collect();
            let low = self.rodata(&low);
            for p in &mut parts {
                let t = self.vec(32);
                self.v3(vop::VPAND, 32, t, *p, low);
                *p = t;
            }
        }
        for k in 0..self.parts_of(to) {
            let d = self.part(r, k);
            let (p, q) = (parts[2 * k as usize], parts[2 * k as usize + 1]);
            if to.bytes() >= 32 { self.pack_in_order(op, d, p, q) } else { self.v3(op, 16, d, p, q) }
        }
        true
    }
    fn pack_in_order(&mut self, op: Vop, d: VReg, p: VReg, q: VReg) {
        let t = self.vec(32);
        self.v3(op, 32, t, p, q);
        self.v2i(vop::VPERMQ, 32, d, t, 0b11_01_10_00);
    }
    fn both_narrowed(&self, a: Value, b: Value, m: ConstId) -> Option<(Value, Value)> {
        let ty = self.ty(a);
        let sb = ty.scalar_bytes();
        if sb > 2 || ty.scalar().is_float() || ty.scalar() == Type::B1 {
            return None;
        }
        let mask = &self.f.consts[m];
        if mask.len() != ty.lanes() as usize || !mask.iter().enumerate().all(|(i, l)| *l as usize == 2 * i) {
            return None;
        }
        let wide = |v: Value| match self.def(v) {
            Some(Inst::Cast(CastOp::Bitcast, _, x)) if self.ty(x) == Type::int_of_bytes(2 * sb).vec(ty.lanes() / 2) => Some(x),
            _ => None,
        };
        Some((wide(a)?, wide(b)?))
    }
    fn packed(&self, tb: u32, wide: &[Value]) -> Option<(Vop, Vec<Value>)> {
        let ranges: Vec<(i64, i64)> = wide.iter().map(|v| self.lane_range(*v, DEPTH)).collect();
        let most = (1i64 << (8 * tb)) - 1;
        let limits = [((0, most), [vop::VPACKUSWB, vop::VPACKUSDW]), ((-(most / 2) - 1, most / 2), [vop::VPACKSSWB, vop::VPACKSSDW])];
        let ((low, high), op) = limits.into_iter().find(|((low, high), _)| ranges.iter().all(|r| r.0 >= *low && r.1 <= *high))?;
        let clamped_again = |mut v: Value| {
            while let Some(Inst::Bin(o @ (BinOp::SMin | BinOp::SMax), x, y)) = self.def(v) {
                let limit = Some(if o == BinOp::SMin { high } else { low });
                v = if self.lane_const(y) == limit { x } else if self.lane_const(x) == limit { y } else { break };
            }
            v
        };
        Some((op[(tb == 2) as usize], wide.iter().map(|v| clamped_again(*v)).collect()))
    }
    pub fn clamped(&mut self, v: Value, tb: u32) -> Option<(Vop, VReg)> {
        let (fb, w) = (self.ty(v).scalar_bytes(), self.width(self.ty(v)));
        if !matches!((fb, tb), (2, 1) | (4, 1 | 2) | (8, 4)) {
            return None;
        }
        let limit = |s: &Self, v: Value, op: BinOp, c: i64| match s.def(v) {
            Some(Inst::Bin(o, x, y)) if o == op && s.lane_const(y) == Some(c) => Some(x),
            Some(Inst::Bin(o, x, y)) if o == op && s.lane_const(x) == Some(c) => Some(y),
            _ => None,
        };
        let most = (1i64 << (8 * tb)) - 1;
        let (low, high) = (-(most / 2) - 1, most / 2);
        let within = |s: &Self, low: i64, high: i64| {
            let above = limit(s, v, BinOp::SMax, low).and_then(|x| Some((limit(s, x, BinOp::SMin, high)?, None)));
            above.or_else(|| limit(s, v, BinOp::SMin, high).and_then(|x| Some((limit(s, x, BinOp::SMax, low)?, Some(x)))))
        };
        if let Some((x, _)) = within(self, low, high) {
            let op = match (fb, tb) {
                (2, _) => vop::VPMOVSWB_ST,
                (4, 1) => vop::VPMOVSDB_ST,
                (4, _) => vop::VPMOVSDW_ST,
                _ => vop::VPMOVSQD_ST,
            };
            return Some((op, self.reg(x)));
        }
        let op = match (fb, tb) {
            (2, _) => vop::VPMOVUSWB_ST,
            (4, 1) => vop::VPMOVUSDB_ST,
            (4, _) => vop::VPMOVUSDW_ST,
            _ => vop::VPMOVUSQD_ST,
        };
        if let Some(x) = limit(self, v, BinOp::UMin, most) {
            return Some((op, self.reg(x)));
        }
        let (x, positive) = within(self, 0, most)?;
        if let Some(p) = positive {
            return Some((op, self.reg(p)));
        }
        let x = self.reg(x);
        let (t, zero) = (self.vec(w), self.constant(Remat::Zero, w));
        let max = match fb {
            2 => vop::VPMAXSW,
            4 => vop::VPMAXSD,
            _ => vop::VPMAXSQ,
        };
        self.v3(max, w, t, x, zero);
        Some((op, t))
    }
    fn lane_const(&self, v: Value) -> Option<i64> {
        let bits = self.ty(v).scalar_bits();
        self.splat_const(v).map(|c| c << (64 - bits) >> (64 - bits))
    }
    fn rounded_mean(&self, v: Value, to: Type) -> Option<(Value, Value)> {
        let Some(Inst::Bin(BinOp::LShr, sum, by)) = self.def(v) else { return None };
        let Some(Inst::Bin(BinOp::Add, a, b)) = self.def(sum) else { return None };
        if self.splat_const(by) != Some(1) {
            return None;
        }
        let whole = |v: Value| match self.def(v) {
            Some(Inst::Cast(CastOp::Zext, _, x)) if self.ty(x) == to => Some(x),
            _ => None,
        };
        let with_one = |v: Value, other: Value| {
            let Some(Inst::Bin(BinOp::Add, p, q)) = self.def(v) else { return None };
            let p = if self.splat_const(q) == Some(1) { p } else if self.splat_const(p) == Some(1) { q } else { return None };
            Some((whole(p)?, whole(other)?))
        };
        let split = |one: Value, both: Value| {
            let Some(Inst::Bin(BinOp::Add, p, q)) = self.def(both).filter(|_| self.splat_const(one) == Some(1)) else { return None };
            Some((whole(p)?, whole(q)?))
        };
        with_one(a, b).or_else(|| with_one(b, a)).or_else(|| split(a, b)).or_else(|| split(b, a))
    }
    fn lane_range(&self, v: Value, depth: u32) -> (i64, i64) {
        use BinOp::*;
        let bits = self.ty(v).scalar_bits();
        let full = (-1i64 << (bits - 1), !(-1i64 << (bits - 1)));
        if bits > 32 || bits == 1 {
            return full;
        }
        if let Some(c) = self.lane_const(v) {
            return (c, c);
        }
        let Some(op) = self.def(v).filter(|_| depth > 0) else { return full };
        let of = |v: Value| self.lane_range(v, depth - 1);
        let both = |a: Value, b: Value, f: &dyn Fn((i64, i64), (i64, i64)) -> (i64, i64)| f(of(a), of(b));
        let fits = |r: (i64, i64)| if r.0 >= full.0 && r.1 <= full.1 { r } else { full };
        let by = |n: Value| self.lane_const(n).filter(|n| (0..bits as i64).contains(n));
        let positive = |a: Value, b: Value| Some((of(a), of(b))).filter(|(a, b)| a.0 >= 0 && b.0 >= 0);
        match op {
            Inst::Cast(CastOp::Zext, _, x) if self.ty(x).scalar() != Type::B1 => match of(x) {
                r if r.0 >= 0 => r,
                _ => (0, (1 << self.ty(x).scalar_bits()) - 1),
            },
            Inst::Cast(CastOp::Sext | CastOp::Trunc, _, x) if self.ty(x).scalar() != Type::B1 => fits(of(x)),
            Inst::Shuffle(a, b, m) => self.both_narrowed(a, b, m).map_or(full, |(x, y)| fits(either(of(x), of(y)))),
            Inst::Select(_, a, b) => both(a, b, &either),
            Inst::Bin(SMin, a, b) => both(a, b, &|a, b| (a.0.min(b.0), a.1.min(b.1))),
            Inst::Bin(SMax, a, b) => both(a, b, &|a, b| (a.0.max(b.0), a.1.max(b.1))),
            Inst::Bin(And | UMin, a, b) => match (of(a), of(b)) {
                (a, b) if a.0 >= 0 && b.0 >= 0 => (0, a.1.min(b.1)),
                (a, _) if a.0 >= 0 => (0, a.1),
                (_, b) if b.0 >= 0 => (0, b.1),
                _ => full,
            },
            Inst::Bin(UMax, a, b) => positive(a, b).map_or(full, |(a, b)| (a.0.max(b.0), a.1.max(b.1))),
            Inst::Bin(Or | Xor, a, b) => positive(a, b).map_or(full, |(a, b)| (0, i64::MAX >> ((a.1 | b.1 | 1).leading_zeros() - 1))),
            Inst::Bin(Add, a, b) => fits(both(a, b, &|a, b| (a.0 + b.0, a.1 + b.1))),
            Inst::Bin(Sub, a, b) => fits(both(a, b, &|a, b| (a.0 - b.1, a.1 - b.0))),
            Inst::Bin(Mul, a, b) => {
                let ((a, b), (c, d)) = (of(a), of(b));
                let ends = [a * c, a * d, b * c, b * d];
                fits((ends.into_iter().min().unwrap(), ends.into_iter().max().unwrap()))
            }
            Inst::Bin(LShr, a, n) => match (of(a), by(n)) {
                (r, Some(n)) if r.0 >= 0 => (r.0 >> n, r.1 >> n),
                (_, Some(n)) if n > 0 => (0, ((1i64 << bits) - 1) >> n),
                _ => full,
            },
            Inst::Bin(UMulHi, a, k) => {
                let whole = 1i64 << bits;
                let most = |v: Value| Some(of(v)).filter(|r| r.0 >= 0).map_or(whole - 1, |r| r.1);
                let k = self.lane_const(k).map_or(most(k), |k| k & (whole - 1));
                let high = (most(a) as i128 * k as i128 >> bits) as i64;
                fits((0, high))
            }
            Inst::Bin(AShr, a, n) => by(n).map_or(full, |n| both(a, a, &|a, _| (a.0 >> n, a.1 >> n))),
            _ => full,
        }
    }
}

fn either(a: (i64, i64), b: (i64, i64)) -> (i64, i64) {
    (a.0.min(b.0), a.1.max(b.1))
}
