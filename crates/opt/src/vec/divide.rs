use super::r#gen::Gen;
use super::plan::{Plan, Planner};
use dream_ir::*;

pub fn supported(f: &Function, op: Inst) -> bool {
    matches!(op, Inst::Bin(o, a, b) if by_known(f, o, b, f.ty(a)))
}

pub fn by_known(f: &Function, o: BinOp, d: Value, ty: Type) -> bool {
    let Some(d) = f.as_iconst(d) else { return false };
    if !matches!(ty, Type::I16 | Type::I32) {
        return false;
    }
    let bits = ty.scalar_bits();
    match o {
        BinOp::UDiv | BinOp::URem => unsigned(d, bits) > 1,
        BinOp::SDiv | BinOp::SRem => {
            let d = signed(d, bits);
            d.unsigned_abs() > 1 && d != -(1 << (bits - 1))
        }
        _ => false,
    }
}

fn unsigned(d: i64, bits: u32) -> u64 {
    d as u64 & ((1 << bits) - 1)
}
fn signed(d: i64, bits: u32) -> i64 {
    d << (64 - bits) >> (64 - bits)
}

struct Lanes<'g, 'a> {
    g: &'g mut Gen<'a>,
    ty: Type,
}

impl Lanes<'_, '_> {
    fn bits(&self) -> u32 {
        self.ty.scalar_bits()
    }
    fn bin(&mut self, o: BinOp, a: Value, b: Value) -> Value {
        self.g.ins(Inst::Bin(o, a, b))
    }
    fn by(&mut self, o: BinOp, a: Value, c: i64) -> Value {
        let c = self.g.splat_const(self.ty.scalar(), self.ty.lanes(), c);
        self.bin(o, a, c)
    }
    fn shift(&mut self, o: BinOp, a: Value, n: u32) -> Value {
        if n == 0 { a } else { self.by(o, a, n as i64) }
    }

    fn unsigned(&mut self, a: Value, d: u64) -> Value {
        use BinOp::*;
        let w = self.bits();
        if d.is_power_of_two() {
            return self.shift(LShr, a, d.trailing_zeros());
        }
        let (m, s) = multiplier(d, w);
        if m >> w == 0 {
            let h = self.by(UMulHi, a, m as i64);
            return self.shift(LShr, h, s);
        }
        let even = d.trailing_zeros();
        if even > 0 {
            let x = self.shift(LShr, a, even);
            let (m, s) = multiplier(d >> even, w - even);
            let (m, post) = if s >= even { (m, s - even) } else { (m << (even - s), 0) };
            let h = self.by(UMulHi, x, m as i64);
            return self.shift(LShr, h, post);
        }
        let h = self.by(UMulHi, a, (m - (1 << w)) as i64);
        let r = self.bin(Sub, a, h);
        let r = self.shift(LShr, r, 1);
        let r = self.bin(Add, r, h);
        self.shift(LShr, r, s - 1)
    }

    fn signed(&mut self, a: Value, d: i64) -> Value {
        use BinOp::*;
        let w = self.bits();
        let abs = d.unsigned_abs();
        let q = if abs.is_power_of_two() {
            let k = abs.trailing_zeros();
            let sign = self.shift(AShr, a, w - 1);
            let bias = self.shift(LShr, sign, w - k);
            let t = self.bin(Add, a, bias);
            self.shift(AShr, t, k)
        } else {
            let l = 64 - (abs - 1).leading_zeros();
            let m = (1u64 << (w - 1 + l)) / abs + 1;
            let h = self.by(SMulHi, a, signed(m as i64, w));
            let h = if m >> (w - 1) != 0 { self.bin(Add, h, a) } else { h };
            let h = self.shift(AShr, h, l - 1);
            let sign = self.shift(LShr, a, w - 1);
            self.bin(Add, h, sign)
        };
        if d < 0 { self.g.ins(Inst::Un(UnOp::Neg, q)) } else { q }
    }
}

pub fn dividends(pl: &mut Planner, p: &mut Plan) {
    let f = pl.function();
    for v in &p.need {
        let Some(Inst::Bin(BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem, a, d)) = f.def_inst(*v) else { continue };
        if f.as_iconst(d).is_none() {
            continue;
        }
        let bits = f.ty(a).scalar_bits();
        let (low, high) = pl.s.range(a, true);
        let most = if low >= 0 { high } else { pl.s.range(a, false).1 };
        if (0..(1i128 << bits) - 1).contains(&most) {
            p.dividends.insert(a, most as u64);
        }
    }
}

fn enough_for(d: u64, w: u32, most: u64) -> Option<(u64, u32)> {
    (0..w).find_map(|s| {
        let whole = 1u128 << (w + s);
        let m = whole.div_ceil(d as u128);
        (m >> w == 0 && (m * d as u128 - whole) * (most as u128) < whole).then_some((m as u64, s))
    })
}

fn multiplier(d: u64, n: u32) -> (u64, u32) {
    let l = 64 - (d - 1).leading_zeros();
    let top = 1u128 << (n + l);
    let (mut s, mut lo, mut hi) = (l, top / d as u128, (top + (1 << l)) / d as u128);
    while s > 0 && lo / 2 < hi / 2 {
        lo /= 2;
        hi /= 2;
        s -= 1;
    }
    (hi as u64, s)
}

pub(super) fn by_constant(g: &mut Gen, o: BinOp, a: Value, d: i64, most: Option<u64>) -> Value {
    let ty = g.f.ty(a);
    let bits = ty.scalar_bits();
    let is_signed = matches!(o, BinOp::SDiv | BinOp::SRem);
    let by = if is_signed { signed(d, bits) } else { unsigned(d, bits) as i64 };
    let limit = if is_signed { 1 << (bits - 1) } else { 1 << bits };
    let short = most.filter(|m| *m < limit && by > 0 && !(by as u64).is_power_of_two()).and_then(|m| enough_for(by as u64, bits, m));
    let mut l = Lanes { g, ty };
    let q = match o {
        _ if let Some((m, s)) = short => {
            let h = l.by(BinOp::UMulHi, a, m as i64);
            l.shift(BinOp::LShr, h, s)
        }
        BinOp::UDiv | BinOp::URem => l.unsigned(a, unsigned(d, bits)),
        _ => l.signed(a, signed(d, bits)),
    };
    if matches!(o, BinOp::URem | BinOp::SRem) {
        let p = l.by(BinOp::Mul, q, d);
        return l.bin(BinOp::Sub, a, p);
    }
    q
}
