use crate::*;

pub const DEPTH: u32 = 12;

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Span {
    pub lo: f64,
    pub hi: f64,
    pub nan: bool,
}

impl Span {
    pub const ANY: Span = Span { lo: f64::NEG_INFINITY, hi: f64::INFINITY, nan: true };

    pub fn cut(self, o: Span) -> Span {
        Span { lo: self.lo.max(o.lo), hi: self.hi.min(o.hi), nan: self.nan && o.nan }
    }
    pub fn exact(c: f64) -> Span {
        if c.is_nan() { Span::ANY } else { Span { lo: c, hi: c, nan: false } }
    }
    pub fn join(self, o: Span) -> Span {
        Span { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi), nan: self.nan || o.nan }
    }
    fn of(points: &[f64], nan: bool) -> Span {
        if points.iter().any(|x| !x.is_finite()) {
            return Span::ANY;
        }
        let (lo, hi) = points.iter().fold((f64::INFINITY, f64::NEG_INFINITY), |(lo, hi), x| (lo.min(*x), hi.max(*x)));
        Span { lo, hi, nan }
    }
    fn bounded(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite()
    }
    pub fn holds(self, signed: bool, bits: u32) -> bool {
        let top = (1u128 << (bits - signed as u32)) as f64;
        let above = if signed { self.lo >= -top } else { self.lo > -1.0 };
        !self.nan && above && self.hi < top
    }
    pub fn below(self, bits: u32) -> bool {
        !self.nan && self.hi < (1u128 << (bits - 1)) as f64
    }
    pub fn whole(self, signed: bool, bits: u32) -> Option<(i64, i64)> {
        let fits = !self.nan && self.lo.abs() < 9e15 && self.hi.abs() < 9e15 && self.holds(signed, bits);
        fits.then_some((self.lo as i64, self.hi as i64))
    }
}

pub fn of_bits(ty: Type, bits: u64) -> f64 {
    if ty.scalar() == Type::F32 { f32::from_bits(bits as u32) as f64 } else { f64::from_bits(bits) }
}

pub fn chosen_limit(f: &Function, (c, a, b): (Value, Value, Value), number: impl Fn(Value) -> Option<f64>) -> Option<BinOp> {
    use BinOp::*;
    let Some(Inst::Fcmp(Fcc::Lt, x, y)) = f.def_inst(c) else { return None };
    let within = |low: Value, high: Value| number(low).zip(number(high)).is_some_and(|(l, h)| l <= h);
    let below = |low: Value, high: Value| number(low).zip(number(high)).is_some_and(|(l, h)| l < h);
    match one_limit(f, a) {
        Some((FMin, k, v)) if b == x && v == y && below(x, k) => return Some(FMax),
        Some((FMax, k, v)) if b == y && v == x && below(k, y) => return Some(FMin),
        _ => {}
    }
    match one_limit(f, b) {
        Some((FMin, k, v)) if a == y && v == x && within(y, k) => Some(FMax),
        Some((FMax, k, v)) if a == x && v == y && within(k, x) => Some(FMin),
        _ => None,
    }
}

fn one_limit(f: &Function, v: Value) -> Option<(BinOp, Value, Value)> {
    match f.def_inst(v)? {
        Inst::Bin(op @ (BinOp::FMin | BinOp::FMax), a, b) => Some((op, a, b)),
        Inst::Select(c, a, b) => match f.def_inst(c)? {
            Inst::Fcmp(Fcc::Lt, x, y) if (x, y) == (a, b) => Some((BinOp::FMin, a, b)),
            Inst::Fcmp(Fcc::Lt, x, y) if (x, y) == (b, a) => Some((BinOp::FMax, a, b)),
            _ => None,
        },
        _ => None,
    }
}

pub fn span(f: &Function, v: Value) -> Span {
    within(f, v, DEPTH, &|_, _| None)
}

pub fn within(f: &Function, v: Value, depth: u32, told: &dyn Fn(Value, u32) -> Option<Span>) -> Span {
    if let Some(s) = told(v, depth) {
        return s;
    }
    let (Some(op), true) = (f.def_inst(v), depth > 0) else { return Span::ANY };
    let ty = f.ty(v);
    let single = ty.scalar() == Type::F32;
    let fit = |x: f64| if single { x as f32 as f64 } else { x };
    let at = |x: Value| within(f, x, depth - 1, told);
    match op {
        Inst::Fconst(t, bits) => Span::exact(of_bits(t, bits)),
        Inst::Vconst(t, c) if t.is_float() => {
            let lanes = f.consts[c].chunks(t.scalar_bytes() as usize).map(|l| {
                let mut bytes = [0; 8];
                bytes[..l.len()].copy_from_slice(l);
                Span::exact(of_bits(t, u64::from_le_bytes(bytes)))
            });
            lanes.reduce(Span::join).unwrap_or(Span::ANY)
        }
        Inst::Splat(_, x) | Inst::Extract(x, _) if f.ty(x).is_float() => at(x),
        Inst::Shuffle(x, y, _) if f.ty(x).is_float() => at(x).join(at(y)),
        Inst::Select(_, x, y) if ty.is_float() => at(x).join(at(y)),
        Inst::Bin(o @ (BinOp::FMin | BinOp::FMax), x, y) => {
            let (x, y) = (at(x), at(y));
            let mut r = Span { nan: y.nan, ..x.join(y) };
            if o == BinOp::FMin {
                r.hi = if x.nan { y.hi } else { x.hi.min(y.hi) };
            } else {
                r.lo = if x.nan { y.lo } else { x.lo.max(y.lo) };
            }
            r
        }
        Inst::Bin(BinOp::FSub, x, y) if matches!(f.def_inst(y), Some(Inst::Un(UnOp::FFloor, z)) if z == x) => {
            let x = at(x);
            Span { lo: 0.0, hi: 1.0, nan: x.nan || !x.bounded() }
        }
        Inst::Bin(o @ (BinOp::FAdd | BinOp::FSub | BinOp::FMul), x, y) => {
            let (x, y) = (at(x), at(y));
            if !x.bounded() || !y.bounded() {
                return Span::ANY;
            }
            let with = |a: f64, b: f64| {
                let (p, q) = (a as f32, b as f32);
                match o {
                    BinOp::FAdd => if single { (p + q) as f64 } else { a + b },
                    BinOp::FSub => if single { (p - q) as f64 } else { a - b },
                    _ => if single { (p * q) as f64 } else { a * b },
                }
            };
            Span::of(&[with(x.lo, y.lo), with(x.lo, y.hi), with(x.hi, y.lo), with(x.hi, y.hi)], x.nan || y.nan)
        }
        Inst::Bin(BinOp::FDiv, x, y) => {
            let (x, y) = (at(x), at(y));
            if !x.bounded() || !y.bounded() || y.lo <= 0.0 && y.hi >= 0.0 {
                return Span::ANY;
            }
            let with = |a: f64, b: f64| if single { (a as f32 / b as f32) as f64 } else { a / b };
            Span::of(&[with(x.lo, y.lo), with(x.lo, y.hi), with(x.hi, y.lo), with(x.hi, y.hi)], x.nan || y.nan)
        }
        Inst::Un(UnOp::FSqrt, x) => {
            let x = at(x);
            let root = |x: f64| if single { (x.max(0.0) as f32).sqrt() as f64 } else { x.max(0.0).sqrt() };
            Span { lo: root(x.lo), hi: root(x.hi), nan: x.nan || x.lo < 0.0 }
        }
        Inst::Un(o @ (UnOp::FNeg | UnOp::FAbs | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound), x) => {
            let x = at(x);
            let (lo, hi) = match o {
                UnOp::FNeg => (-x.hi, -x.lo),
                UnOp::FAbs => (if x.lo <= 0.0 && x.hi >= 0.0 { 0.0 } else { x.lo.abs().min(x.hi.abs()) }, x.lo.abs().max(x.hi.abs())),
                UnOp::FFloor => (x.lo.floor(), x.hi.floor()),
                UnOp::FCeil => (x.lo.ceil(), x.hi.ceil()),
                UnOp::FTrunc => (x.lo.trunc(), x.hi.trunc()),
                _ => (x.lo.round_ties_even(), x.hi.round_ties_even()),
            };
            Span { lo, hi, nan: x.nan }
        }
        Inst::Cast(CastOp::FpExt | CastOp::FpTrunc, _, x) => {
            let x = at(x);
            Span { lo: fit(x.lo), hi: fit(x.hi), nan: x.nan }
        }
        Inst::Cast(o @ (CastOp::SiToFp | CastOp::UiToFp), _, x) => {
            let bits = f.ty(x).scalar_bits();
            let (lo, hi) = match f.def_inst(x) {
                Some(Inst::Cast(CastOp::Zext, _, n)) => (0.0, (1u128 << f.ty(n).scalar_bits()) as f64 - 1.0),
                _ if o == CastOp::SiToFp => (-((1u128 << (bits - 1)) as f64), (1u128 << (bits - 1)) as f64),
                _ => (0.0, (1u128 << bits) as f64),
            };
            Span { lo: fit(lo), hi: fit(hi), nan: false }
        }
        _ => Span::ANY,
    }
}
