use crate::fold::{mask, sext};
use dream_ir::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fact {
    pub zeros: u64,
    pub ones: u64,
    pub umin: u64,
    pub umax: u64,
    pub smin: i64,
    pub smax: i64,
}

fn low_mask_covering(v: u64) -> u64 {
    if v == 0 { 0 } else { u64::MAX >> v.leading_zeros() }
}

impl Fact {
    pub const EMPTY: Fact = Fact { zeros: u64::MAX, ones: u64::MAX, umin: u64::MAX, umax: 0, smin: i64::MAX, smax: i64::MIN };

    pub fn tracks(ty: Type) -> bool {
        ty.is_gpr()
    }
    const fn of_bits(w: u32) -> Fact {
        let m = u64::MAX >> (64 - w);
        Fact { zeros: !m, ones: 0, umin: 0, umax: m, smin: -1 << (w - 1), smax: (m >> 1) as i64 }
    }
    const TOPS: [Fact; 16] = {
        let mut all = [Fact::EMPTY; 16];
        let mut k = 0;
        while k < Type::NAMES.len() {
            all[k] = Fact::of_bits(Type(k as u8).scalar_bits());
            k += 1;
        }
        all
    };
    #[inline]
    fn top_of(ty: Type) -> &'static Fact {
        static TOPS: [Fact; 16] = Fact::TOPS;
        &TOPS[ty.scalar().0 as usize]
    }
    #[inline]
    pub fn top(ty: Type) -> Fact {
        *Fact::top_of(ty)
    }
    pub fn constant(ty: Type, v: u64) -> Fact {
        let w = ty.scalar_bits();
        let v = v & mask(w);
        let s = sext(v, w);
        Fact { zeros: !v, ones: v, umin: v, umax: v, smin: s, smax: s }
    }
    pub fn is_empty(&self) -> bool {
        self.umin > self.umax || self.smin > self.smax || self.zeros & self.ones != 0
    }
    pub fn as_const(&self) -> Option<u64> {
        (self.umin == self.umax).then_some(self.umin)
    }
    pub fn unsigned(ty: Type, umin: u64, umax: u64) -> Fact {
        Fact { umin, umax, ..Fact::top(ty) }.tighten(ty)
    }
    pub fn signed(ty: Type, smin: i64, smax: i64) -> Fact {
        Fact { smin, smax, ..Fact::top(ty) }.tighten(ty)
    }
    pub fn bits(ty: Type, zeros: u64, ones: u64) -> Fact {
        let t = Fact::top(ty);
        Fact { zeros: zeros | t.zeros, ones, ..t }.tighten(ty)
    }
    pub fn nonnegative(&self) -> bool {
        self.smin >= 0
    }
    pub fn possible(&self) -> u64 {
        !self.zeros
    }

    pub fn tighten(mut self, ty: Type) -> Fact {
        let top = Fact::top_of(ty);
        let m = top.umax;
        let sign = top.smin as u64 & m;
        let signed = |v: u64| (v ^ sign).wrapping_sub(sign) as i64;
        self.umin = self.umin.max(self.ones & m);
        self.umax = self.umax.min(!self.zeros & m);
        if self.ones & sign != 0 {
            self.smax = self.smax.min(-1);
        }
        if self.zeros & sign != 0 {
            self.smin = self.smin.max(0);
        }
        if self.smin >= 0 || self.smax < 0 {
            self.umin = self.umin.max(self.smin as u64 & m);
            self.umax = self.umax.min(self.smax as u64 & m);
        }
        if (self.umin ^ self.umax) & sign == 0 {
            self.smin = self.smin.max(signed(self.umin));
            self.smax = self.smax.min(signed(self.umax));
        }
        let differ = low_mask_covering(self.umin ^ self.umax);
        self.ones |= self.umin & !differ;
        self.zeros |= !self.umin & !differ;
        if self.is_empty() { Fact::EMPTY } else { self }
    }
    pub fn meet(&self, o: &Fact, ty: Type) -> Fact {
        Fact {
            zeros: self.zeros | o.zeros,
            ones: self.ones | o.ones,
            umin: self.umin.max(o.umin),
            umax: self.umax.min(o.umax),
            smin: self.smin.max(o.smin),
            smax: self.smax.min(o.smax),
        }
        .tighten(ty)
    }
    pub fn join(&self, o: &Fact) -> Fact {
        if self.is_empty() {
            return *o;
        }
        if o.is_empty() {
            return *self;
        }
        Fact {
            zeros: self.zeros & o.zeros,
            ones: self.ones & o.ones,
            umin: self.umin.min(o.umin),
            umax: self.umax.max(o.umax),
            smin: self.smin.min(o.smin),
            smax: self.smax.max(o.smax),
        }
    }

    pub fn trailing_zeros(&self) -> u32 {
        (!self.zeros).trailing_zeros()
    }

    pub fn compare(cc: Cc, a: &Fact, b: &Fact) -> Option<bool> {
        let lt = |amin, amax, bmin, bmax| if amax < bmin { Some(true) } else if amin >= bmax { Some(false) } else { None };
        match cc {
            Cc::Eq => {
                if a.umax < b.umin || b.umax < a.umin || a.smax < b.smin || b.smax < a.smin || a.ones & b.zeros != 0 || a.zeros & b.ones != 0 {
                    Some(false)
                } else if a.umin == a.umax && b.umin == b.umax {
                    Some(a.umin == b.umin)
                } else {
                    None
                }
            }
            Cc::Ne => Fact::compare(Cc::Eq, a, b).map(|r| !r),
            Cc::Ult => lt(a.umin, a.umax, b.umin, b.umax),
            Cc::Uge => Fact::compare(Cc::Ult, a, b).map(|r| !r),
            Cc::Ugt => Fact::compare(Cc::Ult, b, a),
            Cc::Ule => Fact::compare(Cc::Ult, b, a).map(|r| !r),
            Cc::Slt => {
                if a.smax < b.smin {
                    Some(true)
                } else if a.smin >= b.smax {
                    Some(false)
                } else {
                    None
                }
            }
            Cc::Sge => Fact::compare(Cc::Slt, a, b).map(|r| !r),
            Cc::Sgt => Fact::compare(Cc::Slt, b, a),
            Cc::Sle => Fact::compare(Cc::Slt, b, a).map(|r| !r),
        }
    }

    pub fn refine(&self, cc: Cc, b: &Fact, ty: Type) -> Fact {
        let mut r = *self;
        let empty = Fact::EMPTY;
        if self.is_empty() {
            return empty;
        }
        match cc {
            Cc::Eq => return self.meet(b, ty),
            Cc::Ne => {
                if let Some(c) = b.as_const() {
                    let s = b.smin;
                    if r.umin == c {
                        if r.umax == c {
                            return empty;
                        }
                        r.umin += 1;
                    }
                    if r.umax == c {
                        r.umax -= 1;
                    }
                    if r.smin == s {
                        if r.smax == s {
                            return empty;
                        }
                        r.smin += 1;
                    }
                    if r.smax == s {
                        r.smax -= 1;
                    }
                }
            }
            Cc::Ult if b.umax == 0 => return empty,
            Cc::Ult => r.umax = r.umax.min(b.umax - 1),
            Cc::Ule => r.umax = r.umax.min(b.umax),
            Cc::Ugt if b.umin == u64::MAX => return empty,
            Cc::Ugt => r.umin = r.umin.max(b.umin + 1),
            Cc::Uge => r.umin = r.umin.max(b.umin),
            Cc::Slt if b.smax == i64::MIN => return empty,
            Cc::Slt => r.smax = r.smax.min(b.smax - 1),
            Cc::Sle => r.smax = r.smax.min(b.smax),
            Cc::Sgt if b.smin == i64::MAX => return empty,
            Cc::Sgt => r.smin = r.smin.max(b.smin + 1),
            Cc::Sge => r.smin = r.smin.max(b.smin),
        }
        r.tighten(ty)
    }

    pub fn bin(op: BinOp, ty: Type, a: &Fact, b: &Fact) -> Fact {
        use BinOp::*;
        let top = Fact::top(ty);
        if a.is_empty() || b.is_empty() {
            return Fact::EMPTY;
        }
        let w = ty.scalar_bits();
        if w == 1 {
            return match op {
                And => Fact::bits(ty, a.zeros | b.zeros, a.ones & b.ones),
                Or => Fact::bits(ty, a.zeros & b.zeros, a.ones | b.ones),
                Xor => Fact::bits(ty, a.zeros & b.zeros | a.ones & b.ones, a.ones & b.zeros | a.zeros & b.ones),
                _ => top,
            };
        }
        let m = mask(w);
        let count = b.as_const().map(|c| (c & (w as u64 - 1)) as u32);
        match op {
            Add | Sub | Mul => Fact::arith(op, ty, a, b),
            And => {
                let mut r = Fact { zeros: a.zeros | b.zeros, ones: a.ones & b.ones, ..top };
                r.umax = a.umax.min(b.umax);
                r.tighten(ty)
            }
            AndNot => {
                let mut r = Fact { zeros: a.zeros | b.ones, ones: a.ones & (b.zeros & m), ..top };
                r.zeros |= !m;
                r.umax = a.umax;
                r.tighten(ty)
            }
            Or => {
                let mut r = Fact { zeros: a.zeros & b.zeros, ones: a.ones | b.ones, ..top };
                r.umin = a.umin.max(b.umin);
                r.tighten(ty)
            }
            Xor => Fact::bits(ty, a.zeros & b.zeros | a.ones & b.ones & m, a.ones & b.zeros | a.zeros & b.ones),
            UDiv => {
                let lo = if b.umax == 0 { 0 } else { a.umin / b.umax };
                Fact::unsigned(ty, lo, a.umax / b.umin.max(1))
            }
            URem => {
                if b.umin > a.umax {
                    return *a;
                }
                Fact::unsigned(ty, 0, a.umax.min(b.umax.saturating_sub(1)))
            }
            SDiv if b.smin > 0 => {
                let q = [a.smin / b.smin, a.smin / b.smax, a.smax / b.smin, a.smax / b.smax];
                Fact::signed(ty, *q.iter().min().unwrap(), *q.iter().max().unwrap())
            }
            SRem => {
                let big = (b.smin.unsigned_abs().max(b.smax.unsigned_abs())).saturating_sub(1).min(i64::MAX as u64) as i64;
                let lo = if a.smin >= 0 { 0 } else { a.smin.max(-big) };
                let hi = if a.smax <= 0 { 0 } else { a.smax.min(big) };
                Fact::signed(ty, lo, hi)
            }
            Shl => {
                let Some(n) = count else {
                    return Fact { zeros: mask(a.trailing_zeros().min(w)) | top.zeros, ..top }.tighten(ty);
                };
                let mut r = Fact { zeros: a.zeros << n | mask(n) | top.zeros, ones: a.ones << n & m, ..top };
                if n == 0 {
                    return *a;
                }
                if a.umax <= m >> n {
                    r.umin = a.umin << n;
                    r.umax = a.umax << n;
                }
                let lim = (m >> 1) as i64 >> n;
                if a.smin >= -lim - 1 && a.smax <= lim {
                    r.smin = a.smin << n;
                    r.smax = a.smax << n;
                }
                r.tighten(ty)
            }
            LShr => match count {
                Some(n) => Fact { zeros: a.zeros >> n | !(m >> n), ones: a.ones >> n, umin: a.umin >> n, umax: a.umax >> n, ..top }.tighten(ty),
                None => {
                    let (lo, hi) = if b.umax < w as u64 { (a.umin >> b.umax, a.umax >> b.umin) } else { (0, a.umax) };
                    Fact::unsigned(ty, lo, hi)
                }
            },
            AShr => match count {
                Some(n) => {
                    let (z, o) = (sext(a.zeros & m, w) >> n, sext(a.ones & m, w) >> n);
                    Fact { zeros: z as u64 | top.zeros, ones: o as u64 & m, smin: a.smin >> n, smax: a.smax >> n, ..top }.tighten(ty)
                }
                None => Fact::signed(ty, a.smin.min(0), a.smax.max(0).max(if a.smax < 0 { -1 } else { 0 })),
            },
            SMin => Fact::signed(ty, a.smin.min(b.smin), a.smax.min(b.smax)),
            SMax => Fact::signed(ty, a.smin.max(b.smin), a.smax.max(b.smax)),
            UMin => Fact::unsigned(ty, a.umin.min(b.umin), a.umax.min(b.umax)),
            UMax => Fact::unsigned(ty, a.umin.max(b.umin), a.umax.max(b.umax)),
            UAddSat => Fact::unsigned(ty, a.umin.saturating_add(b.umin).min(m), a.umax.saturating_add(b.umax).min(m)),
            USubSat => Fact::unsigned(ty, a.umin.saturating_sub(b.umax), a.umax.saturating_sub(b.umin)),
            UMulHi => Fact::unsigned(ty, ((a.umin as u128 * b.umin as u128) >> w) as u64, ((a.umax as u128 * b.umax as u128) >> w) as u64),
            SMulHi => {
                let p = Fact::corners(a, b, |x, y| (x * y) >> w);
                Fact::signed(ty, p.0 as i64, p.1 as i64)
            }
            _ => top,
        }
    }

    fn corners(a: &Fact, b: &Fact, f: impl Fn(i128, i128) -> i128) -> (i128, i128) {
        let c = [(a.smin, b.smin), (a.smin, b.smax), (a.smax, b.smin), (a.smax, b.smax)].map(|(x, y)| f(x as i128, y as i128));
        (*c.iter().min().unwrap(), *c.iter().max().unwrap())
    }

    fn exact_signed(op: BinOp, a: &Fact, b: &Fact) -> (i128, i128) {
        match op {
            BinOp::Add => (a.smin as i128 + b.smin as i128, a.smax as i128 + b.smax as i128),
            BinOp::Sub => (a.smin as i128 - b.smax as i128, a.smax as i128 - b.smin as i128),
            _ => Fact::corners(a, b, |x, y| x * y),
        }
    }
    fn exact_unsigned(op: BinOp, a: &Fact, b: &Fact) -> (i128, i128) {
        match op {
            BinOp::Add => (a.umin as i128 + b.umin as i128, a.umax as i128 + b.umax as i128),
            BinOp::Sub => (a.umin as i128 - b.umax as i128, a.umax as i128 - b.umin as i128),
            _ => {
                let clamp = |x: u64, y: u64| (x as u128 * y as u128).min(i128::MAX as u128) as i128;
                (clamp(a.umin, b.umin), clamp(a.umax, b.umax))
            }
        }
    }

    fn arith(op: BinOp, ty: Type, a: &Fact, b: &Fact) -> Fact {
        let w = ty.scalar_bits();
        let t = Fact::top(ty);
        if if op == BinOp::Mul { *a == t && *b == t } else { *a == t || *b == t } {
            return t;
        }
        let mut r = t;
        let (lo, hi) = Fact::exact_signed(op, a, b);
        if lo >= t.smin as i128 && hi <= t.smax as i128 {
            r.smin = lo as i64;
            r.smax = hi as i64;
        }
        let (lo, hi) = Fact::exact_unsigned(op, a, b);
        if lo >= 0 && hi <= t.umax as i128 {
            r.umin = lo as u64;
            r.umax = hi as u64;
        }
        let tz = match op {
            BinOp::Mul => a.trailing_zeros().saturating_add(b.trailing_zeros()),
            _ => a.trailing_zeros().min(b.trailing_zeros()),
        };
        r.zeros |= mask(tz.min(w));
        r.tighten(ty)
    }

    pub fn checked(op: CkOp, ty: Type, a: &Fact, b: &Fact) -> Fact {
        if a.is_empty() || b.is_empty() {
            return Fact::EMPTY;
        }
        let t = Fact::top(ty);
        let base = op.wrapping();
        let mut r = Fact::arith(base, ty, a, b);
        if matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul) {
            let (lo, hi) = Fact::exact_signed(base, a, b);
            if lo > t.smax as i128 || hi < t.smin as i128 {
                return Fact::EMPTY;
            }
            r.smin = r.smin.max(lo.max(t.smin as i128) as i64);
            r.smax = r.smax.min(hi.min(t.smax as i128) as i64);
        } else {
            let (lo, hi) = Fact::exact_unsigned(base, a, b);
            if lo > t.umax as i128 || hi < 0 {
                return Fact::EMPTY;
            }
            r.umin = r.umin.max(lo.max(0) as u64);
            r.umax = r.umax.min(hi.min(t.umax as i128) as u64);
        }
        r.tighten(ty)
    }

    pub fn overflows(op: CkOp, ty: Type, a: &Fact, b: &Fact) -> Option<bool> {
        if a.is_empty() || b.is_empty() {
            return None;
        }
        let t = Fact::top(ty);
        let (lo, hi, min, max) = if matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul) {
            let (l, h) = Fact::exact_signed(op.wrapping(), a, b);
            (l, h, t.smin as i128, t.smax as i128)
        } else {
            let (l, h) = Fact::exact_unsigned(op.wrapping(), a, b);
            (l, h, 0, t.umax as i128)
        };
        if lo >= min && hi <= max {
            Some(false)
        } else if lo > max || hi < min {
            Some(true)
        } else {
            None
        }
    }

    pub fn un(op: UnOp, ty: Type, a: &Fact) -> Fact {
        if a.is_empty() {
            return Fact::EMPTY;
        }
        let w = ty.scalar_bits();
        match op {
            UnOp::Not => Fact::bits(ty, a.ones, a.zeros & mask(w)),
            UnOp::Neg if w > 1 => Fact::arith(BinOp::Sub, ty, &Fact::constant(ty, 0), a),
            UnOp::Abs if a.smin > Fact::top(ty).smin => {
                let hi = a.smin.unsigned_abs().max(a.smax.unsigned_abs());
                let lo = if a.smin > 0 { a.smin as u64 } else if a.smax < 0 { a.smax.unsigned_abs() } else { 0 };
                Fact::unsigned(ty, lo, hi)
            }
            UnOp::Popcnt => Fact::unsigned(ty, a.ones.count_ones() as u64, (a.possible() & mask(w)).count_ones() as u64),
            UnOp::Clz => Fact::unsigned(ty, (a.umax.leading_zeros() - (64 - w)) as u64, (a.umin.leading_zeros() - (64 - w)) as u64),
            UnOp::Ctz => Fact::unsigned(ty, a.trailing_zeros().min(w) as u64, if a.ones != 0 { a.ones.trailing_zeros() as u64 } else { w as u64 }),
            _ => Fact::top(ty),
        }
    }

    pub fn cast(op: CastOp, from: Type, to: Type, a: &Fact) -> Fact {
        if a.is_empty() {
            return Fact::EMPTY;
        }
        if !from.is_gpr() {
            return Fact::top(to);
        }
        let (fw, tw) = (from.scalar_bits(), to.scalar_bits());
        match if tw < fw { CastOp::Trunc } else { op } {
            CastOp::Zext | CastOp::PtrToInt | CastOp::IntToPtr => Fact { zeros: a.zeros, ones: a.ones, umin: a.umin, umax: a.umax, ..Fact::top(to) }.tighten(to),
            CastOp::Bitcast if to.is_gpr() => *a,
            CastOp::Sext if fw == 1 => match a.as_const() {
                Some(c) => Fact::constant(to, if c == 0 { 0 } else { u64::MAX }),
                None => Fact::signed(to, -1, 0),
            },
            CastOp::Sext => {
                let ones = sext(a.ones & mask(fw), fw) as u64 & mask(tw);
                Fact { zeros: sext(a.zeros & mask(fw), fw) as u64 | !mask(tw), ones, smin: a.smin, smax: a.smax, ..Fact::top(to) }.tighten(to)
            }
            CastOp::Trunc => {
                let m = mask(tw);
                let t = Fact::top(to);
                let mut r = Fact { zeros: a.zeros | !m, ones: a.ones & m, ..t };
                if a.umax <= m {
                    r.umin = a.umin;
                    r.umax = a.umax;
                }
                if tw > 1 && a.smin >= t.smin && a.smax <= t.smax {
                    r.smin = a.smin;
                    r.smax = a.smax;
                }
                r.tighten(to)
            }
            _ => Fact::top(to),
        }
    }
}

pub fn transfer(f: &Function, op: &Inst, ty: Type, at: impl Fn(Value) -> Fact) -> Fact {
    if !Fact::tracks(ty) {
        return Fact::top(Type::I64);
    }
    match *op {
        Inst::Iconst(_, c) => Fact::constant(ty, c as u64),
        Inst::Bin(o, a, b) => Fact::bin(o, ty, &at(a), &at(b)),
        Inst::Un(UnOp::MoveMask, a) => Fact::unsigned(ty, 0, mask(f.ty(a).lanes())),
        Inst::Un(o, a) => Fact::un(o, ty, &at(a)),
        Inst::Cast(o @ (CastOp::FpToSi | CastOp::FpToUi), _, a) => {
            let signed = o == CastOp::FpToSi;
            match floats::span(f, a).whole(signed, ty.scalar_bits()) {
                Some((lo, hi)) if signed => Fact::signed(ty, lo, hi),
                Some((lo, hi)) => Fact::unsigned(ty, lo as u64, hi as u64),
                None => Fact::top(ty),
            }
        }
        Inst::Cast(o, _, a) => Fact::cast(o, f.ty(a), ty, &at(a)),
        Inst::Select(c, a, b) => match at(c).as_const() {
            Some(0) => at(b),
            Some(_) => at(a),
            None => at(a).join(&at(b)),
        },
        Inst::Ck(o, a, b) => Fact::checked(o, ty, &at(a), &at(b)),
        Inst::Ovf(o, a, b) if ty == Type::B1 => match Fact::overflows(o, f.ty(a), &at(a), &at(b)) {
            Some(x) => Fact::constant(ty, x as u64),
            None => Fact::top(ty),
        },
        Inst::Ovf(o, a, b) => Fact::arith(o.wrapping(), ty, &at(a), &at(b)),
        Inst::Cmp(cc, a, b) if Fact::tracks(f.ty(a)) => match Fact::compare(cc, &at(a), &at(b)) {
            Some(x) => Fact::constant(ty, x as u64),
            None => Fact::top(ty),
        },
        Inst::Digest(DigestOp::ExtractBits, _, m) => Fact::unsigned(ty, 0, mask(at(m).possible().count_ones())),
        Inst::Digest(DigestOp::DepositBits, _, m) => Fact::bits(ty, !at(m).possible() & mask(ty.scalar_bits()), 0),
        Inst::GlobalAddr(..) | Inst::FuncAddr(_) => Fact { umin: 1, ..Fact::top(ty) }.tighten(ty),
        Inst::SlotAddr(s, o) => address(ty, 1 << f.slots[s].align_log2, o),
        _ => Fact::top(ty),
    }
}

fn address(ty: Type, align: u64, offset: i32) -> Fact {
    let low = align - 1;
    let o = offset as i64 as u64 & low;
    Fact { umin: 1, ..Fact::bits(ty, !o & low, o) }.tighten(ty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fold;

    fn abstractions(ty: Type) -> Vec<(Fact, Vec<u64>)> {
        let w = ty.scalar_bits();
        let mut v = vec![];
        for (lo, hi) in [(0u64, 3u64), (2, 9), (5, 5), (0, 15), (7, 8), (12, 15), (0, 0), (15, 15), (1, 1), (8, 11)] {
            let vals: Vec<u64> = (lo..=hi).map(|x| if w == 8 { x * 16 + x } else { x } & fold::mask(w)).collect();
            v.push((vals.iter().fold(Fact::EMPTY, |f, x| f.join(&Fact::constant(ty, *x))).tighten(ty), vals));
        }
        for (z, o) in [(0b11u64, 0u64), (0b1000_0000, 0b1), (0x0f, 0xf0)] {
            let vals = (0..=fold::mask(w)).filter(|x| x & z == 0 && x & o == o).collect();
            v.push((Fact::bits(ty, z, o & fold::mask(w)), vals));
        }
        v
    }
    fn holds(f: &Fact, ty: Type, x: u64) -> bool {
        let s = Fact::constant(ty, x).smin;
        x & f.zeros == 0 && x & f.ones == f.ones && (f.umin..=f.umax).contains(&x) && (f.smin..=f.smax).contains(&s)
    }

    #[test]
    fn transfer_functions_are_sound_on_small_types() {
        sound(Type::I8);
        sound(Type::B1);
    }
    fn sound(ty: Type) {
        let all = abstractions(ty);
        for (fa, va) in &all {
            for op in [UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev] {
                let r = Fact::un(op, ty, fa);
                for &x in va {
                    let Some(v) = fold::un(op, ty, x) else { continue };
                    assert!(holds(&r, ty, v), "{op} {x} = {v} not in {r:?}");
                }
            }
            for (op, to) in [(CastOp::Zext, Type::I32), (CastOp::Sext, Type::I32), (CastOp::Trunc, Type::B1)] {
                if op == CastOp::Trunc && ty == to {
                    continue;
                }
                let r = Fact::cast(op, ty, to, fa);
                for &x in va {
                    assert!(holds(&r, to, fold::cast(op, ty, to, x).unwrap()), "{op} {x} {r:?}");
                }
            }
            for (fb, vb) in &all {
                for &op in BinOp::ALL.iter().filter(|o| !o.is_float()) {
                    let r = Fact::bin(op, ty, fa, fb);
                    for &x in va {
                        for &y in vb {
                            if let Some(v) = fold::bin(op, ty, x, y) {
                                assert!(holds(&r, ty, v), "{op} {x} {y} = {v} not in {r:?}\n{fa:?}\n{fb:?}");
                            }
                        }
                    }
                }
                for &cc in Cc::ALL {
                    let c = Fact::compare(cc, fa, fb);
                    let ra = fa.refine(cc, fb, ty);
                    for &x in va {
                        for &y in vb {
                            let v = fold::cmp(cc, ty, x, y);
                            assert!(c.is_none_or(|c| c == v), "{cc} {x} {y}");
                            assert!(!v || holds(&ra, ty, x), "refine {cc} {x} {y}: {ra:?}");
                        }
                    }
                }
                for &op in CkOp::ALL {
                    let (o, r) = (Fact::overflows(op, ty, fa, fb), Fact::checked(op, ty, fa, fb));
                    for &x in va {
                        for &y in vb {
                            let (v, over) = fold::overflow(op, ty, x, y);
                            assert!(o.is_none_or(|o| o == over), "{op} {x} {y}");
                            assert!(over || holds(&r, ty, v), "ck {op} {x} {y} = {v}: {r:?}");
                        }
                    }
                }
            }
        }
    }
}
