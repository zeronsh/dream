use crate::sem;
use crate::val::{Val, WORDS, Words};
use dream_ir::{BinOp, Cc, Type};

macro_rules! by_lane {
    ($ty:expr, $a:expr, $b:expr, $f:ident $(, $more:expr)*) => {
        match $ty.scalar_bytes() {
            1 => each($a, $b, u8::from_le_bytes, u8::to_le_bytes, |a, b| a.$f(b $(, $more)*)),
            2 => each($a, $b, u16::from_le_bytes, u16::to_le_bytes, |a, b| a.$f(b $(, $more)*)),
            4 => each($a, $b, u32::from_le_bytes, u32::to_le_bytes, |a, b| a.$f(b $(, $more)*)),
            _ => each($a, $b, u64::from_le_bytes, u64::to_le_bytes, |a, b| a.$f(b $(, $more)*)),
        }
    };
}

#[inline(always)]
fn each<const N: usize, T>(a: &Words, b: &Words, from: impl Fn([u8; N]) -> T, to: impl Fn(T) -> [u8; N], f: impl Fn(T, T) -> T) -> Words {
    let mut r = [0; WORDS];
    for ((r, a), b) in r.iter_mut().zip(a).zip(b) {
        let (a, b) = (a.to_le_bytes(), b.to_le_bytes());
        let mut one = [0; 8];
        for ((r, a), b) in one.as_chunks_mut::<N>().0.iter_mut().zip(a.as_chunks::<N>().0).zip(b.as_chunks::<N>().0) {
            *r = to(f(from(*a), from(*b)));
        }
        *r = u64::from_le_bytes(one);
    }
    r
}

trait Lane: Copy {
    fn left(self, by: Self) -> Self;
    fn right(self, by: Self) -> Self;
    fn right_signed(self, by: Self) -> Self;
    fn least_signed(self, b: Self) -> Self;
    fn most_signed(self, b: Self) -> Self;
    fn is(self, b: Self, cc: Cc) -> Self;
}
macro_rules! lanes {
    ($($t:ident $s:ident)*) => {$(
        impl Lane for $t {
            #[inline(always)]
            fn left(self, by: $t) -> $t {
                self << (by & ($t::BITS as $t - 1))
            }
            #[inline(always)]
            fn right(self, by: $t) -> $t {
                self >> (by & ($t::BITS as $t - 1))
            }
            #[inline(always)]
            fn right_signed(self, by: $t) -> $t {
                (self as $s >> (by & ($t::BITS as $t - 1))) as $t
            }
            #[inline(always)]
            fn least_signed(self, b: $t) -> $t {
                (self as $s).min(b as $s) as $t
            }
            #[inline(always)]
            fn most_signed(self, b: $t) -> $t {
                (self as $s).max(b as $s) as $t
            }
            #[inline(always)]
            fn is(self, b: $t, cc: Cc) -> $t {
                let (x, y) = (self as $s, b as $s);
                let yes = match cc {
                    Cc::Eq => self == b,
                    Cc::Ne => self != b,
                    Cc::Slt => x < y,
                    Cc::Sle => x <= y,
                    Cc::Sgt => x > y,
                    Cc::Sge => x >= y,
                    Cc::Ult => self < b,
                    Cc::Ule => self <= b,
                    Cc::Ugt => self > b,
                    Cc::Uge => self >= b,
                };
                if yes { $t::MAX } else { 0 }
            }
        }
    )*};
}
lanes!(u8 i8 u16 i16 u32 i32 u64 i64);

fn has_whole_lanes(ty: Type) -> bool {
    ty.scalar_bits() == ty.scalar_bytes() * 8
}
fn within(ty: Type, mut w: Words) -> Words {
    let bytes = ty.bytes() as usize;
    if bytes % 8 != 0 {
        w[bytes / 8] &= sem::mask(bytes as u32 % 8 * 8);
    }
    w[bytes.div_ceil(8)..].fill(0);
    w
}
fn words(f: impl Fn(usize) -> u64) -> Words {
    std::array::from_fn(f)
}
fn known(ty: Type, w: Words) -> Val {
    Val { ty, prov: 0, w: within(ty, w), undef: [0; WORDS] }
}

pub fn bin(op: BinOp, a: &Val, b: &Val) -> Option<Val> {
    let ty = a.ty;
    if !has_whole_lanes(ty) {
        return None;
    }
    let (ua, ub) = (&a.undef, &b.undef);
    let (x, y) = (&a.w, &b.w);
    let bits = |v: fn(u64, u64) -> u64, undef: fn(u64, u64, u64, u64) -> u64| {
        let undef = within(ty, words(|k| undef(x[k], ua[k], y[k], ub[k])));
        let w = within(ty, words(|k| v(x[k], y[k]) & !undef[k]));
        Some(Val { ty, prov: 0, w, undef })
    };
    match op {
        BinOp::And => return bits(|a, b| a & b, |a, ua, b, ub| (ua | ub) & (a | ua) & (b | ub)),
        BinOp::Or => return bits(|a, b| a | b, |a, ua, b, ub| (ua | ub) & (!a | ua) & (!b | ub)),
        BinOp::Xor => return bits(|a, b| a ^ b, |_, ua, _, ub| ua | ub),
        BinOp::AndNot => return bits(|a, b| a & !b, |a, ua, b, ub| (ua | ub) & (a | ua) & (!b | ub)),
        _ if a.is_undef() || b.is_undef() => return None,
        _ => {}
    }
    let w = match op {
        BinOp::Add => by_lane!(ty, x, y, wrapping_add),
        BinOp::Sub => by_lane!(ty, x, y, wrapping_sub),
        BinOp::Mul => by_lane!(ty, x, y, wrapping_mul),
        BinOp::Shl => by_lane!(ty, x, y, left),
        BinOp::LShr => by_lane!(ty, x, y, right),
        BinOp::AShr => by_lane!(ty, x, y, right_signed),
        BinOp::UMin => by_lane!(ty, x, y, min),
        BinOp::UMax => by_lane!(ty, x, y, max),
        BinOp::SMin => by_lane!(ty, x, y, least_signed),
        BinOp::SMax => by_lane!(ty, x, y, most_signed),
        BinOp::UAddSat => by_lane!(ty, x, y, saturating_add),
        BinOp::USubSat => by_lane!(ty, x, y, saturating_sub),
        _ => return None,
    };
    Some(known(ty, w))
}

pub fn cmp(cc: Cc, ty: Type, a: &Val, b: &Val) -> Option<Val> {
    if !has_whole_lanes(ty) || !has_whole_lanes(a.ty) || ty.scalar_bytes() != a.ty.scalar_bytes() || a.is_undef() || b.is_undef() {
        return None;
    }
    Some(known(ty, by_lane!(a.ty, &a.w, &b.w, is, cc)))
}

pub fn select(c: &Val, a: &Val, b: &Val) -> Option<Val> {
    if !has_whole_lanes(c.ty) || c.ty.bytes() != a.ty.bytes() || c.ty.scalar_bytes() != a.ty.scalar_bytes() || c.is_undef() {
        return None;
    }
    let zero = [0; WORDS];
    let set = by_lane!(c.ty, &c.w, &zero, is, Cc::Ne);
    if set != c.w {
        return None;
    }
    let pick = |a: &Words, b: &Words| words(|k| a[k] & set[k] | b[k] & !set[k]);
    Some(Val { ty: a.ty, prov: 0, w: pick(&a.w, &b.w), undef: pick(&a.undef, &b.undef) })
}

pub fn splat(ty: Type, w: u64, undef: u64) -> Val {
    let all = u64::MAX / sem::mask(ty.scalar_bytes() * 8);
    let one = |v: u64| (v & sem::mask(ty.scalar_bytes() * 8)).wrapping_mul(all);
    Val { ty, prov: 0, w: within(ty, [one(w & !undef); WORDS]), undef: within(ty, [one(undef); WORDS]) }
}

pub fn shuffle_bytes(ty: Type, a: &Val, ix: &Val) -> Option<Val> {
    if a.is_undef() || ix.is_undef() || ty.scalar_bytes() != 1 {
        return None;
    }
    let (from, ix) = (a.to_bytes(), ix.to_bytes());
    let mut r = [0; WORDS * 8];
    for (k, (r, ix)) in r.iter_mut().zip(ix).enumerate() {
        if ix & 0x80 == 0 {
            *r = from[k & !15 | (ix & 15) as usize];
        }
    }
    let w = words(|k| u64::from_le_bytes(r[k * 8..k * 8 + 8].try_into().unwrap()));
    Some(known(ty, w))
}
