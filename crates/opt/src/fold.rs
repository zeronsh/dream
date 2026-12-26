use dream_ir::*;

pub fn mask(bits: u32) -> u64 {
    if bits >= 64 { u64::MAX } else { (1 << bits) - 1 }
}
pub fn sext(v: u64, bits: u32) -> i64 {
    if bits >= 64 { v as i64 } else { (v << (64 - bits)) as i64 >> (64 - bits) }
}
pub fn iconst(ty: Type, v: u64) -> Inst {
    let bits = ty.scalar_bits();
    Inst::Iconst(ty, if bits == 1 { (v & 1) as i64 } else { sext(v, bits) })
}
pub fn number(ty: Type, v: u64) -> Inst {
    if ty.is_float() { Inst::Fconst(ty, v & mask(ty.scalar_bits())) } else { iconst(ty, v) }
}

fn f32s(a: u64) -> f32 {
    f32::from_bits(a as u32)
}
fn f64s(a: u64) -> f64 {
    f64::from_bits(a)
}
fn number32(r: f32) -> Option<u64> {
    (!r.is_nan()).then_some(r.to_bits() as u64)
}
fn number64(r: f64) -> Option<u64> {
    (!r.is_nan()).then_some(r.to_bits())
}

pub fn bin(op: BinOp, ty: Type, a: u64, b: u64) -> Option<u64> {
    use BinOp::*;
    let ty = ty.scalar();
    if op == FCopysign {
        let s = 1u64 << (ty.scalar_bits() - 1);
        return Some(a & !s | b & s);
    }
    if op.is_float() {
        let min_max = |lt: bool| Some(if lt { a } else { b });
        return if ty == Type::F32 {
            let (x, y) = (f32s(a), f32s(b));
            match op {
                FAdd => number32(x + y),
                FSub => number32(x - y),
                FMul => number32(x * y),
                FDiv => number32(x / y),
                FMin => min_max(x < y),
                _ => min_max(x > y),
            }
        } else {
            let (x, y) = (f64s(a), f64s(b));
            match op {
                FAdd => number64(x + y),
                FSub => number64(x - y),
                FMul => number64(x * y),
                FDiv => number64(x / y),
                FMin => min_max(x < y),
                _ => min_max(x > y),
            }
        };
    }
    let w = ty.scalar_bits();
    let m = mask(w);
    let (sa, sb) = (sext(a, w), sext(b, w));
    let n = (b & (w as u64 - 1)) as u32;
    let (lo, hi) = (sext(1 << (w - 1), w), (m >> 1) as i64);
    let r = match op {
        Add => a.wrapping_add(b),
        Sub => a.wrapping_sub(b),
        Mul => a.wrapping_mul(b),
        UDiv => a.checked_div(b)?,
        URem => a.checked_rem(b)?,
        SDiv | SRem if sb == 0 || w == 1 || sa == lo && sb == -1 => return None,
        SDiv => (sa / sb) as u64,
        SRem => (sa % sb) as u64,
        And => a & b,
        Or => a | b,
        Xor => a ^ b,
        AndNot => a & !b,
        Shl => a << n,
        LShr => a >> n,
        AShr => (sa >> n) as u64,
        Rotl if n == 0 => a,
        Rotl => a << n | a >> (w - n),
        Rotr if n == 0 => a,
        Rotr => a >> n | a << (w - n),
        SMin | SMax if w == 1 => return None,
        SMin => sa.min(sb) as u64,
        SMax => sa.max(sb) as u64,
        UMin => a.min(b),
        UMax => a.max(b),
        SAddSat => (sa as i128 + sb as i128).clamp(lo as i128, hi as i128) as u64,
        SSubSat => (sa as i128 - sb as i128).clamp(lo as i128, hi as i128) as u64,
        UAddSat => (a as u128 + b as u128).min(m as u128) as u64,
        USubSat => a.saturating_sub(b),
        SMulHi => ((sa as i128 * sb as i128) >> w) as u64,
        UMulHi => ((a as u128 * b as u128) >> w) as u64,
        _ => return None,
    };
    Some(r & m)
}

pub fn extract_bits(x: u64, mask: u64) -> u64 {
    let (mut left, mut r, mut n) = (mask, 0, 0);
    while left != 0 {
        r |= (x >> left.trailing_zeros() & 1) << n;
        n += 1;
        left &= left - 1;
    }
    r
}
pub fn deposit_bits(x: u64, mask: u64) -> u64 {
    let (mut left, mut r, mut n) = (mask, 0, 0);
    while left != 0 {
        r |= (x >> n & 1) << left.trailing_zeros();
        n += 1;
        left &= left - 1;
    }
    r
}

pub fn un(op: UnOp, ty: Type, a: u64) -> Option<u64> {
    use UnOp::*;
    let ty = ty.scalar();
    let w = ty.scalar_bits();
    let m = mask(w);
    let sign = 1u64 << (w - 1);
    let float = |f: fn(f32) -> f32, d: fn(f64) -> f64| if ty == Type::F32 { number32(f(f32s(a))) } else { number64(d(f64s(a))) };
    match op {
        Neg => Some(a.wrapping_neg() & m),
        Not => Some(!a & m),
        Abs => Some(sext(a, w).wrapping_abs() as u64 & m),
        Clz => Some((a.leading_zeros() - (64 - w)) as u64),
        Ctz => Some(a.trailing_zeros().min(w) as u64),
        Popcnt => Some(a.count_ones() as u64),
        Bswap => (w >= 8).then(|| a.swap_bytes() >> (64 - w)),
        Bitrev => Some(a.reverse_bits() >> (64 - w)),
        FNeg => Some(a ^ sign),
        FAbs => Some(a & !sign),
        FSqrt => float(f32::sqrt, f64::sqrt),
        FFloor => float(f32::floor, f64::floor),
        FCeil => float(f32::ceil, f64::ceil),
        FTrunc => float(f32::trunc, f64::trunc),
        FRound => float(f32::round_ties_even, f64::round_ties_even),
        MoveMask => None,
    }
}

pub fn cast(op: CastOp, from: Type, to: Type, a: u64) -> Option<u64> {
    use CastOp::*;
    let (from, to) = (from.scalar(), to.scalar());
    let (fw, tw) = (from.scalar_bits(), to.scalar_bits());
    let wide = |a: u64| if from == Type::F32 { f32s(a) as f64 } else { f64s(a) };
    Some(match op {
        Zext | PtrToInt | Bitcast => a,
        Sext => sext(a, fw) as u64 & mask(tw),
        Trunc | Exact | IntToPtr => a & mask(tw),
        FpToSi => {
            let (lo, hi) = (sext(1 << (tw - 1), tw), (mask(tw) >> 1) as i64);
            (wide(a) as i64).clamp(lo, hi) as u64 & mask(tw)
        }
        FpToUi => (wide(a) as u64).min(mask(tw)),
        SiToFp if to == Type::F32 => (sext(a, fw) as f32).to_bits() as u64,
        SiToFp => (sext(a, fw) as f64).to_bits(),
        UiToFp if to == Type::F32 => (a as f32).to_bits() as u64,
        UiToFp => (a as f64).to_bits(),
        FpExt => return number64(f32s(a) as f64),
        FpTrunc => return number32(f64s(a) as f32),
    })
}

pub fn cmp(cc: Cc, ty: Type, a: u64, b: u64) -> bool {
    let w = ty.scalar_bits();
    let (sa, sb) = (sext(a, w), sext(b, w));
    match cc {
        Cc::Eq => a == b,
        Cc::Ne => a != b,
        Cc::Slt => sa < sb,
        Cc::Sle => sa <= sb,
        Cc::Sgt => sa > sb,
        Cc::Sge => sa >= sb,
        Cc::Ult => a < b,
        Cc::Ule => a <= b,
        Cc::Ugt => a > b,
        Cc::Uge => a >= b,
    }
}

pub fn fcmp(cc: Fcc, ty: Type, a: u64, b: u64) -> bool {
    let (x, y) = if ty.scalar() == Type::F32 { (f32s(a) as f64, f32s(b) as f64) } else { (f64s(a), f64s(b)) };
    match cc {
        Fcc::Eq => x == y,
        Fcc::Ne => x != y,
        Fcc::Lt => x < y,
        Fcc::Le => x <= y,
        Fcc::Gt => x > y,
        Fcc::Ge => x >= y,
        Fcc::Ord => !x.is_nan() && !y.is_nan(),
        Fcc::Uno => x.is_nan() || y.is_nan(),
    }
}

pub fn overflow(op: CkOp, ty: Type, a: u64, b: u64) -> (u64, bool) {
    let w = ty.scalar_bits();
    let (sa, sb) = (sext(a, w) as i128, sext(b, w) as i128);
    let r = bin(op.wrapping(), ty, a, b).unwrap();
    let (ua, ub) = (a as u128, b as u128);
    let signed = |x: i128| x != sext(r, w) as i128;
    let over = match op {
        CkOp::SAdd => signed(sa + sb),
        CkOp::SSub => signed(sa - sb),
        CkOp::SMul => signed(sa * sb),
        CkOp::UAdd => ua + ub != r as u128,
        CkOp::USub => a < b,
        CkOp::UMul => ua * ub != r as u128,
    };
    (r, over)
}

pub fn fma(ty: Type, a: u64, b: u64, c: u64) -> Option<u64> {
    if ty.scalar() == Type::F32 { number32(dream_base::fused::single(f32s(a), f32s(b), f32s(c))) } else { number64(dream_base::fused::double(f64s(a), f64s(b), f64s(c))) }
}

pub fn lane(ty: Type, bytes: &[u8], k: usize) -> u64 {
    let n = ty.scalar_bytes() as usize;
    bytes[k * n..(k + 1) * n].iter().rev().fold(0, |a, b| a << 8 | *b as u64)
}
pub fn lanes(ty: Type, bytes: &[u8]) -> Vec<u64> {
    (0..ty.lanes() as usize).map(|k| lane(ty, bytes, k)).collect()
}
pub fn pack(ty: Type, lanes: &[u64]) -> Box<[u8]> {
    let n = ty.scalar_bytes() as usize;
    let mut bytes = Vec::with_capacity(n * lanes.len());
    lanes.iter().for_each(|l| bytes.extend_from_slice(&l.to_le_bytes()[..n]));
    bytes.into_boxed_slice()
}
