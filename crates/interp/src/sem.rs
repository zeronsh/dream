use dream_ir::{BinOp, CastOp, Cc, CkOp, Fcc, RmwOp, Type, UnOp};

pub const NAN64: u64 = 0x7ff8_0000_0000_0000;
pub const NAN32: u64 = 0x7fc0_0000;

#[inline]
pub fn mask(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
#[inline]
pub fn sx(v: u64, bits: u32) -> i64 {
    ((v << (64 - bits)) as i64) >> (64 - bits)
}
#[inline]
fn smin(bits: u32) -> i64 {
    i64::MIN >> (64 - bits)
}
#[inline]
fn smax(bits: u32) -> i64 {
    i64::MAX >> (64 - bits)
}
#[inline]
pub fn r64(v: f64) -> u64 {
    if v.is_nan() { NAN64 } else { v.to_bits() }
}
#[inline]
pub fn r32(v: f32) -> u64 {
    if v.is_nan() { NAN32 } else { v.to_bits() as u64 }
}
#[inline]
pub fn f64_of(v: u64) -> f64 {
    f64::from_bits(v)
}
#[inline]
pub fn f32_of(v: u64) -> f32 {
    f32::from_bits(v as u32)
}
pub fn is_nan(ty: Type, lane: u64) -> bool {
    match ty.scalar() {
        Type::F32 => f32_of(lane).is_nan(),
        Type::F64 => f64_of(lane).is_nan(),
        _ => false,
    }
}

#[inline]
pub fn bin(op: BinOp, ty: Type, a: u64, b: u64) -> Option<u64> {
    use BinOp::*;
    let ty = ty.scalar();
    if op.is_float() {
        return Some(if ty == Type::F32 { fbin32(op, a, b) } else { fbin64(op, a, b) });
    }
    let n = ty.scalar_bits();
    let m = mask(n);
    let (sa, sb) = (sx(a, n), sx(b, n));
    let sh = b as u32 & (n - 1);
    let clamp = |v: i128| v.clamp(smin(n) as i128, smax(n) as i128) as u64;
    Some(
        m & match op {
            Add => a.wrapping_add(b),
            Sub => a.wrapping_sub(b),
            Mul => a.wrapping_mul(b),
            UDiv => a.checked_div(b)?,
            URem => a.checked_rem(b)?,
            SDiv | SRem if b == 0 || (sa == smin(n) && sb == -1) => return None,
            SDiv => (sa / sb) as u64,
            SRem => (sa % sb) as u64,
            And => a & b,
            Or => a | b,
            Xor => a ^ b,
            AndNot => a & !b,
            Shl => a << sh,
            LShr => a >> sh,
            AShr => (sa >> sh) as u64,
            Rotl => rotl(a, sh, n),
            Rotr => rotl(a, (n - sh) & (n - 1), n),
            SMin => sa.min(sb) as u64,
            SMax => sa.max(sb) as u64,
            UMin => a.min(b),
            UMax => a.max(b),
            SAddSat => clamp(sa as i128 + sb as i128),
            SSubSat => clamp(sa as i128 - sb as i128),
            UAddSat => (a as u128 + b as u128).min(m as u128) as u64,
            USubSat => a.saturating_sub(b),
            SMulHi => ((sa as i128 * sb as i128) >> n) as u64,
            UMulHi => ((a as u128 * b as u128) >> n) as u64,
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        },
    )
}
#[inline]
fn rotl(a: u64, sh: u32, n: u32) -> u64 {
    if sh == 0 { a } else { a << sh | a >> (n - sh) }
}
#[inline]
pub fn fbin64(op: BinOp, a: u64, b: u64) -> u64 {
    let (x, y) = (f64_of(a), f64_of(b));
    match op {
        BinOp::FAdd => r64(x + y),
        BinOp::FSub => r64(x - y),
        BinOp::FMul => r64(x * y),
        BinOp::FDiv => r64(x / y),
        BinOp::FMin => if x < y { a } else { b },
        BinOp::FMax => if x > y { a } else { b },
        BinOp::FCopysign => a & !(1 << 63) | b & (1 << 63),
        _ => unreachable!(),
    }
}
#[inline]
pub fn fbin32(op: BinOp, a: u64, b: u64) -> u64 {
    let (x, y) = (f32_of(a), f32_of(b));
    match op {
        BinOp::FAdd => r32(x + y),
        BinOp::FSub => r32(x - y),
        BinOp::FMul => r32(x * y),
        BinOp::FDiv => r32(x / y),
        BinOp::FMin => if x < y { a } else { b },
        BinOp::FMax => if x > y { a } else { b },
        BinOp::FCopysign => a & !(1 << 31) | b & (1 << 31),
        _ => unreachable!(),
    }
}

pub fn un(op: UnOp, ty: Type, a: u64) -> u64 {
    use UnOp::*;
    let ty = ty.scalar();
    let n = ty.scalar_bits();
    let float = |f64_: fn(f64) -> f64, f32_: fn(f32) -> f32| if ty == Type::F32 { r32(f32_(f32_of(a))) } else { r64(f64_(f64_of(a))) };
    match op {
        Neg => a.wrapping_neg() & mask(n),
        Not => !a & mask(n),
        Abs => sx(a, n).wrapping_abs() as u64 & mask(n),
        Clz => (a.leading_zeros() - (64 - n)) as u64 & mask(n),
        Ctz => a.trailing_zeros().min(n) as u64 & mask(n),
        Popcnt => a.count_ones() as u64,
        Bswap => if n < 8 { a } else { a.swap_bytes() >> (64 - n) },
        Bitrev => a.reverse_bits() >> (64 - n),
        FNeg => a ^ 1 << (n - 1),
        FAbs => a & !(1 << (n - 1)),
        FSqrt => float(f64::sqrt, f32::sqrt),
        FFloor => float(f64::floor, f32::floor),
        FCeil => float(f64::ceil, f32::ceil),
        FTrunc => float(f64::trunc, f32::trunc),
        FRound => float(f64::round_ties_even, f32::round_ties_even),
        MoveMask => unreachable!(),
    }
}

pub fn fma(ty: Type, a: u64, b: u64, c: u64) -> u64 {
    if ty.scalar() == Type::F32 { r32(dream_base::fused::single(f32_of(a), f32_of(b), f32_of(c))) } else { r64(dream_base::fused::double(f64_of(a), f64_of(b), f64_of(c))) }
}

#[inline]
pub fn cast(op: CastOp, from: Type, to: Type, a: u64) -> u64 {
    let (fb, tb) = (from.scalar_bits(), to.scalar_bits());
    let single = to.scalar() == Type::F32;
    match op {
        CastOp::Zext | CastOp::Bitcast | CastOp::PtrToInt => a,
        CastOp::Sext => sx(a, fb) as u64 & mask(tb),
        CastOp::Trunc | CastOp::Exact | CastOp::IntToPtr => a & mask(tb),
        CastOp::FpToSi => {
            let v = if from.scalar() == Type::F32 { f32_of(a) as i64 } else { f64_of(a) as i64 };
            v.clamp(smin(tb), smax(tb)) as u64 & mask(tb)
        }
        CastOp::FpToUi => {
            let v = if from.scalar() == Type::F32 { f32_of(a) as u64 } else { f64_of(a) as u64 };
            v.min(mask(tb))
        }
        CastOp::SiToFp => if single { r32(sx(a, fb) as f32) } else { r64(sx(a, fb) as f64) },
        CastOp::UiToFp => if single { r32(a as f32) } else { r64(a as f64) },
        CastOp::FpExt => r64(f32_of(a) as f64),
        CastOp::FpTrunc => r32(f64_of(a) as f32),
    }
}

#[inline]
pub fn cmp(cc: Cc, bits: u32, a: u64, b: u64) -> bool {
    let (sa, sb) = (sx(a, bits), sx(b, bits));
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
#[inline]
pub fn fcmp_f64(cc: Fcc, a: f64, b: f64) -> bool {
    match cc {
        Fcc::Eq => a == b,
        Fcc::Ne => a != b,
        Fcc::Lt => a < b,
        Fcc::Le => a <= b,
        Fcc::Gt => a > b,
        Fcc::Ge => a >= b,
        Fcc::Ord => !(a.is_nan() || b.is_nan()),
        Fcc::Uno => a.is_nan() || b.is_nan(),
    }
}
pub fn fcmp(cc: Fcc, ty: Type, a: u64, b: u64) -> bool {
    if ty.scalar() == Type::F32 { fcmp_f64(cc, f32_of(a) as f64, f32_of(b) as f64) } else { fcmp_f64(cc, f64_of(a), f64_of(b)) }
}

#[inline]
pub fn ovf(op: CkOp, bits: u32, a: u64, b: u64) -> (u64, bool) {
    let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
    let (x, y) = if signed { (sx(a, bits) as i128, sx(b, bits) as i128) } else { (a as i128, b as i128) };
    let m = mask(bits);
    if op == CkOp::UMul {
        let r = a as u128 * b as u128;
        return (r as u64 & m, r > m as u128);
    }
    let r = match op.wrapping() {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        _ => x * y,
    };
    let fits = if signed { r >= smin(bits) as i128 && r <= smax(bits) as i128 } else { r >= 0 && r <= m as i128 };
    (r as u64 & m, !fits)
}

pub fn mul_wide(signed: bool, a: u64, b: u64) -> (u64, u64) {
    let r = if signed { (a as i64 as i128 * b as i64 as i128) as u128 } else { a as u128 * b as u128 };
    (r as u64, (r >> 64) as u64)
}

pub fn carry(subtracts: bool, a: u64, b: u64, c: bool) -> (u64, bool) {
    if subtracts {
        (a.wrapping_sub(b).wrapping_sub(c as u64), (a as u128) < b as u128 + c as u128)
    } else {
        let whole = a as u128 + b as u128 + c as u128;
        (whole as u64, whole >> 64 != 0)
    }
}

pub fn carry_undef(subtracts: bool, a: (u64, u64), b: (u64, u64), c: (bool, bool)) -> (u64, bool) {
    let u = a.1 | b.1 | c.1 as u64;
    if u == 0 {
        return (0, false);
    }
    let (few, many) = ((b.0 & !b.1, c.0 && !c.1), (b.0 | b.1, c.0 || c.1));
    let (low, high) = if subtracts { (a.0 | a.1, a.0 & !a.1) } else { (a.0 & !a.1, a.0 | a.1) };
    (u | u.wrapping_neg(), carry(subtracts, low, few.0, few.1).1 != carry(subtracts, high, many.0, many.1).1)
}

pub fn rmw(op: RmwOp, bits: u32, old: u64, v: u64) -> u64 {
    mask(bits)
        & match op {
            RmwOp::Add => old.wrapping_add(v),
            RmwOp::Sub => old.wrapping_sub(v),
            RmwOp::And => old & v,
            RmwOp::Or => old | v,
            RmwOp::Xor => old ^ v,
            RmwOp::Xchg => v,
            RmwOp::UMin => old.min(v),
            RmwOp::UMax => old.max(v),
            RmwOp::SMin if sx(v, bits) < sx(old, bits) => v,
            RmwOp::SMax if sx(v, bits) > sx(old, bits) => v,
            RmwOp::SMin | RmwOp::SMax => old,
        }
}

fn left(u: u64, m: u64) -> u64 {
    if u == 0 { 0 } else { u64::MAX << u.trailing_zeros() & m }
}
fn all(u: u64, m: u64) -> u64 {
    if u == 0 { 0 } else { m }
}

pub fn bin_undef(op: BinOp, ty: Type, a: u64, ua: u64, b: u64, ub: u64) -> u64 {
    use BinOp::*;
    if ua | ub == 0 {
        return 0;
    }
    let n = ty.scalar_bits();
    let m = mask(n);
    match op {
        And => (ua | ub) & (a | ua) & (b | ub),
        Or => (ua | ub) & (!a | ua) & (!b | ub) & m,
        AndNot => (ua | ub) & (a | ua) & (!b | ub),
        Xor => ua | ub,
        Shl | LShr | AShr | Rotl | Rotr if ua == 0 && (a & m == 0 || a & m == m && matches!(op, AShr | Rotl | Rotr)) => 0,
        Add | Sub => left(ua | ub, m),
        Mul => {
            let from = |u: u64, by: u64| if u == 0 { u64::BITS } else { u.trailing_zeros() + by.trailing_zeros() };
            u64::MAX.checked_shl(from(ua, b & m | ub).min(from(ub, a & m | ua))).unwrap_or(0) & m
        }
        Shl | LShr | AShr | Rotl | Rotr if ub & (n - 1) as u64 == 0 => bin(op, ty, ua, b).unwrap(),
        SMin | SMax | UMax => (ua | ub | a ^ b) & m,
        UMin | UMulHi => {
            let below = m & u64::MAX.checked_shr(((a | ua) & m).min((b | ub) & m).leading_zeros()).unwrap_or(0);
            if op == UMin { (ua | ub | a ^ b) & below } else { below }
        }
        FCopysign => ua & (m >> 1) | ub & !(m >> 1) & m,
        _ => m,
    }
}
pub fn un_undef(op: UnOp, ty: Type, ua: u64) -> u64 {
    use UnOp::*;
    if ua == 0 {
        return 0;
    }
    let m = mask(ty.scalar_bits());
    match op {
        Not | FNeg => ua,
        FAbs => ua & m >> 1,
        Bswap | Bitrev => un(op, ty, ua),
        Neg => left(ua, m),
        Popcnt | Clz | Ctz => mask(ty.scalar_bits().ilog2() + 1) & m,
        _ => m,
    }
}
pub fn cast_undef(op: CastOp, from: Type, to: Type, ua: u64) -> u64 {
    match op {
        CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Exact | CastOp::Bitcast | CastOp::PtrToInt | CastOp::IntToPtr => cast(op, from, to, ua),
        _ => all(ua, mask(to.scalar_bits())),
    }
}
#[inline]
pub fn cmp_undef(cc: Cc, bits: u32, a: u64, ua: u64, b: u64, ub: u64) -> bool {
    let u = ua | ub;
    if u == 0 {
        return false;
    }
    let (order, sign) = match cc {
        Cc::Eq | Cc::Ne => return (a ^ b) & !u == 0,
        Cc::Slt => (Cc::Ult, 1 << (bits - 1)),
        Cc::Sle => (Cc::Ule, 1 << (bits - 1)),
        Cc::Sgt => (Cc::Ugt, 1 << (bits - 1)),
        Cc::Sge => (Cc::Uge, 1 << (bits - 1)),
        cc => (cc, 0),
    };
    let (a, b) = (a ^ sign, b ^ sign);
    cmp(order, bits, a & !ua, b | ub) != cmp(order, bits, a | ua, b & !ub)
}
