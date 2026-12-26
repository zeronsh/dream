pub fn double(a: f64, b: f64, c: f64) -> f64 {
    if cfg!(windows) { exact(a, b, c, DOUBLE) } else { a.mul_add(b, c) }
}

pub fn single(a: f32, b: f32, c: f32) -> f32 {
    if cfg!(windows) { exact(a.into(), b.into(), c.into(), SINGLE) as f32 } else { a.mul_add(b, c) }
}

#[derive(Clone, Copy)]
struct Precision {
    bits: i32,
    least: i32,
    greatest: i32,
}
const DOUBLE: Precision = Precision { bits: 53, least: -1074, greatest: 1023 };
const SINGLE: Precision = Precision { bits: 24, least: -149, greatest: 127 };
const TOP: u32 = 125;

fn parts(x: f64) -> (u128, i32) {
    let (exponent, low) = ((x.to_bits() >> 52 & 0x7ff) as i32, x.to_bits() & ((1 << 52) - 1));
    if exponent == 0 { (low as u128, -1074) } else { ((low | 1 << 52) as u128, exponent - 1075) }
}

fn raised(m: u128, e: i32) -> (u128, i32) {
    let by = m.leading_zeros() as i32 - (127 - TOP as i32);
    (m << by, e - by)
}

fn exact(a: f64, b: f64, c: f64, to: Precision) -> f64 {
    if !(a.is_finite() && b.is_finite() && c.is_finite()) || a == 0.0 || b == 0.0 {
        return if a.is_finite() && b.is_finite() && !c.is_finite() { c + 0.0 } else { a * b + c };
    }
    let is_below = a.is_sign_negative() != b.is_sign_negative();
    let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
    let product = raised(ma * mb, ea + eb);
    if c == 0.0 {
        return rounded(is_below, product.0, product.1, to);
    }
    let (mc, ec) = parts(c);
    let other = raised(mc, ec);
    let (large, small, is_negative) = if (product.1, product.0) >= (other.1, other.0) { (product, other, is_below) } else { (other, product, c.is_sign_negative()) };
    let by = (large.1 - small.1) as u32;
    let lost = by > 127 || small.0 & ((1 << by) - 1) != 0;
    let near = small.0.checked_shr(by).unwrap_or(0) | lost as u128;
    let sum = if is_below == c.is_sign_negative() { large.0 + near } else { large.0 - near };
    if sum == 0 { 0.0 } else { rounded(is_negative, sum, large.1, to) }
}

fn rounded(is_negative: bool, m: u128, e: i32, to: Precision) -> f64 {
    let highest = e + 127 - m.leading_zeros() as i32;
    let last = (highest + 1 - to.bits).max(to.least);
    let by = last - e;
    let kept = if by <= 0 {
        m << -by
    } else if by > 127 {
        0
    } else {
        let (whole, rest, half) = (m >> by, m & ((1 << by) - 1), 1 << (by - 1));
        whole + (rest > half || rest == half && whole & 1 == 1) as u128
    };
    let size = if kept == 0 {
        0.0
    } else if last + 127 - kept.leading_zeros() as i32 > to.greatest {
        f64::INFINITY
    } else {
        scaled(kept as u64, last)
    };
    if is_negative { -size } else { size }
}

fn scaled(m: u64, e: i32) -> f64 {
    let half = e / 2;
    m as f64 * power(half) * power(e - half)
}

fn power(e: i32) -> f64 {
    f64::from_bits(((e + 1023) as u64) << 52)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_arch = "x86_64")]
    fn right(a: f64, b: f64, c: f64) -> Option<f64> {
        use std::arch::x86_64::*;
        #[target_feature(enable = "fma")]
        fn asked(a: f64, b: f64, c: f64) -> f64 {
            _mm_cvtsd_f64(_mm_fmadd_sd(_mm_set_sd(a), _mm_set_sd(b), _mm_set_sd(c)))
        }
        is_x86_feature_detected!("fma").then(|| unsafe { asked(a, b, c) })
    }
    #[cfg(target_arch = "x86_64")]
    fn right_single(a: f32, b: f32, c: f32) -> Option<f32> {
        use std::arch::x86_64::*;
        #[target_feature(enable = "fma")]
        fn asked(a: f32, b: f32, c: f32) -> f32 {
            _mm_cvtss_f32(_mm_fmadd_ss(_mm_set_ss(a), _mm_set_ss(b), _mm_set_ss(c)))
        }
        is_x86_feature_detected!("fma").then(|| unsafe { asked(a, b, c) })
    }
    #[cfg(not(target_arch = "x86_64"))]
    fn right(a: f64, b: f64, c: f64) -> Option<f64> {
        Some(a.mul_add(b, c))
    }
    #[cfg(not(target_arch = "x86_64"))]
    fn right_single(a: f32, b: f32, c: f32) -> Option<f32> {
        Some(a.mul_add(b, c))
    }

    #[test]
    fn a_product_and_a_sum_are_rounded_once() {
        let edges = [0.0, -0.0, 1.0, -1.0, 1.0 + f64::EPSILON, 0.5, 3.0, f64::MAX, f64::MIN, f64::MIN_POSITIVE, 5e-324, -5e-324, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 1e-308, 1.7e308, f32::MAX as f64, 1e-45, 1.1754942e-38];
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let check = |a: f64, b: f64, c: f64| {
            for (got, wanted) in [(exact(a, b, c, DOUBLE), right(a, b, c)), (double(a, b, c), right(a, b, c))] {
                let is_same = wanted.is_none_or(|w| got.to_bits() == w.to_bits() || got.is_nan() && w.is_nan());
                assert!(is_same, "{a:e} * {b:e} + {c:e}: {got:e} for {wanted:?}");
            }
            let (a, b, c) = (a as f32, b as f32, c as f32);
            for (got, wanted) in [(exact(a.into(), b.into(), c.into(), SINGLE) as f32, right_single(a, b, c)), (single(a, b, c), right_single(a, b, c))] {
                let is_same = wanted.is_none_or(|w| got.to_bits() == w.to_bits() || got.is_nan() && w.is_nan());
                assert!(is_same, "{a:e} * {b:e} + {c:e}: {got:e} for {wanted:?}");
            }
        };
        for a in edges {
            for b in edges {
                edges.iter().for_each(|c| check(a, b, *c));
            }
        }
        for i in 0..400_000u64 {
            let mut number = |exponent: i64| {
                let bits = next();
                let low = [bits, bits & bits << 9 & bits << 20, bits | u64::MAX >> 13, bits & u64::MAX << 45][(bits >> 60 & 3) as usize];
                f64::from_bits(bits & 1 << 63 | (exponent.clamp(0, 2046) as u64) << 52 | low & u64::MAX >> 12)
            };
            let (ea, eb, near) = match i % 4 {
                0 => (1023 + (i / 4 % 41) as i64 - 20, 1023 - (i / 164 % 41) as i64 + 20, i as i64 % 131 - 65),
                1 => (i as i64 % 700, 1100 - i as i64 / 700 % 500, i as i64 % 119 - 59),
                2 => (1023 - (i % 75) as i64, 1023 - (i / 75 % 80) as i64, i as i64 % 57 - 28),
                _ => (1023 + (i % 1000) as i64, 1023 + (i / 1000 % 1000) as i64, i as i64 % 113 - 56),
            };
            let (a, b) = (number(ea), number(eb));
            let c = number(ea + eb - 1023 + near);
            check(a, b, c);
            check(a, b, -(a * b));
        }
    }
}
