mod common;

#[inline(never)]
fn sum_i32(a: &[i32]) -> i32 {
    a.iter().fold(0, |s, x| s.wrapping_add(*x))
}

#[inline(never)]
fn sum_wide(a: &[i32]) -> i64 {
    a.iter().map(|x| *x as i64).sum()
}

#[inline(never)]
fn sum_u8(a: &[u8]) -> u64 {
    a.iter().map(|x| *x as u64).sum()
}

#[inline(never)]
fn sum_f64(a: &[f64]) -> f64 {
    a.iter().fold(0.0, |s, x| s + x)
}

#[inline(never)]
fn min_i32(a: &[i32]) -> i32 {
    a.iter().fold(i32::MAX, |m, x| m.min(*x))
}

#[inline(never)]
fn max_f32(a: &[f32]) -> f32 {
    a.iter().fold(0.0, |m, x| if *x > m { *x } else { m })
}

#[inline(never)]
fn xor_u64(a: &[u64]) -> u64 {
    a.iter().fold(0, |s, x| s ^ x)
}

#[inline(never)]
fn energy_i16(a: &[i16]) -> i64 {
    a.iter().map(|x| (*x as i32 * *x as i32) as i64).sum()
}

#[inline(never)]
fn count_above(a: &[i32], limit: i32) -> usize {
    a.iter().filter(|x| **x > limit).count()
}

#[inline(never)]
fn argmin_i32(a: &[i32]) -> usize {
    let mut at = 0;
    for i in 1..a.len() {
        if a[i] < a[at] {
            at = i;
        }
    }
    at
}

#[inline(never)]
fn sad_u8(a: &[u8], b: &[u8]) -> u64 {
    a.iter().zip(b).map(|(x, y)| x.abs_diff(*y) as u64).sum()
}

#[inline(never)]
fn range_i32(a: &[i32]) -> u64 {
    let (lo, hi) = a.iter().fold((i32::MAX, i32::MIN), |(lo, hi), x| (lo.min(*x), hi.max(*x)));
    (hi as i64 - lo as i64) as u64
}

#[inline(never)]
fn sum_even(a: &[i32]) -> i64 {
    a.iter().filter(|x| **x & 1 == 0).map(|x| *x as i64).sum()
}

#[inline(never)]
fn lanes_f32(a: &[f32]) -> f32 {
    let mut s = [0.0f32; 8];
    for c in a.chunks_exact(8) {
        for (s, x) in s.iter_mut().zip(c) {
            *s += x;
        }
    }
    s.iter().fold(0.0, |t, x| t + x)
}

cases! { d, n, side, r;
    value "sum_i32" sum_i32(&d.i1) as u32;
    value "sum_wide" sum_wide(&d.i1);
    value "sum_u8" sum_u8(&d.b1);
    value "sum_f64" sum_f64(&d.d1).to_bits();
    value "min_i32" min_i32(&d.i1) as u32;
    value "max_f32" max_f32(&d.f1).to_bits();
    value "xor_u64" xor_u64(&d.w1);
    value "energy_i16" energy_i16(&d.s1);
    value "count_above" count_above(&d.i1, 100);
    value "argmin_i32" argmin_i32(&d.i1);
    value "sad_u8" sad_u8(&d.b1, &d.b2);
    value "range_i32" range_i32(&d.i1);
    value "sum_even" sum_even(&d.i1);
    value "lanes_f32" lanes_f32(&d.f1).to_bits();
}
