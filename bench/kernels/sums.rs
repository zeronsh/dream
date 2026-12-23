mod common;

#[inline(never)]
fn mean_i32(a: &[i32]) -> f64 {
    let mut s = 0.0;
    for x in a {
        s += *x as f64;
    }
    s / a.len() as f64
}

#[inline(never)]
fn variance_f64(a: &[f64], m: f64) -> f64 {
    let mut s = 0.0;
    for x in a {
        s += (x - m) * (x - m);
    }
    s
}

#[inline(never)]
fn sum_f32_as_f64(a: &[f32]) -> f64 {
    let mut s = 0.0;
    for x in a {
        s += *x as f64;
    }
    s
}

#[inline(never)]
fn sum_positive(a: &[f64], low: f64) -> f64 {
    let mut s = 0.0;
    for x in a {
        if *x > low {
            s += x;
        }
    }
    s
}

#[inline(never)]
fn dot_f64(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for (x, y) in a.iter().zip(b) {
        s += x * y;
    }
    s
}

#[inline(never)]
fn harmonic(n: usize) -> f64 {
    let mut s = 0.0;
    for i in 1..=n {
        s += 1.0 / i as f64;
    }
    s
}

#[inline(never)]
fn sum_abs(a: &[i32]) -> i64 {
    let mut s = 0i64;
    for x in a {
        s += (*x as i64).abs();
    }
    s
}

#[inline(never)]
fn weighted_place(a: &[u32]) -> u64 {
    let mut s = 0u64;
    for (i, x) in a.iter().enumerate() {
        s += i as u64 * *x as u64;
    }
    s
}

#[inline(never)]
fn sum_where(a: &[u32], b: &[i32], k: i32) -> u32 {
    let mut s = 0u32;
    for (x, y) in a.iter().zip(b) {
        if *y > k {
            s = s.checked_add(*x).unwrap();
        }
    }
    s
}

#[inline(never)]
fn sum_column(a: &[i32]) -> i64 {
    let mut s = 0i64;
    for i in 0..a.len() / 5 {
        s += a[i * 5 + 2] as i64;
    }
    s
}

#[inline(never)]
fn left_and_right(a: &[i16]) -> i64 {
    let (mut l, mut r) = (0i64, 0i64);
    for p in a.chunks_exact(2) {
        l += p[0] as i64;
        r += p[1] as i64;
    }
    l * 3 + r
}

#[inline(never)]
fn count_changes(a: &[i32]) -> usize {
    let mut c = 0;
    for i in 1..a.len() {
        if a[i] != a[i - 1] {
            c += 1;
        }
    }
    c
}

#[inline(never)]
fn sum_until(a: &[u8], end: u8) -> u64 {
    let mut s = 0u64;
    for x in a {
        if *x == end {
            break;
        }
        s += *x as u64;
    }
    s
}

#[inline(never)]
fn row_sums(a: &[f32], b: &mut [f32], side: usize) {
    for (row, out) in a.chunks_exact(side).zip(b).take(side) {
        let mut s = 0.0;
        for x in row {
            s += x;
        }
        *out = s;
    }
}

#[inline(never)]
fn column_sums(a: &[i32], b: &mut [i32], side: usize) {
    for row in a.chunks_exact(side).take(side) {
        for (x, y) in b.iter_mut().zip(row) {
            *x = x.wrapping_add(*y);
        }
    }
}

cases! { d, n, side, r;
    value "mean_i32" mean_i32(&d.i1).to_bits();
    value "variance_f64" variance_f64(&d.d1, 60.5).to_bits();
    value "sum_f32_as_f64" sum_f32_as_f64(&d.f1).to_bits();
    value "sum_positive" sum_positive(&d.d1, 60.0).to_bits();
    value "dot_f64" dot_f64(&d.d1, &d.d2).to_bits();
    value "harmonic" harmonic(n).to_bits();
    value "sum_abs" sum_abs(&d.i1);
    value "weighted_place" weighted_place(&d.u1);
    value "sum_where" sum_where(&d.u1, &d.i2, 100);
    value "sum_column" sum_column(&d.i1);
    value "left_and_right" left_and_right(&d.s1);
    value "count_changes" count_changes(&d.sorted);
    value "sum_until" sum_until(&d.text, 200);
    effect "row_sums" row_sums(&d.f1, &mut d.f3, side);
    effect "column_sums" column_sums(&d.i1, &mut d.i3, side);
}
