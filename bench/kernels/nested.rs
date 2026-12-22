mod common;

#[inline(never)]
fn mandelbrot(side: usize, limit: u32) -> u32 {
    let mut total = 0;
    for r in 0..side {
        for c in 0..side {
            let (cr, ci) = (c as f64 * 3.0 / side as f64 - 2.0, r as f64 * 2.0 / side as f64 - 1.0);
            let (mut x, mut y, mut k) = (0.0, 0.0, 0);
            while k < limit && x * x + y * y <= 4.0 {
                (x, y) = (x * x - y * y + cr, 2.0 * x * y + ci);
                k += 1;
            }
            total += k;
        }
    }
    total
}

#[inline(never)]
fn collatz(limit: u64) -> u64 {
    let mut most = 0;
    for s in 1..limit {
        let (mut x, mut k) = (s, 0);
        while x != 1 {
            x = if x & 1 == 1 { x.wrapping_mul(3).wrapping_add(1) } else { x / 2 };
            k += 1;
        }
        most = most.max(k);
    }
    most
}

#[inline(never)]
fn horner(x: &[f64], y: &mut [f64]) {
    const C: [f64; 8] = [1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125, 0.015625, 0.0078125];
    for (x, y) in x.iter().zip(y) {
        *y = C.iter().rev().fold(0.0, |s, c| s * x + c);
    }
}

#[inline(never)]
fn edit_distance(a: &[u8], b: &[u8], row: &mut [u32]) -> u32 {
    let n = a.len();
    let row = &mut row[..n + 1];
    for (j, r) in row.iter_mut().enumerate() {
        *r = j as u32;
    }
    for i in 0..n {
        let mut corner = row[0];
        row[0] = i as u32 + 1;
        for j in 0..n {
            let (up, left) = (row[j + 1], row[j]);
            row[j + 1] = corner.wrapping_add((a[i] != b[j]) as u32).min(up.wrapping_add(1)).min(left.wrapping_add(1));
            corner = up;
        }
    }
    row[n]
}

#[inline(never)]
fn sieve(composite: &mut [u8]) -> usize {
    composite.fill(0);
    let mut count = 0;
    for i in 2..composite.len() {
        if composite[i] != 0 {
            continue;
        }
        count += 1;
        let mut j = i * i;
        while j < composite.len() {
            composite[j] = 1;
            j += i;
        }
    }
    count
}

#[inline(never)]
fn nearest_pairs(a: &[i32]) -> u32 {
    let mut best = u32::MAX;
    for i in 0..a.len() {
        for j in i + 1..a.len() {
            best = best.min(a[i].abs_diff(a[j]));
        }
    }
    best
}

#[inline(never)]
fn gcd_all(a: &[u32]) -> u64 {
    let mut s = 0;
    for w in a.windows(2) {
        let (mut x, mut y) = (w[0], w[1]);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        s += x as u64;
    }
    s
}

#[inline(never)]
fn floyd(m: &mut [i32], side: usize) {
    for k in 0..side {
        for i in 0..side {
            let via = m[i * side + k];
            for j in 0..side {
                let x = via.wrapping_add(m[k * side + j]);
                if x < m[i * side + j] {
                    m[i * side + j] = x;
                }
            }
        }
    }
}

cases! { d, n, side, r;
    value "mandelbrot" mandelbrot(side, 50 + r as u32 % 2);
    value "collatz" collatz((n + r % 2) as u64);
    effect "horner" horner(&d.d1, &mut d.d3);
    value "edit_distance" edit_distance(&d.text[..n / 16], &d.b1[..n / 16], &mut d.u2);
    value "sieve" sieve(&mut d.b3[..n]);
    value "nearest_pairs" nearest_pairs(&d.i1[..side * 4]);
    value "gcd_all" gcd_all(&d.u2);
    effect "floyd" { d.i3.copy_from_slice(&d.sorted); d.i3[r % n] = (r % 100) as i32; floyd(&mut d.i3, side); };
}
