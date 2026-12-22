mod common;

#[inline(never)]
fn smooth_f32(a: &[f32], b: &mut [f32]) {
    let n = a.len();
    for (w, b) in a.windows(3).zip(&mut b[1..n - 1]) {
        *b = (w[0] + w[1] + w[2]) * 0.25;
    }
}

#[inline(never)]
fn jacobi_f32(a: &[f32], b: &mut [f32], side: usize) {
    for r in 1..side - 1 {
        let (up, mid, down) = (&a[(r - 1) * side..][..side], &a[r * side..][..side], &a[(r + 1) * side..][..side]);
        let out = &mut b[r * side..][..side];
        for c in 1..side - 1 {
            out[c] = 0.25 * (up[c] + down[c] + mid[c - 1] + mid[c + 1]);
        }
    }
}

#[inline(never)]
fn heat_f64(a: &[f64], b: &mut [f64], side: usize, k: f64) {
    for r in 1..side - 1 {
        let (up, mid, down) = (&a[(r - 1) * side..][..side], &a[r * side..][..side], &a[(r + 1) * side..][..side]);
        let out = &mut b[r * side..][..side];
        for c in 1..side - 1 {
            out[c] = mid[c] + k * (up[c] + down[c] + mid[c - 1] + mid[c + 1] - 4.0 * mid[c]);
        }
    }
}

#[inline(never)]
fn blur_u8(a: &[u8], b: &mut [u8]) {
    let n = a.len();
    for (w, b) in a.windows(3).zip(&mut b[1..n - 1]) {
        *b = ((w[0] as u32 + 2 * w[1] as u32 + w[2] as u32 + 2) >> 2) as u8;
    }
}

#[inline(never)]
fn sobel_i16(a: &[u8], b: &mut [i16], side: usize) {
    for r in 1..side - 1 {
        let (up, mid, down) = (&a[(r - 1) * side..][..side], &a[r * side..][..side], &a[(r + 1) * side..][..side]);
        let out = &mut b[r * side..][..side];
        let at = |row: &[u8], c: usize| row[c] as i32;
        for c in 1..side - 1 {
            let gx = at(up, c + 1) + 2 * at(mid, c + 1) + at(down, c + 1) - at(up, c - 1) - 2 * at(mid, c - 1) - at(down, c - 1);
            let gy = at(down, c - 1) + 2 * at(down, c) + at(down, c + 1) - at(up, c - 1) - 2 * at(up, c) - at(up, c + 1);
            out[c] = (gx.abs() + gy.abs()) as i16;
        }
    }
}

#[inline(never)]
fn life_u8(a: &[u8], b: &mut [u8], side: usize) {
    for r in 1..side - 1 {
        let (up, mid, down) = (&a[(r - 1) * side..][..side], &a[r * side..][..side], &a[(r + 1) * side..][..side]);
        let out = &mut b[r * side..][..side];
        let at = |row: &[u8], c: usize| row[c] & 1;
        for c in 1..side - 1 {
            let k = at(up, c - 1) + at(up, c) + at(up, c + 1) + at(mid, c - 1) + at(mid, c + 1) + at(down, c - 1) + at(down, c) + at(down, c + 1);
            out[c] = (k == 3 || (k == 2 && at(mid, c) == 1)) as u8;
        }
    }
}

#[inline(never)]
fn convolve5_i32(a: &[i32], k: &[i32; 5], b: &mut [i32]) {
    for (w, b) in a.windows(5).zip(b) {
        *b = w.iter().zip(k).fold(0i32, |s, (x, k)| s.wrapping_add(x.wrapping_mul(*k)));
    }
}

cases! { d, n, side, r;
    effect "smooth_f32" smooth_f32(&d.f1, &mut d.f3);
    effect "jacobi_f32" jacobi_f32(&d.f1, &mut d.f3, side);
    effect "heat_f64" heat_f64(&d.d1, &mut d.d3, side, 0.1);
    effect "blur_u8" blur_u8(&d.b1, &mut d.b3);
    effect "sobel_i16" sobel_i16(&d.b1, &mut d.s3, side);
    effect "life_u8" life_u8(&d.b1, &mut d.b3, side);
    effect "convolve5_i32" convolve5_i32(&d.i1, d.i2.first_chunk().unwrap(), &mut d.i3);
}
