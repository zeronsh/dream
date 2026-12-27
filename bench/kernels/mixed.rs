mod common;

#[inline(never)]
fn normalize_u8(a: &[u8], b: &mut [f32]) {
    for (a, b) in a.iter().zip(b) {
        *b = (*a as f32 - 127.5) * (1.0 / 128.0);
    }
}

#[inline(never)]
fn widen_mul(a: &[i16], b: &[i16], c: &mut [i32]) {
    for ((a, b), c) in a.iter().zip(b).zip(c) {
        *c = *a as i32 * *b as i32;
    }
}

#[inline(never)]
fn rgb_to_gray(a: &[u8], b: &mut [u8]) {
    for (a, b) in a.chunks_exact(3).zip(b) {
        *b = ((77 * a[0] as u32 + 150 * a[1] as u32 + 29 * a[2] as u32) >> 8) as u8;
    }
}

#[inline(never)]
fn blend_u8(a: &[u8], b: &[u8], k: u8, c: &mut [u8]) {
    for ((a, b), c) in a.iter().zip(b).zip(c) {
        *c = ((*a as u32 * k as u32 + *b as u32 * (255 - k as u32) + 128) >> 8) as u8;
    }
}

#[inline(never)]
fn narrow_f64(a: &[f64], b: &mut [f32]) {
    for (a, b) in a.iter().zip(b) {
        *b = *a as f32;
    }
}

#[inline(never)]
fn add_saturate(a: &[u8], b: &[u8], c: &mut [u8]) {
    for ((a, b), c) in a.iter().zip(b).zip(c) {
        *c = a.saturating_add(*b);
    }
}

#[inline(never)]
fn clamp_i16(a: &[i32], b: &mut [i16]) {
    for (a, b) in a.iter().zip(b) {
        *b = (a / 4).clamp(-1000, 1000) as i16;
    }
}

#[inline(never)]
fn quantize_f32(a: &[f32], b: &mut [i32]) {
    for (a, b) in a.iter().zip(b) {
        *b = (a * 10.0) as i32;
    }
}

#[inline(never)]
fn quantize_clamped_f32(a: &[f32], b: &mut [i32]) {
    for (a, b) in a.iter().zip(b) {
        *b = (a * 10.0).clamp(-1000.0, 1000.0) as i32;
    }
}

#[inline(never)]
fn divide_const(a: &[u32], b: &mut [i32]) {
    for (a, b) in a.iter().zip(b) {
        *b = (a / 10) as i32;
    }
}

#[inline(never)]
fn ints_to_f64(a: &[i32], b: &mut [f64]) {
    for (a, b) in a.iter().zip(b) {
        *b = *a as f64 * 0.5;
    }
}

cases! { d, n, side, r;
    effect "normalize_u8" normalize_u8(&d.b1, &mut d.f3);
    effect "widen_mul" widen_mul(&d.s1, &d.s2, &mut d.i3);
    effect "rgb_to_gray" rgb_to_gray(&d.b1, &mut d.b3);
    effect "blend_u8" blend_u8(&d.b1, &d.b2, r as u8, &mut d.b3);
    effect "narrow_f64" narrow_f64(&d.d1, &mut d.f3);
    effect "add_saturate" add_saturate(&d.b1, &d.b2, &mut d.b3);
    effect "clamp_i16" clamp_i16(&d.i1, &mut d.s3);
    effect "quantize_f32" quantize_f32(&d.f1, &mut d.i3);
    effect "quantize_clamped_f32" quantize_clamped_f32(&d.f1, &mut d.i3);
    effect "divide_const" divide_const(&d.u2, &mut d.i3);
    effect "ints_to_f64" ints_to_f64(&d.i1, &mut d.d3);
}
