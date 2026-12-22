mod common;
use common::Mat4;

#[inline(never)]
fn dot_f32(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).fold(0.0, |s, (x, y)| s + x * y)
}

#[inline(never)]
fn dot_i32(a: &[i32], b: &[i32]) -> i32 {
    a.iter().zip(b).fold(0i32, |s, (x, y)| s.wrapping_add(x.wrapping_mul(*y)))
}

#[inline(never)]
fn axpy_f32(k: f32, x: &[f32], y: &[f32], out: &mut [f32]) {
    for ((o, x), y) in out.iter_mut().zip(x).zip(y) {
        *o = k * x + y;
    }
}

#[inline(never)]
fn axpy_f64(k: f64, x: &[f64], y: &[f64], out: &mut [f64]) {
    for ((o, x), y) in out.iter_mut().zip(x).zip(y) {
        *o = k * x + y;
    }
}

#[inline(never)]
fn triad_i32(x: &[i32], y: &[i32], k: i32, out: &mut [i32]) {
    for ((o, x), y) in out.iter_mut().zip(x).zip(y) {
        *o = x.wrapping_add(k.wrapping_mul(*y));
    }
}

#[inline(never)]
fn matvec_f32(a: &[f32], x: &[f32], y: &mut [f32], side: usize) {
    for (row, y) in a.chunks_exact(side).zip(y) {
        *y = row.iter().zip(x).fold(0.0, |s, (a, x)| s + a * x);
    }
}

#[inline(never)]
fn vecmat_f32(a: &[f32], x: &[f32], y: &mut [f32], side: usize) {
    let y = &mut y[..side];
    y.fill(0.0);
    for (row, x) in a.chunks_exact(side).zip(x) {
        for (y, a) in y.iter_mut().zip(row) {
            *y += a * x;
        }
    }
}

#[inline(never)]
fn matmul_f32(a: &[f32], b: &[f32], c: &mut [f32], side: usize) {
    c[..side * side].fill(0.0);
    for (out, row) in c.chunks_exact_mut(side).zip(a.chunks_exact(side)) {
        for (x, b) in row.iter().zip(b.chunks_exact(side)) {
            for (o, b) in out.iter_mut().zip(b) {
                *o += x * b;
            }
        }
    }
}

#[inline(never)]
fn matmul_i32(a: &[i32], b: &[i32], c: &mut [i32], side: usize) {
    for i in 0..side {
        for j in 0..side {
            let mut s = 0i32;
            for k in 0..side {
                s = s.wrapping_add(a[i * side + k].wrapping_mul(b[k * side + j]));
            }
            c[i * side + j] = s;
        }
    }
}

#[inline(never)]
fn mat4_mul(a: &[Mat4], b: &[Mat4], c: &mut [Mat4]) {
    for ((c, a), b) in c.iter_mut().zip(a).zip(b) {
        for i in 0..4 {
            for j in 0..4 {
                let mut s = 0.0;
                for k in 0..4 {
                    s += a[i][k] * b[k][j];
                }
                c[i][j] = s;
            }
        }
    }
}

#[inline(never)]
fn mat3_apply(m: &[[f32; 3]; 3], v: &[[f32; 3]], out: &mut [[f32; 3]]) {
    for (o, v) in out.iter_mut().zip(v) {
        for r in 0..3 {
            o[r] = m[r][0] * v[0] + m[r][1] * v[1] + m[r][2] * v[2];
        }
    }
}

#[inline(never)]
fn transpose_f32(a: &[f32], b: &mut [f32], side: usize) {
    for r in 0..side {
        for c in 0..side {
            b[c * side + r] = a[r * side + c];
        }
    }
}

const ROTATION: [[f32; 3]; 3] = [[0.5, 1.5, -2.0], [1.0, -0.25, 3.0], [-1.0, 0.75, 0.5]];

cases! { d, n, side, r;
    value "dot_f32" dot_f32(&d.f1, &d.f2).to_bits();
    value "dot_i32" dot_i32(&d.i1, &d.i2) as u32;
    effect "axpy_f32" axpy_f32(1.5, &d.f1, &d.f2, &mut d.f3);
    effect "axpy_f64" axpy_f64(1.5, &d.d1, &d.d2, &mut d.d3);
    effect "triad_i32" triad_i32(&d.i1, &d.i2, r as i32, &mut d.i3);
    effect "matvec_f32" matvec_f32(&d.f1, &d.f2, &mut d.f3, side);
    effect "vecmat_f32" vecmat_f32(&d.f1, &d.f2, &mut d.f3, side);
    effect "matmul_f32" matmul_f32(&d.f1, &d.f2, &mut d.f3, side);
    effect "matmul_i32" matmul_i32(&d.i1, &d.i2, &mut d.i3, side);
    effect "mat4_mul" mat4_mul(&d.m1, &d.m2, &mut d.m3);
    effect "mat3_apply" mat3_apply(&ROTATION, &d.v1, &mut d.v2);
    effect "transpose_f32" transpose_f32(&d.f1, &mut d.f3, side);
}
