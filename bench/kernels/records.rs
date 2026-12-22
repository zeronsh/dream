mod common;
use common::{Particle, Point};

#[inline(never)]
fn lengths_aos(p: &[Point], out: &mut [f32]) {
    for (p, o) in p.iter().zip(out) {
        *o = (p.x * p.x + p.y * p.y + p.z * p.z).sqrt();
    }
}

#[inline(never)]
fn lengths_soa(x: &[f32], y: &[f32], out: &mut [f32]) {
    for ((x, y), o) in x.iter().zip(y).zip(out) {
        *o = (x * x + y * y).sqrt();
    }
}

#[inline(never)]
fn advance_aos(p: &mut [Particle], dt: f64) {
    for p in p {
        p.x += dt * p.vx;
        p.y += dt * p.vy;
        p.z += dt * p.vz;
    }
}

#[inline(never)]
fn advance_soa(x: &mut [f64], v: &[f64], dt: f64) {
    for (x, v) in x.iter_mut().zip(v) {
        *x += dt * v;
    }
}

#[inline(never)]
fn scale_mass(p: &mut [Point], k: f32) {
    for p in p {
        p.m *= k;
    }
}

#[inline(never)]
fn complex_mul(a: &[f32], b: &[f32], c: &mut [f32]) {
    for ((a, b), c) in a.chunks_exact(2).zip(b.chunks_exact(2)).zip(c.chunks_exact_mut(2)) {
        c[0] = a[0] * b[0] - a[1] * b[1];
        c[1] = a[0] * b[1] + a[1] * b[0];
    }
}

#[inline(never)]
fn center_of_mass(p: &[Point]) -> f64 {
    let (mut x, mut m) = (0.0, 0.0);
    for p in p {
        x += (p.x * p.m) as f64;
        m += p.m as f64;
    }
    x / m
}

#[inline(never)]
fn split_pairs(a: &[i32], b: &mut [i32]) {
    let half = a.len() / 2;
    let (lo, hi) = b.split_at_mut(half);
    for ((a, lo), hi) in a.chunks_exact(2).zip(lo).zip(hi) {
        *lo = a[0];
        *hi = a[1];
    }
}

cases! { d, n, side, r;
    effect "lengths_aos" lengths_aos(&d.points, &mut d.f3);
    effect "lengths_soa" lengths_soa(&d.f1, &d.f2, &mut d.f3);
    effect "advance_aos" advance_aos(&mut d.particles, 0.01);
    effect "advance_soa" advance_soa(&mut d.d3, &d.d1, 0.01);
    effect "scale_mass" scale_mass(&mut d.points, 1.0001);
    effect "complex_mul" complex_mul(&d.f1, &d.f2, &mut d.f3);
    value "center_of_mass" center_of_mass(&d.points).to_bits();
    effect "split_pairs" split_pairs(&d.i1, &mut d.i3);
}
