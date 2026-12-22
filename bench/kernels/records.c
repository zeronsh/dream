#include "common.h"

KERNEL void lengths_aos(const Point *restrict p, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = __builtin_sqrtf(p[i].x * p[i].x + p[i].y * p[i].y + p[i].z * p[i].z);
}

KERNEL void lengths_soa(const float *restrict x, const float *restrict y, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = __builtin_sqrtf(x[i] * x[i] + y[i] * y[i]);
}

KERNEL void advance_aos(Particle *p, size_t n, double dt) {
    for (size_t i = 0; i < n; i++) {
        p[i].x += dt * p[i].vx;
        p[i].y += dt * p[i].vy;
        p[i].z += dt * p[i].vz;
    }
}

KERNEL void advance_soa(double *restrict x, const double *restrict v, size_t n, double dt) {
    for (size_t i = 0; i < n; i++) x[i] += dt * v[i];
}

KERNEL void scale_mass(Point *p, size_t n, float k) {
    for (size_t i = 0; i < n; i++) p[i].m *= k;
}

KERNEL void complex_mul(const float *restrict a, const float *restrict b, float *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float ar = a[2 * i], ai = a[2 * i + 1], br = b[2 * i], bi = b[2 * i + 1];
        c[2 * i] = ar * br - ai * bi;
        c[2 * i + 1] = ar * bi + ai * br;
    }
}

KERNEL double center_of_mass(const Point *p, size_t n) {
    double x = 0, m = 0;
    for (size_t i = 0; i < n; i++) {
        x += (double)(p[i].x * p[i].m);
        m += (double)p[i].m;
    }
    return x / m;
}

KERNEL void split_pairs(const int32_t *restrict a, int32_t *restrict b, size_t half) {
    for (size_t i = 0; i < half; i++) {
        b[i] = a[2 * i];
        b[half + i] = a[2 * i + 1];
    }
}

MAIN(
    EFFECT("lengths_aos", lengths_aos(d.points, d.f3, n))
    EFFECT("lengths_soa", lengths_soa(d.f1, d.f2, d.f3, n))
    EFFECT("advance_aos", advance_aos(d.particles, n, 0.01))
    EFFECT("advance_soa", advance_soa(d.d3, d.d1, n, 0.01))
    EFFECT("scale_mass", scale_mass(d.points, n, 1.0001f))
    EFFECT("complex_mul", complex_mul(d.f1, d.f2, d.f3, n / 2))
    VALUE("center_of_mass", bits64(center_of_mass(d.points, n)))
    EFFECT("split_pairs", split_pairs(d.i1, d.i3, n / 2))
)
