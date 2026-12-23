#include "common.h"

KERNEL void interleave_f32(const float *restrict a, const float *restrict b, float *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) { o[2 * i] = a[i]; o[2 * i + 1] = b[i]; }
}

KERNEL void stereo_to_mono(const int16_t *restrict a, int16_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (int16_t)((a[2 * i] + a[2 * i + 1]) / 2);
}

KERNEL void reverse_copy(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[n - 1 - i];
}

KERNEL void reverse_in_place(double *a, size_t n) {
    for (size_t i = 0, j = n; i + 1 < j; i++) { j--; double t = a[i]; a[i] = a[j]; a[j] = t; }
}

KERNEL void every_third(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n / 3; i++) b[i] = a[3 * i];
}

KERNEL void spread_by_four(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n / 4; i++) b[4 * i] = a[i];
}

KERNEL void make_room(int32_t *a, size_t at, int32_t x, size_t n) {
    for (size_t i = n - 1; i > at; i--) a[i] = a[i - 1];
    a[at] = x;
}

KERNEL void swap_neighbours(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i + 1 < n; i += 2) { b[i] = a[i + 1]; b[i + 1] = a[i]; }
}

KERNEL void fill_places(double *a, double k, size_t n) {
    for (size_t i = 0; i < n; i++) a[i] = (double)i * k;
}

KERNEL void sum_from_behind(const double *restrict a, double *restrict b, size_t n) {
    double s = 0;
    for (size_t i = n; i-- > 0;) { s += a[i]; b[i] = s; }
}

KERNEL void words_to_f64(const uint64_t *restrict a, double *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (double)a[i];
}

KERNEL void u32_to_f32(const uint32_t *restrict a, float *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (float)a[i];
}

KERNEL void unit_to_byte(const float *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float x = a[i] * 2.0f + 0.5f;
        b[i] = (uint8_t)(int32_t)(x < 0.0f ? 0.0f : x > 255.0f ? 255.0f : x);
    }
}

KERNEL void split_colors(const uint32_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        b[4 * i] = (uint8_t)a[i];
        b[4 * i + 1] = (uint8_t)(a[i] >> 8);
        b[4 * i + 2] = (uint8_t)(a[i] >> 16);
        b[4 * i + 3] = (uint8_t)(a[i] >> 24);
    }
}

KERNEL void join_planes(const uint8_t *restrict r, const uint8_t *restrict g, uint8_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) {
        o[4 * i] = r[i];
        o[4 * i + 1] = g[i];
        o[4 * i + 2] = (uint8_t)(r[i] ^ g[i]);
        o[4 * i + 3] = 255;
    }
}

MAIN(
    EFFECT("interleave_f32", interleave_f32(d.f1, d.f2, d.f3, n / 2))
    EFFECT("stereo_to_mono", stereo_to_mono(d.s1, d.s3, n / 2))
    EFFECT("reverse_copy", reverse_copy(d.i1, d.i3, n))
    EFFECT("reverse_in_place", { memcpy(d.d3, d.d1, n * 8); reverse_in_place(d.d3, n); })
    EFFECT("every_third", every_third(d.i1, d.i3, n))
    EFFECT("spread_by_four", spread_by_four(d.i1, d.i3, n))
    EFFECT("make_room", make_room(d.i3, r % 16, (int32_t)r, n))
    EFFECT("swap_neighbours", swap_neighbours(d.b1, d.b3, n))
    EFFECT("fill_places", fill_places(d.d3, 0.25, n))
    EFFECT("sum_from_behind", sum_from_behind(d.d1, d.d3, n))
    EFFECT("words_to_f64", words_to_f64(d.w1, d.d3, n))
    EFFECT("u32_to_f32", u32_to_f32(d.u2, d.f3, n))
    EFFECT("unit_to_byte", unit_to_byte(d.f1, d.b3, n))
    EFFECT("split_colors", split_colors(d.u2, d.b3, n / 4))
    EFFECT("join_planes", join_planes(d.b1, d.b2, d.b3, n / 4))
)
