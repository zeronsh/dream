#include "common.h"

KERNEL void normalize_u8(const uint8_t *restrict a, float *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = ((float)a[i] - 127.5f) * (1.0f / 128.0f);
}

KERNEL void widen_mul(const int16_t *restrict a, const int16_t *restrict b, int32_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) c[i] = (int32_t)a[i] * (int32_t)b[i];
}

KERNEL void rgb_to_gray(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (uint8_t)((77u * a[3 * i] + 150u * a[3 * i + 1] + 29u * a[3 * i + 2]) >> 8);
}

KERNEL void blend_u8(const uint8_t *restrict a, const uint8_t *restrict b, uint8_t k, uint8_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) c[i] = (uint8_t)((a[i] * k + b[i] * (255 - k) + 128) >> 8);
}

KERNEL void narrow_f64(const double *restrict a, float *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (float)a[i];
}

KERNEL void add_saturate(const uint8_t *restrict a, const uint8_t *restrict b, uint8_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned s = (unsigned)a[i] + b[i];
        c[i] = (uint8_t)(s > 255 ? 255 : s);
    }
}

KERNEL void clamp_i16(const int32_t *restrict a, int16_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        int32_t x = a[i] / 4;
        b[i] = (int16_t)(x < -1000 ? -1000 : x > 1000 ? 1000 : x);
    }
}

KERNEL void quantize_f32(const float *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (int32_t)(a[i] * 10.0f);
}

KERNEL void quantize_clamped_f32(const float *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        float x = a[i] * 10.0f;
        x = x < -1000.0f ? -1000.0f : x;
        b[i] = (int32_t)(x > 1000.0f ? 1000.0f : x);
    }
}

KERNEL void divide_const(const uint32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (int32_t)(a[i] / 10u);
}

KERNEL void ints_to_f64(const int32_t *restrict a, double *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (double)a[i] * 0.5;
}

MAIN(
    EFFECT("normalize_u8", normalize_u8(d.b1, d.f3, n))
    EFFECT("widen_mul", widen_mul(d.s1, d.s2, d.i3, n))
    EFFECT("rgb_to_gray", rgb_to_gray(d.b1, d.b3, n / 3))
    EFFECT("blend_u8", blend_u8(d.b1, d.b2, (uint8_t)r, d.b3, n))
    EFFECT("narrow_f64", narrow_f64(d.d1, d.f3, n))
    EFFECT("add_saturate", add_saturate(d.b1, d.b2, d.b3, n))
    EFFECT("clamp_i16", clamp_i16(d.i1, d.s3, n))
    EFFECT("quantize_f32", quantize_f32(d.f1, d.i3, n))
    EFFECT("quantize_clamped_f32", quantize_clamped_f32(d.f1, d.i3, n))
    EFFECT("divide_const", divide_const(d.u2, d.i3, n))
    EFFECT("ints_to_f64", ints_to_f64(d.i1, d.d3, n))
)
