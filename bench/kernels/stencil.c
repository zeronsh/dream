#include "common.h"

KERNEL void smooth_f32(const float *restrict a, float *restrict b, size_t n) {
    for (size_t i = 1; i + 1 < n; i++) b[i] = (a[i - 1] + a[i] + a[i + 1]) * 0.25f;
}

KERNEL void jacobi_f32(const float *restrict a, float *restrict b, size_t side) {
    for (size_t r = 1; r + 1 < side; r++)
        for (size_t c = 1; c + 1 < side; c++) {
            size_t i = r * side + c;
            b[i] = 0.25f * (a[i - side] + a[i + side] + a[i - 1] + a[i + 1]);
        }
}

KERNEL void heat_f64(const double *restrict a, double *restrict b, size_t side, double k) {
    for (size_t r = 1; r + 1 < side; r++)
        for (size_t c = 1; c + 1 < side; c++) {
            size_t i = r * side + c;
            b[i] = a[i] + k * (a[i - side] + a[i + side] + a[i - 1] + a[i + 1] - 4.0 * a[i]);
        }
}

KERNEL void blur_u8(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 1; i + 1 < n; i++) b[i] = (uint8_t)((a[i - 1] + 2 * a[i] + a[i + 1] + 2) >> 2);
}

KERNEL void sobel_i16(const uint8_t *restrict a, int16_t *restrict b, size_t side) {
    for (size_t r = 1; r + 1 < side; r++)
        for (size_t c = 1; c + 1 < side; c++) {
            size_t i = r * side + c;
            int gx = a[i - side + 1] + 2 * a[i + 1] + a[i + side + 1] - a[i - side - 1] - 2 * a[i - 1] - a[i + side - 1];
            int gy = a[i + side - 1] + 2 * a[i + side] + a[i + side + 1] - a[i - side - 1] - 2 * a[i - side] - a[i - side + 1];
            b[i] = (int16_t)((gx < 0 ? -gx : gx) + (gy < 0 ? -gy : gy));
        }
}

KERNEL void life_u8(const uint8_t *restrict a, uint8_t *restrict b, size_t side) {
    for (size_t r = 1; r + 1 < side; r++)
        for (size_t c = 1; c + 1 < side; c++) {
            size_t i = r * side + c;
            uint8_t k = (a[i - side - 1] & 1) + (a[i - side] & 1) + (a[i - side + 1] & 1) + (a[i - 1] & 1) + (a[i + 1] & 1) + (a[i + side - 1] & 1) + (a[i + side] & 1) + (a[i + side + 1] & 1);
            b[i] = k == 3 || (k == 2 && (a[i] & 1));
        }
}

KERNEL void convolve5_i32(const int32_t *restrict a, const int32_t k[5], int32_t *restrict b, size_t n) {
    for (size_t i = 0; i + 5 <= n; i++) {
        uint32_t s = 0;
        for (int j = 0; j < 5; j++) s += (uint32_t)a[i + j] * (uint32_t)k[j];
        b[i] = (int32_t)s;
    }
}

MAIN(
    EFFECT("smooth_f32", smooth_f32(d.f1, d.f3, n))
    EFFECT("jacobi_f32", jacobi_f32(d.f1, d.f3, side))
    EFFECT("heat_f64", heat_f64(d.d1, d.d3, side, 0.1))
    EFFECT("blur_u8", blur_u8(d.b1, d.b3, n))
    EFFECT("sobel_i16", sobel_i16(d.b1, d.s3, side))
    EFFECT("life_u8", life_u8(d.b1, d.b3, side))
    EFFECT("convolve5_i32", convolve5_i32(d.i1, d.i2, d.i3, n))
)
