#include "common.h"

KERNEL void sub_saturate(const uint8_t *restrict a, const uint8_t *restrict b, uint8_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) o[i] = a[i] > b[i] ? (uint8_t)(a[i] - b[i]) : 0;
}

KERNEL void distance_u8(const uint8_t *restrict a, const uint8_t *restrict b, uint8_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) o[i] = (uint8_t)(a[i] > b[i] ? a[i] - b[i] : b[i] - a[i]);
}

KERNEL void add_saturate_i32(const int32_t *restrict a, const int32_t *restrict b, int32_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) {
        int64_t s = (int64_t)a[i] * 65536 + (int64_t)b[i] * 65536;
        o[i] = s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : (int32_t)s;
    }
}

KERNEL void scale_q15(const int16_t *restrict a, int16_t k, int16_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) o[i] = (int16_t)((a[i] * k + 16384) >> 15);
}

KERNEL size_t bounce_back(const int32_t *restrict v, int32_t *restrict x, int32_t limit, size_t n) {
    size_t turned = 0;
    for (size_t i = 0; i < n; i++) {
        int32_t y;
        if (__builtin_add_overflow(x[i], v[i], &y)) abort();
        if (y > limit) { y = limit - (y - limit) / 4; turned++; }
        if (y < 0) { if (y == INT32_MIN) abort(); y = -y; turned++; }
        x[i] = y;
    }
    return turned;
}

KERNEL void raise_where(uint32_t *restrict a, const uint8_t *restrict b, uint8_t k, size_t n) {
    for (size_t i = 0; i < n; i++) if (b[i] > k && __builtin_add_overflow(a[i], 1, &a[i])) abort();
}

KERNEL void buckets_f32(const float *restrict a, uint32_t *restrict b, size_t n) {
    memset(b, 0, 64 * 4);
    for (size_t i = 0; i < n; i++) {
        int32_t k = (int32_t)(a[i] * 0.5f);
        b[k < 0 ? 0 : k > 63 ? 63 : k]++;
    }
}

KERNEL void weigh_buckets(const uint8_t *restrict a, const float *restrict w, float *restrict b, size_t n) {
    memset(b, 0, 256 * 4);
    for (size_t i = 0; i < n; i++) b[a[i]] += w[i];
}

KERNEL void running_count(const uint8_t *restrict a, uint8_t k, int32_t *restrict b, size_t n) {
    int32_t c = 0;
    for (size_t i = 0; i < n; i++) { c += a[i] == k; b[i] = c; }
}

KERNEL void mean_of_three(const uint16_t *restrict a, uint16_t *restrict b, size_t n) {
    for (size_t i = 1; i + 1 < n; i++) b[i] = (uint16_t)(((uint32_t)a[i - 1] + a[i] + a[i + 1]) / 3);
}

MAIN(
    EFFECT("sub_saturate", sub_saturate(d.b1, d.b2, d.b3, n))
    EFFECT("distance_u8", distance_u8(d.b1, d.b2, d.b3, n))
    EFFECT("add_saturate_i32", add_saturate_i32(d.i1, d.i2, d.i3, n))
    EFFECT("scale_q15", scale_q15(d.s1, 20000, d.s3, n))
    VALUE("bounce_back", bounce_back(d.i1, d.i3, 1000000, n))
    EFFECT("raise_where", raise_where((uint32_t *)d.i3, d.b1, 128, n))
    EFFECT("buckets_f32", buckets_f32(d.f1, (uint32_t *)d.i3, n))
    EFFECT("weigh_buckets", weigh_buckets(d.b1, d.f1, d.f3, n))
    EFFECT("running_count", running_count(d.text, ' ', d.i3, n))
    EFFECT("mean_of_three", mean_of_three((uint16_t *)d.s1, (uint16_t *)d.s3, n))
)
