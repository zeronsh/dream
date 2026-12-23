#include "common.h"

KERNEL void highest_first(const float *restrict a, float k, uint8_t *restrict b, size_t n) {
    for (size_t j = 0; j < n / 8; j++) {
        uint8_t m = 0;
        for (size_t i = 0; i < 8; i++) m = (uint8_t)(m << 1 | (a[j * 8 + i] > k));
        b[j] = m;
    }
}

KERNEL void lowest_first(const uint8_t *restrict a, uint8_t k, uint64_t *restrict b, size_t n) {
    for (size_t j = 0; j < n / 64; j++) {
        uint64_t m = 0;
        for (size_t i = 0; i < 64; i++) m |= (uint64_t)(a[j * 64 + i] == k) << i;
        b[j] = m;
    }
}

KERNEL void moving_bit(const int16_t *restrict a, const int16_t *restrict b, uint32_t *restrict o, size_t n) {
    for (size_t j = 0; j < n / 32; j++) {
        uint32_t m = 0, bit = 1;
        for (size_t i = 0; i < 32; i++) {
            if (a[j * 32 + i] < b[j * 32 + i]) m |= bit;
            bit <<= 1;
        }
        o[j] = m;
    }
}

KERNEL void bits_to_bytes(const uint64_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[i / 64] >> (i % 64) & 1;
}

KERNEL void flags_of_order(const double *restrict a, const double *restrict b, uint8_t *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) o[i] = (uint8_t)((a[i] < b[i]) | (a[i] == b[i]) << 1 | (a[i] > b[i]) << 2);
}

KERNEL int any_and_all(const float *a, size_t n) {
    int any = 0, all = 1;
    for (size_t i = 0; i < n; i++) { any |= a[i] > 127.0f; all &= a[i] >= 0.0f; }
    return any * 2 + all;
}

MAIN(
    EFFECT("highest_first", highest_first(d.f1, 60.0f, d.b3, n))
    EFFECT("lowest_first", lowest_first(d.text, ' ', d.w3, n))
    EFFECT("moving_bit", moving_bit(d.s1, d.s2, (uint32_t *)d.i3, n))
    EFFECT("bits_to_bytes", bits_to_bytes(d.w1, d.b3, n))
    EFFECT("flags_of_order", flags_of_order(d.d1, d.d2, d.b3, n))
    VALUE("any_and_all", any_and_all(d.f1, n))
)
