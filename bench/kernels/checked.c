#include "common.h"

static int32_t add32(int32_t a, int32_t b) { int32_t r; if (__builtin_add_overflow(a, b, &r)) __builtin_trap(); return r; }
static int32_t mul32(int32_t a, int32_t b) { int32_t r; if (__builtin_mul_overflow(a, b, &r)) __builtin_trap(); return r; }
static int64_t add64(int64_t a, int64_t b) { int64_t r; if (__builtin_add_overflow(a, b, &r)) __builtin_trap(); return r; }
static int64_t mul64(int64_t a, int64_t b) { int64_t r; if (__builtin_mul_overflow(a, b, &r)) __builtin_trap(); return r; }
static size_t bound(size_t i, size_t n) { if (i >= n) __builtin_trap(); return i; }

KERNEL int32_t checked_sum(const int32_t *a, size_t n) {
    int32_t s = 0;
    for (size_t i = 0; i < n; i++) s = add32(s, a[i]);
    return s;
}

KERNEL int64_t checked_dot(const int32_t *a, const int32_t *b, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s = add64(s, mul64(a[i], b[i]));
    return s;
}

KERNEL void checked_add(const int32_t *restrict a, const int32_t *restrict b, int32_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) c[i] = add32(a[i], b[i]);
}

KERNEL void checked_scale(const int32_t *restrict a, int32_t k, int32_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) c[i] = mul32(a[i], k);
}

KERNEL uint64_t checked_index(const uint32_t *at, const int32_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += (uint32_t)a[bound(at[i], n)];
    return s;
}

KERNEL int32_t checked_horner(const uint8_t *a, size_t n) {
    int32_t s = 0;
    for (size_t i = 0; i < n; i++) s = add32(mul32(s % 1000, 31), a[i]);
    return s;
}

KERNEL int64_t checked_sum64(const int32_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s = add64(s, a[i]);
    return s;
}

MAIN(
    VALUE("checked_sum", (uint32_t)checked_sum(d.i1, n))
    VALUE("checked_dot", checked_dot(d.i1, d.i2, n))
    EFFECT("checked_add", checked_add(d.i1, d.i2, d.i3, n))
    EFFECT("checked_scale", checked_scale(d.i1, (int32_t)(r % 100), d.i3, n))
    VALUE("checked_index", checked_index(d.u1, d.i1, n))
    VALUE("checked_horner", (uint32_t)checked_horner(d.b1, n))
    VALUE("checked_sum64", checked_sum64(d.i1, n))
)
