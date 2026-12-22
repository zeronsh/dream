#include "common.h"

KERNEL int32_t sum_i32(const int32_t *a, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) s += (uint32_t)a[i];
    return (int32_t)s;
}

KERNEL int64_t sum_wide(const int32_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}

KERNEL uint64_t sum_u8(const uint8_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}

KERNEL double sum_f64(const double *a, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}

KERNEL int32_t min_i32(const int32_t *a, size_t n) {
    int32_t m = INT32_MAX;
    for (size_t i = 0; i < n; i++) if (a[i] < m) m = a[i];
    return m;
}

KERNEL float max_f32(const float *a, size_t n) {
    float m = 0;
    for (size_t i = 0; i < n; i++) if (a[i] > m) m = a[i];
    return m;
}

KERNEL uint64_t xor_u64(const uint64_t *a, size_t n) {
    uint64_t x = 0;
    for (size_t i = 0; i < n; i++) x ^= a[i];
    return x;
}

KERNEL int64_t energy_i16(const int16_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s += (int32_t)a[i] * (int32_t)a[i];
    return s;
}

KERNEL size_t count_above(const int32_t *a, size_t n, int32_t limit) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) c += a[i] > limit;
    return c;
}

KERNEL size_t argmin_i32(const int32_t *a, size_t n) {
    size_t at = 0;
    for (size_t i = 1; i < n; i++) if (a[i] < a[at]) at = i;
    return at;
}

KERNEL uint64_t sad_u8(const uint8_t *a, const uint8_t *b, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i] > b[i] ? a[i] - b[i] : b[i] - a[i];
    return s;
}

KERNEL uint64_t range_i32(const int32_t *a, size_t n) {
    int32_t lo = INT32_MAX, hi = INT32_MIN;
    for (size_t i = 0; i < n; i++) {
        if (a[i] < lo) lo = a[i];
        if (a[i] > hi) hi = a[i];
    }
    return (uint64_t)((int64_t)hi - lo);
}

KERNEL int64_t sum_even(const int32_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) if ((a[i] & 1) == 0) s += a[i];
    return s;
}

KERNEL float lanes_f32(const float *a, size_t n) {
    float s[8] = { 0 };
    for (size_t i = 0; i + 8 <= n; i += 8)
        for (int j = 0; j < 8; j++) s[j] += a[i + j];
    return s[0] + s[1] + s[2] + s[3] + s[4] + s[5] + s[6] + s[7];
}

MAIN(
    VALUE("sum_i32", (uint32_t)sum_i32(d.i1, n))
    VALUE("sum_wide", sum_wide(d.i1, n))
    VALUE("sum_u8", sum_u8(d.b1, n))
    VALUE("sum_f64", bits64(sum_f64(d.d1, n)))
    VALUE("min_i32", (uint32_t)min_i32(d.i1, n))
    VALUE("max_f32", bits32(max_f32(d.f1, n)))
    VALUE("xor_u64", xor_u64(d.w1, n))
    VALUE("energy_i16", energy_i16(d.s1, n))
    VALUE("count_above", count_above(d.i1, n, 100))
    VALUE("argmin_i32", argmin_i32(d.i1, n))
    VALUE("sad_u8", sad_u8(d.b1, d.b2, n))
    VALUE("range_i32", range_i32(d.i1, n))
    VALUE("sum_even", sum_even(d.i1, n))
    VALUE("lanes_f32", bits32(lanes_f32(d.f1, n)))
)
