#include "common.h"

KERNEL double mean_i32(const int32_t *a, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s / (double)n;
}

KERNEL double variance_f64(const double *a, double m, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += (a[i] - m) * (a[i] - m);
    return s;
}

KERNEL double sum_f32_as_f64(const float *a, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}

KERNEL double sum_positive(const double *a, double low, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) if (a[i] > low) s += a[i];
    return s;
}

KERNEL double dot_f64(const double *a, const double *b, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += a[i] * b[i];
    return s;
}

KERNEL double harmonic(size_t n) {
    double s = 0;
    for (size_t i = 1; i <= n; i++) s += 1.0 / (double)i;
    return s;
}

KERNEL int64_t sum_abs(const int32_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i] < 0 ? -(int64_t)a[i] : a[i];
    return s;
}

KERNEL uint64_t weighted_place(const uint32_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += (uint64_t)i * a[i];
    return s;
}

KERNEL uint32_t sum_where(const uint32_t *a, const int32_t *b, int32_t k, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) if (b[i] > k && __builtin_add_overflow(s, a[i], &s)) abort();
    return s;
}

KERNEL int64_t sum_column(const int32_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n / 5; i++) s += a[i * 5 + 2];
    return s;
}

KERNEL int64_t left_and_right(const int16_t *a, size_t n) {
    int64_t l = 0, r = 0;
    for (size_t i = 0; i < n / 2; i++) { l += a[2 * i]; r += a[2 * i + 1]; }
    return l * 3 + r;
}

KERNEL size_t count_changes(const int32_t *a, size_t n) {
    size_t c = 0;
    for (size_t i = 1; i < n; i++) if (a[i] != a[i - 1]) c++;
    return c;
}

KERNEL uint64_t sum_until(const uint8_t *a, uint8_t end, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) {
        if (a[i] == end) break;
        s += a[i];
    }
    return s;
}

KERNEL void row_sums(const float *restrict a, float *restrict b, size_t side) {
    for (size_t i = 0; i < side; i++) {
        float s = 0;
        for (size_t j = 0; j < side; j++) s += a[i * side + j];
        b[i] = s;
    }
}

KERNEL void column_sums(const int32_t *restrict a, int32_t *restrict b, size_t side) {
    for (size_t i = 0; i < side; i++)
        for (size_t j = 0; j < side; j++) b[j] = (int32_t)((uint32_t)b[j] + (uint32_t)a[i * side + j]);
}

MAIN(
    VALUE("mean_i32", bits64(mean_i32(d.i1, n)))
    VALUE("variance_f64", bits64(variance_f64(d.d1, 60.5, n)))
    VALUE("sum_f32_as_f64", bits64(sum_f32_as_f64(d.f1, n)))
    VALUE("sum_positive", bits64(sum_positive(d.d1, 60.0, n)))
    VALUE("dot_f64", bits64(dot_f64(d.d1, d.d2, n)))
    VALUE("harmonic", bits64(harmonic(n)))
    VALUE("sum_abs", sum_abs(d.i1, n))
    VALUE("weighted_place", weighted_place(d.u1, n))
    VALUE("sum_where", sum_where(d.u1, d.i2, 100, n))
    VALUE("sum_column", sum_column(d.i1, n))
    VALUE("left_and_right", left_and_right(d.s1, n))
    VALUE("count_changes", count_changes(d.sorted, n))
    VALUE("sum_until", sum_until(d.text, 200, n))
    EFFECT("row_sums", row_sums(d.f1, d.f3, side))
    EFFECT("column_sums", column_sums(d.i1, d.i3, side))
)
