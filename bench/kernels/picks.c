#include "common.h"
#include <math.h>

KERNEL size_t argmax_f32(const float *a, size_t n) {
    size_t at = 0;
    for (size_t i = 1; i < n; i++) if (a[i] > a[at]) at = i;
    return at;
}

KERNEL size_t last_min(const int32_t *a, size_t n) {
    int32_t least = INT32_MAX;
    size_t at = 0;
    for (size_t i = 0; i < n; i++) if (a[i] <= least) { least = a[i]; at = i; }
    return at;
}

KERNEL double min_and_max(const double *a, size_t n) {
    double lo = a[0], hi = a[0];
    for (size_t i = 1; i < n; i++) {
        if (a[i] < lo) lo = a[i];
        if (a[i] > hi) hi = a[i];
    }
    return hi - lo;
}

KERNEL int32_t max_where(const int32_t *a, const uint8_t *b, uint8_t k, size_t n) {
    int32_t m = INT32_MIN;
    for (size_t i = 0; i < n; i++) if (b[i] < k && a[i] > m) m = a[i];
    return m;
}

KERNEL size_t first_above(const double *a, double k, size_t n) {
    for (size_t i = 0; i < n; i++) if (a[i] > k) return i;
    return n;
}

KERNEL size_t last_index_of(const int32_t *a, int32_t x, size_t n) {
    for (size_t i = n; i-- > 0;) if (a[i] == x) return i;
    return n;
}

KERNEL int is_sorted(const int32_t *a, size_t n) {
    for (size_t i = 1; i < n; i++) if (a[i - 1] > a[i]) return 0;
    return 1;
}

KERNEL int nearly_equal(const double *a, const double *b, double e, size_t n) {
    for (size_t i = 0; i < n; i++) if (fabs(a[i] - b[i]) > e) return 0;
    return 1;
}

KERNEL size_t places_above(const int32_t *restrict a, int32_t k, int32_t *restrict b, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) if (a[i] > k) b[c++] = (int32_t)i;
    return c;
}

KERNEL size_t without_spaces(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) if (a[i] != ' ') b[c++] = a[i];
    return c;
}

KERNEL void clamp_f32(const float *restrict a, float *restrict b, float lo, float hi, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[i] < lo ? lo : a[i] > hi ? hi : a[i];
}

KERNEL void clip_in_place(int16_t *a, int16_t k, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (a[i] > k) a[i] = k;
        else if (a[i] < -k) a[i] = (int16_t)-k;
    }
}

KERNEL void choose_by_flag(const uint8_t *restrict c, const float *restrict a, const float *restrict b, float *restrict o, size_t n) {
    for (size_t i = 0; i < n; i++) o[i] = c[i] & 1 ? a[i] : b[i];
}

KERNEL uint64_t four_classes(const uint8_t *a, size_t n) {
    uint64_t letters = 0, digits = 0, spaces = 0, others = 0;
    for (size_t i = 0; i < n; i++) {
        uint8_t x = a[i];
        if ((x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z')) letters++;
        else if (x >= '0' && x <= '9') digits++;
        else if (x == ' ' || x == '\n') spaces++;
        else others++;
    }
    return letters * 1000003 + digits * 10007 + spaces * 101 + others;
}

MAIN(
    VALUE("argmax_f32", argmax_f32(d.f1, n))
    VALUE("last_min", last_min(d.i2, n))
    VALUE("min_and_max", bits64(min_and_max(d.d1, n)))
    VALUE("max_where", max_where(d.i1, d.b1, 40, n))
    VALUE("first_above", first_above(d.d1, 1000.0, n))
    VALUE("last_index_of", last_index_of(d.sorted, -1, n))
    VALUE("is_sorted", is_sorted(d.sorted, n))
    VALUE("nearly_equal", nearly_equal(d.d1, d.d2, 1000.0, n))
    VALUE("places_above", places_above(d.i1, 1000, d.i3, n))
    VALUE("without_spaces", without_spaces(d.text, d.b3, n))
    EFFECT("clamp_f32", clamp_f32(d.f1, d.f3, 10.0f, 90.0f, n))
    EFFECT("clip_in_place", { memcpy(d.s3, d.s1, n * 2); clip_in_place(d.s3, 9000, n); })
    EFFECT("choose_by_flag", choose_by_flag(d.b1, d.f1, d.f2, d.f3, n))
    VALUE("four_classes", four_classes(d.text, n))
)
