#include "common.h"

KERNEL int compare_bytes(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

KERNEL int equal_i32(const int32_t *a, const int32_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) if (a[i] != b[i]) return 0;
    return 1;
}

static uint8_t lower(uint8_t x) { return x >= 'A' && x <= 'Z' ? x + 32 : x; }

KERNEL int equal_ignore_case(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) if (lower(a[i]) != lower(b[i])) return 0;
    return 1;
}

static void order2(int32_t *a, int32_t *b) {
    int32_t x = *a, y = *b;
    *a = x < y ? x : y;
    *b = x < y ? y : x;
}

KERNEL void sort4_blocks(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i + 4 <= n; i += 4) {
        int32_t v[4] = { a[i], a[i + 1], a[i + 2], a[i + 3] };
        order2(&v[0], &v[1]); order2(&v[2], &v[3]);
        order2(&v[0], &v[2]); order2(&v[1], &v[3]);
        order2(&v[1], &v[2]);
        for (int k = 0; k < 4; k++) b[i + k] = v[k];
    }
}

KERNEL void sort_columns(int32_t *a, size_t row) {
    int32_t *restrict p = a, *restrict q = a + row, *restrict r = a + 2 * row, *restrict s = a + 3 * row;
    for (size_t i = 0; i < row; i++) {
        order2(&p[i], &q[i]); order2(&r[i], &s[i]);
        order2(&p[i], &r[i]); order2(&q[i], &s[i]);
        order2(&q[i], &r[i]);
    }
}

KERNEL void insertion_sort(const int32_t *restrict from, int32_t *restrict a, size_t n) {
    for (size_t k = 0; k + 16 <= n; k += 16) {
        for (size_t i = 0; i < 16; i++) {
            int32_t x = from[k + i];
            size_t j = i;
            while (j > 0 && a[k + j - 1] > x) {
                a[k + j] = a[k + j - 1];
                j--;
            }
            a[k + j] = x;
        }
    }
}

KERNEL size_t filter_positive(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    size_t o = 0;
    for (size_t i = 0; i < n; i++) {
        b[o] = a[i];
        o += a[i] > 0;
    }
    return o;
}

KERNEL size_t partition_i32(const int32_t *restrict a, int32_t *restrict b, size_t n, int32_t pivot) {
    size_t lo = 0, hi = n;
    for (size_t i = 0; i < n; i++) {
        if (a[i] < pivot) b[lo++] = a[i];
        else b[--hi] = a[i];
    }
    return lo;
}

KERNEL size_t dedup_sorted(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    if (n == 0) return 0;
    size_t o = 1;
    b[0] = a[0];
    for (size_t i = 1; i < n; i++) if (a[i] != a[i - 1]) b[o++] = a[i];
    return o;
}

KERNEL void merge_sorted(const int32_t *restrict a, const int32_t *restrict b, int32_t *restrict c, size_t half) {
    size_t i = 0, j = 0;
    for (size_t k = 0; k < 2 * half; k++) {
        if (j >= half || (i < half && a[i] <= b[j])) c[k] = a[i++];
        else c[k] = b[j++];
    }
}

KERNEL size_t intersect_sorted(const int32_t *a, const int32_t *b, size_t n) {
    size_t i = 0, j = 0, c = 0;
    while (i < n && j < n) {
        if (a[i] == b[j]) { c++; i++; j++; }
        else if (a[i] < b[j]) i++;
        else j++;
    }
    return c;
}

MAIN(
    VALUE("compare_bytes", 2 + compare_bytes(d.text, d.text, n) + compare_bytes(d.text, d.b1, n))
    VALUE("equal_i32", equal_i32(d.i1, d.i1, n))
    VALUE("equal_ignore_case", equal_ignore_case(d.text, d.text, n))
    EFFECT("sort4_blocks", sort4_blocks(d.i1, d.i3, n))
    EFFECT("sort_columns", { memcpy(d.i3, d.i1, n * 4); sort_columns(d.i3, n / 4); })
    EFFECT("insertion_sort", insertion_sort(d.i1, d.i3, n))
    VALUE("filter_positive", filter_positive(d.i1, d.i3, n))
    VALUE("partition_i32", partition_i32(d.i1, d.i3, n, 0))
    VALUE("dedup_sorted", dedup_sorted(d.sorted, d.i3, n))
    EFFECT("merge_sorted", merge_sorted(d.sorted, d.sorted + n / 2, d.i3, n / 2))
    VALUE("intersect_mingled", intersect_sorted(d.mingled, d.mingled + n * 16, n * 16))
    VALUE("intersect_sorted", intersect_sorted(d.sorted, d.sorted + n / 4, n / 2))
)
