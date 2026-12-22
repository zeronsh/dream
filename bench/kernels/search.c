#include "common.h"

KERNEL size_t find_byte(const uint8_t *a, size_t n, uint8_t x) {
    for (size_t i = 0; i < n; i++) if (a[i] == x) return i;
    return n;
}

KERNEL size_t find_i32(const int32_t *a, size_t n, int32_t x) {
    for (size_t i = 0; i < n; i++) if (a[i] == x) return i;
    return n;
}

KERNEL size_t lower_bound(const int32_t *a, size_t n, int32_t x) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (a[mid] < x) lo = mid + 1; else hi = mid;
    }
    return lo;
}

KERNEL uint64_t lookup_all(const int32_t *sorted, const uint32_t *keys, size_t n) {
    uint64_t s = 0;
    for (size_t k = 0; k < n; k++) s += lower_bound(sorted, n, (int32_t)keys[k]);
    return s;
}

KERNEL int all_below(const int32_t *a, size_t n, int32_t limit) {
    for (size_t i = 0; i < n; i++) if (a[i] >= limit) return 0;
    return 1;
}

KERNEL size_t mismatch(const uint8_t *a, const uint8_t *b, size_t n) {
    size_t i = 0;
    while (i < n && a[i] == b[i]) i++;
    return i;
}

KERNEL size_t find_pair(const uint8_t *a, size_t n, uint8_t x, uint8_t y) {
    for (size_t i = 0; i + 1 < n; i++) if (a[i] == x && a[i + 1] == y) return i;
    return n;
}

KERNEL size_t find_word(const uint8_t *a, size_t n, const uint8_t *w, size_t m) {
    for (size_t i = 0; i + m <= n; i++) {
        size_t j = 0;
        while (j < m && a[i + j] == w[j]) j++;
        if (j == m) return i;
    }
    return n;
}

KERNEL size_t rfind_byte(const uint8_t *a, size_t n, uint8_t x) {
    for (size_t i = n; i > 0; i--) if (a[i - 1] == x) return i - 1;
    return n;
}

KERNEL size_t next_line(const uint8_t *a, size_t n, size_t from) {
    size_t i = from;
    while (i < n && a[i] != '\n') i++;
    return i;
}

KERNEL uint64_t walk_lines(const uint8_t *a, size_t n) {
    uint64_t s = 0;
    size_t i = 0;
    while (i < n) {
        size_t e = next_line(a, n, i);
        s = s * 31 + (e - i);
        i = e + 1;
    }
    return s;
}

MAIN(
    VALUE("find_byte", find_byte(d.text, n, '#'))
    VALUE("find_i32", find_i32(d.i1, n, 100000))
    VALUE("lookup_all", lookup_all(d.sorted, d.u1, n))
    VALUE("all_below", all_below(d.i1, n, 40000))
    VALUE("mismatch", mismatch(d.b1, d.b1 + n / 2, n / 2) + mismatch(d.text, d.text, n))
    VALUE("find_pair", find_pair(d.text, n, '}', '#'))
    VALUE("find_word", find_word(d.text, n, (const uint8_t *)"the lazy", 8))
    VALUE("rfind_byte", rfind_byte(d.text, n, '#'))
    VALUE("walk_lines", walk_lines(d.text, n))
)
