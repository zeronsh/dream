#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state ^ *state >> 29;
}

static uint64_t digest(const int64_t *xs, size_t n) {
    uint64_t h = 0;
    for (size_t i = 0; i < n; i++) h = h * 31 + (uint64_t)xs[i];
    return h;
}

static void swap(int64_t *a, int64_t *b) {
    int64_t t = *a;
    *a = *b;
    *b = t;
}

static void insertion_sort(int64_t *p, size_t n) {
    for (size_t i = 1; i < n; i++) {
        int64_t x = p[i];
        size_t j = i;
        for (; j > 0 && x < p[j - 1]; j--) p[j] = p[j - 1];
        p[j] = x;
    }
}

static void heap_sort(int64_t *p, size_t n) {
    for (size_t i = n + n / 2; i-- > 0;) {
        size_t at, end;
        if (i >= n) {
            at = i - n;
            end = n;
        } else {
            swap(&p[0], &p[i]);
            at = 0;
            end = i;
        }
        for (size_t child; (child = 2 * at + 1) < end; at = child) {
            if (child + 1 < end && p[child] < p[child + 1]) child++;
            if (p[at] >= p[child]) break;
            swap(&p[at], &p[child]);
        }
    }
}

static size_t median(const int64_t *p, size_t a, size_t b, size_t c) {
    bool x = p[a] < p[b], y = p[a] < p[c];
    if (x != y) return a;
    bool z = p[b] < p[c];
    return z == x ? b : c;
}

static size_t partition(int64_t *p, size_t n, int64_t pivot, bool equal_left) {
    int64_t held = p[0];
    size_t left = 0;
    for (size_t i = 1; i <= n; i++) {
        int64_t x = i < n ? p[i] : held;
        p[i - 1] = p[left];
        p[left] = x;
        left += equal_left ? x <= pivot : x < pivot;
    }
    return left;
}

static void quicksort(int64_t *p, size_t n, uint32_t depth, const int64_t *above) {
    while (n > 20) {
        if (depth-- == 0) {
            heap_sort(p, n);
            return;
        }
        size_t eighth = n / 8;
        size_t m = median(p, 0, eighth * 4, eighth * 7);
        if (n >= 128) {
            size_t a = median(p, 0, eighth, eighth * 2), b = median(p, eighth * 3, eighth * 4, eighth * 5), c = median(p, eighth * 6, eighth * 7, n - 1);
            m = median(p, a, b, c);
        }
        int64_t pivot = p[m];
        if (above && *above >= pivot) {
            size_t left = partition(p, n, pivot, true);
            p += left;
            n -= left;
            above = NULL;
            continue;
        }
        size_t left = partition(p, n, pivot, false);
        quicksort(p, left, depth, above);
        p += left;
        n -= left;
        above = &pivot;
        quicksort(p, n, depth, above);
        return;
    }
    insertion_sort(p, n);
}

static void sort(int64_t *p, size_t n) {
    size_t run = 1;
    while (run < n && p[run - 1] <= p[run]) run++;
    if (run >= n) return;
    quicksort(p, n, 2 * (64 - __builtin_clzl(n)), NULL);
}

int main(int argc, char **argv) {
    size_t count = argc > 1 ? strtoul(argv[1], 0, 10) : 1000000;
    uint64_t state = 5;
    int64_t *wide = malloc(count * 8), *narrow = malloc(count * 8), *nearly = malloc(count * 8);
    for (size_t i = 0; i < count; i++) wide[i] = next(&state);
    for (size_t i = 0; i < count; i++) narrow[i] = next(&state) % 1000000;
    for (size_t i = 0; i < count; i++) nearly[i] = i % 100 == 0 ? (int64_t)(next(&state) % 1000000) : (int64_t)i;
    sort(wide, count);
    sort(narrow, count);
    sort(nearly, count);
    printf("%lu %lu %lu\n", digest(wide, count), digest(narrow, count), digest(nearly, count));
    free(wide);
    free(narrow);
    free(nearly);
}
