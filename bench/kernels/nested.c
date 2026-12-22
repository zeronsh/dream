#include "common.h"

KERNEL uint32_t mandelbrot(size_t side, uint32_t limit) {
    uint32_t total = 0;
    for (size_t r = 0; r < side; r++)
        for (size_t c = 0; c < side; c++) {
            double cr = (double)c * 3.0 / (double)side - 2.0, ci = (double)r * 2.0 / (double)side - 1.0;
            double x = 0, y = 0;
            uint32_t k = 0;
            while (k < limit && x * x + y * y <= 4.0) {
                double t = x * x - y * y + cr;
                y = 2.0 * x * y + ci;
                x = t;
                k++;
            }
            total += k;
        }
    return total;
}

KERNEL uint64_t collatz(uint64_t limit) {
    uint64_t most = 0;
    for (uint64_t s = 1; s < limit; s++) {
        uint64_t x = s, k = 0;
        while (x != 1) {
            x = x & 1 ? 3 * x + 1 : x / 2;
            k++;
        }
        if (k > most) most = k;
    }
    return most;
}

KERNEL void horner(const double *restrict x, double *restrict y, size_t n) {
    static const double c[8] = { 1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125, 0.015625, 0.0078125 };
    for (size_t i = 0; i < n; i++) {
        double s = 0;
        for (int k = 7; k >= 0; k--) s = s * x[i] + c[k];
        y[i] = s;
    }
}

KERNEL uint32_t edit_distance(const uint8_t *a, const uint8_t *b, size_t n, uint32_t *row) {
    for (size_t j = 0; j <= n; j++) row[j] = (uint32_t)j;
    for (size_t i = 0; i < n; i++) {
        uint32_t corner = row[0];
        row[0] = (uint32_t)i + 1;
        for (size_t j = 0; j < n; j++) {
            uint32_t up = row[j + 1], left = row[j];
            uint32_t best = corner + (a[i] != b[j]);
            if (up + 1 < best) best = up + 1;
            if (left + 1 < best) best = left + 1;
            row[j + 1] = best;
            corner = up;
        }
    }
    return row[n];
}

KERNEL size_t sieve(uint8_t *composite, size_t n) {
    memset(composite, 0, n);
    size_t count = 0;
    for (size_t i = 2; i < n; i++) {
        if (composite[i]) continue;
        count++;
        for (size_t j = i * i; j < n; j += i) composite[j] = 1;
    }
    return count;
}

KERNEL uint32_t nearest_pairs(const int32_t *a, size_t n) {
    uint32_t best = UINT32_MAX;
    for (size_t i = 0; i < n; i++)
        for (size_t j = i + 1; j < n; j++) {
            uint32_t gap = a[i] < a[j] ? (uint32_t)a[j] - (uint32_t)a[i] : (uint32_t)a[i] - (uint32_t)a[j];
            if (gap < best) best = gap;
        }
    return best;
}

KERNEL uint64_t gcd_all(const uint32_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i + 1 < n; i++) {
        uint32_t x = a[i], y = a[i + 1];
        while (y) {
            uint32_t t = x % y;
            x = y;
            y = t;
        }
        s += x;
    }
    return s;
}

KERNEL void floyd(int32_t *restrict m, size_t side) {
    for (size_t k = 0; k < side; k++)
        for (size_t i = 0; i < side; i++) {
            int32_t via = m[i * side + k];
            for (size_t j = 0; j < side; j++) {
                int32_t x = (int32_t)((uint32_t)via + (uint32_t)m[k * side + j]);
                if (x < m[i * side + j]) m[i * side + j] = x;
            }
        }
}

MAIN(
    VALUE("mandelbrot", mandelbrot(side, 50 + r % 2))
    VALUE("collatz", collatz(n + r % 2))
    EFFECT("horner", horner(d.d1, d.d3, n))
    VALUE("edit_distance", edit_distance(d.text, d.b1, n / 16, d.u2))
    VALUE("sieve", sieve(d.b3, n))
    VALUE("nearest_pairs", nearest_pairs(d.i1, side * 4))
    VALUE("gcd_all", gcd_all(d.u2, n))
    EFFECT("floyd", { memcpy(d.i3, d.sorted, n * 4); d.i3[r % n] = (int32_t)(r % 100); floyd(d.i3, side); })
)
