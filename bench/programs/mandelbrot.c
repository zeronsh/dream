#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t escapes(double cr, double ci, uint32_t most) {
    double zr = 0, zi = 0;
    for (uint32_t i = 0; i < most; i++) {
        double rr = zr * zr, ii = zi * zi;
        if (rr + ii > 4.0) return i;
        zi = 2.0 * zr * zi + ci;
        zr = rr - ii + cr;
    }
    return most;
}

int main(int argc, char **argv) {
    uint32_t n = argc > 1 ? strtoul(argv[1], 0, 10) : 1200;
    double scale = 2.0 / n;
    uint32_t inside = 0;
    uint64_t total = 0;
    for (uint32_t y = 0; y < n; y++) {
        double ci = y * scale - 1.0;
        for (uint32_t x = 0; x < n; x++) {
            uint32_t steps = escapes(x * scale - 1.5, ci, 100);
            if (steps == 100) inside++;
            total += steps;
        }
    }
    printf("%u %lu\n", inside, total);
}
