#include <stdio.h>
#include <stdlib.h>

static double *filled(size_t n, double seed) {
    double *m = malloc(n * n * sizeof(double));
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++) m[i * n + j] = seed * ((double)i - (double)j) * (double)(i + j);
    return m;
}

static void multiply(const double *restrict a, const double *restrict b, double *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++)
        for (size_t k = 0; k < n; k++) {
            double x = a[i * n + k];
            for (size_t j = 0; j < n; j++) c[i * n + j] += x * b[k * n + j];
        }
}

int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoul(argv[1], 0, 10) : 500;
    double seed = 1.0 / n / n;
    double *a = filled(n, seed), *b = filled(n, seed), *c = calloc(n * n, sizeof(double));
    multiply(a, b, c, n);
    double trace = 0;
    for (size_t i = 0; i < n; i++) trace += c[i * n + i];
    printf("%.9f %.9f\n", c[n / 2 * n + n / 2], trace);
    free(a);
    free(b);
    free(c);
}
