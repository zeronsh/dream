#include <stdio.h>
#include <stdlib.h>
#include <time.h>
int nothing(int);
double mixed(double, int, long);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static int order(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return x < y ? -1 : x > y; }
static int order_with(const void *a, const void *b, void *count) { ++*(long *)count; return order(a, b); }
int qsort_r(void *, size_t, size_t, int (*)(const void *, const void *, void *), void *);
static void fill(int *v, int n) { unsigned s = 1; for (int i = 0; i < n; i++) { s = s * 1664525u + 1013904223u; v[i] = (int)(s >> 1); } }
int main(void) {
    double t = now();
    int x = 0;
    for (int i = 0; i < 500000000; i++) x += nothing(i & 7);
    printf("empty %.1f ms %d\n", now() - t, x);
    t = now();
    double y = 0;
    for (int i = 0; i < 200000000; i++) y = mixed(y, i & 7, 1);
    printf("mixed %.1f ms %.0f\n", now() - t, y);
    int n = 2000000;
    int *v = malloc(n * sizeof *v);
    fill(v, n);
    t = now();
    qsort(v, n, sizeof *v, order);
    printf("qsort %.1f ms %d\n", now() - t, v[n / 2]);
    fill(v, n);
    long count = 0;
    t = now();
    qsort_r(v, n, sizeof *v, order_with, &count);
    printf("qsort_r %.1f ms %d %ld\n", now() - t, v[n / 2], count);
}
