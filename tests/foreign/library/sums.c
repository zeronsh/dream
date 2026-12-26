#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "sums.h"
#define M 4294967290u
static int bad;
static void same(const char *what, int said, long long now, long long was) {
    if (said != -1 || now != was) { printf("%-10s said %d, is %lld, wanted %lld\n", what, said, now, was); bad++; }
}
int main(void) {
    static uint32_t a[256]; static int64_t s[4]; uint32_t r; static uint8_t p[300];
    a[3] = M; int k = sums_one(a, 256, 3, 100, &r); same("one", k, a[3], M);
    a[3] = 4294967295u; k = sums_two(a, 256, 3, &r); same("two", k, a[3], 4294967295u);
    a[3] = 5; k = sums_less(a, 256, 3, 6, &r); same("less", k, a[3], 5);
    s[1] = INT64_MAX; k = sums_signed(s, 4, 1, 2, &r); same("signed", k, s[1], INT64_MAX);
    for (int n = 1; n < 256; n += 17) for (int at = 0; at < n; at += 5) {
        for (int i = 0; i < 256; i++) a[i] = i;
        a[at] = M; k = sums_all(a, n, 100, &r); same("all", k, a[at], M);
        for (int i = 0; i < at; i++) if (a[i] != (uint32_t)i + 100) { printf("all: %d of %d before %d is %u\n", i, n, at, a[i]); bad++; break; }
    }
    memset(a, 0, sizeof a); memset(p, 7, sizeof p); a[7] = M; k = sums_counted(a, 256, p, 300, &r); same("counted", k, a[7], 4294967295u);
    if (bad == 0) puts("ok");
    return bad != 0;
}
