#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "seen.h"
static int bad;
static int32_t state[2];
static int32_t when_told[2];
static void tell(const char *text) { (void)text; memcpy(when_told, state, sizeof state); }
static void leave(const char *text) {
    if (strncmp(text, "panic: index out of bounds", 26) != 0 || state[0] != 20) { printf("%s\nat %d\n", text, state[0]); exit(1); }
    if (bad == 0) puts("ok");
    exit(bad != 0);
}
static void same(const char *what, int n, int stop, int said, long long now, long long want) {
    if (said != -1 || now != want) { printf("%s of %d at %d said %d, is %lld, wanted %lld\n", what, n, stop, said, now, want); bad++; }
}
int main(void) {
    static int32_t ones[300], to[300]; static int64_t many[300]; static Body bodies[300];
    seen_on_panic(tell);
    for (int i = 0; i < 300; i++) ones[i] = 1;
    for (int n = 1; n < 300; n += 23) for (int stop = 0; stop < n; stop += 7) {
        int64_t done = 0;
        for (int i = 0; i < n; i++) many[i] = i == stop ? 9 : 1;
        int k = seen_counted(&done, 1, many, n, 5); same("counted", n, stop, k, done, stop);
        state[0] = INT32_MAX - stop; state[1] = 0;
        k = seen_total(state, 2, ones, n); same("total", n, stop, k, state[0], INT32_MAX); same("turns", n, stop, k, state[1], stop + 1);
        same("told", n, stop, k, when_told[1], stop + 1);
        memset(to, 0, sizeof to);
        k = seen_copied(to, stop, ones, n, n);
        for (int i = 0; i < n; i++) same("copied", n, i, k, to[i], i < stop);
        for (int i = 0; i < n; i++) bodies[i] = (Body){ (float)i, 1, 0, i != stop };
        k = seen_bodies(bodies, n, 2);
        for (int i = 0; i < n; i++) { same("hits", n, i, k, bodies[i].hits, i <= stop); same("y", n, i, k, (long long)bodies[i].y, i <= stop ? i + 3 : 1); }
        k = seen_static(many, n, 0, many + 299); same("static", n, stop, k, *seen_steps(), 1);
    }
    int32_t x; int k = seen_twice(state, 1, ones, 3, 2, &x); same("twice", 3, 2, k, state[0], 2); same("told", 3, 2, k, when_told[0], 2);
    k = seen_deeper(state, 2, 9); same("deeper", 9, 3, k, state[0], 3);
    for (int i = 0; i < 60; i++) { int64_t sum = 0; k = seen_rested(80 + i, i % 3 != 0, &sum); if (i % 3) same("rested", 80 + i, 1, k, 0, 0); else if (k != 0 || sum != (87 + i) / 8 * 20000) { printf("rested %d said %d, %lld\n", i, k, (long long)sum); bad++; } }
    seen_on_panic(leave);
    seen_until(state, 1, ones, 20, 0);
    puts("went on");
    return 1;
}
