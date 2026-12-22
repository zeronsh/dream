#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t flips(const uint8_t *start) {
    uint8_t p[16];
    memcpy(p, start, 16);
    uint32_t count = 0;
    for (;;) {
        size_t first = p[0];
        if (first == 0) return count;
        size_t lo = 0, hi = first;
        while (lo < hi) {
            uint8_t kept = p[lo];
            p[lo] = p[hi];
            p[hi] = kept;
            lo++;
            hi--;
        }
        count++;
    }
}

int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoul(argv[1], 0, 10) : 10;
    uint8_t perm[16] = {0};
    for (size_t i = 0; i < n; i++) perm[i] = i;
    size_t count[16] = {0};
    uint32_t most = 0, index = 0;
    int64_t checksum = 0;
    size_t r = n;
    for (;;) {
        while (r > 1) {
            count[r - 1] = r;
            r--;
        }
        uint32_t f = flips(perm);
        if (f > most) most = f;
        checksum += index % 2 == 0 ? (int64_t)f : -(int64_t)f;
        index++;
        for (;;) {
            if (r == n) {
                printf("%lld\nPfannkuchen(%zu) = %u\n", (long long)checksum, n, most);
                return 0;
            }
            uint8_t first = perm[0];
            for (size_t i = 0; i < r; i++) perm[i] = perm[i + 1];
            perm[r] = first;
            if (--count[r] > 0) break;
            r++;
        }
    }
}
