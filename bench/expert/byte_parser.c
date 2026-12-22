#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline uint64_t digits8(const char *p, unsigned len) {
    uint64_t w;
    memcpy(&w, p, 8);
    w <<= 64 - len * 8;
    w = (w & 0x0f0f0f0f0f0f0f0full) * 2561 >> 8;
    w = (w & 0x00ff00ff00ff00ffull) * 6553601 >> 16;
    return (w & 0x0000ffff0000ffffull) * 42949672960001ull >> 32;
}

int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 6000000;
    char *text = malloc(n * 9 + 64);
    size_t len = 0;
    uint64_t s = 17;
    for (size_t i = 0; i < n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint32_t v = s >> 38;
        v >>= (s >> 33 & 15);
        char tmp[8];
        int k = 0;
        do { tmp[k++] = '0' + v % 10; v /= 10; } while (v && k < 8);
        while (k) text[len++] = tmp[--k];
        text[len++] = (i & 7) == 7 ? '\n' : ',';
    }
    memset(text + len, 0, 64);
    uint64_t total = 0, lines = 0;
    for (int round = 0; round < 8; round++) {
        size_t start = 0;
        const __m256i comma = _mm256_set1_epi8(','), newline = _mm256_set1_epi8('\n');
        for (size_t at = 0; at < len; at += 32) {
            __m256i block = _mm256_loadu_si256((const __m256i *)(text + at));
            uint32_t breaks = _mm256_movemask_epi8(_mm256_cmpeq_epi8(block, newline));
            uint32_t stops = breaks | _mm256_movemask_epi8(_mm256_cmpeq_epi8(block, comma));
            lines += __builtin_popcount(breaks);
            while (stops) {
                size_t end = at + __builtin_ctz(stops);
                stops &= stops - 1;
                total += digits8(text + start, end - start);
                start = end + 1;
            }
        }
        total ^= lines;
    }
    printf("%lu %lu\n", total, lines);
}
