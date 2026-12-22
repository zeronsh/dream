#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t clamp(int x) { return x < 0 ? 0 : x > 255 ? 255 : x; }

static void sharpen(uint8_t *restrict out, const uint8_t *restrict in, size_t w, size_t h) {
    memcpy(out, in, w);
    memcpy(out + (h - 1) * w, in + (h - 1) * w, w);
    for (size_t y = 1; y + 1 < h; y++) {
        const uint8_t *a = in + (y - 1) * w, *b = in + y * w, *c = b + w;
        uint8_t *o = out + y * w;
        o[0] = b[0]; o[w - 1] = b[w - 1];
        size_t x = 1;
        for (; x + 33 <= w; x += 32) {
#define LOW(p) _mm256_unpacklo_epi8(_mm256_loadu_si256((const __m256i *)(p)), zero)
#define HIGH(p) _mm256_unpackhi_epi8(_mm256_loadu_si256((const __m256i *)(p)), zero)
#define HALF(W) ({ \
            __m256i edge = _mm256_add_epi16(_mm256_add_epi16(W(a + x), W(c + x)), _mm256_add_epi16(W(b + x - 1), W(b + x + 1))); \
            __m256i mid = W(b + x); \
            _mm256_srai_epi16(_mm256_sub_epi16(_mm256_slli_epi16(mid, 3), edge), 2); })
            const __m256i zero = _mm256_setzero_si256();
            _mm256_storeu_si256((__m256i *)(o + x), _mm256_packus_epi16(HALF(LOW), HALF(HIGH)));
        }
        for (; x + 1 < w; x++) o[x] = clamp((8 * b[x] - a[x] - c[x] - b[x - 1] - b[x + 1]) >> 2);
    }
}
static void blend(uint8_t *restrict out, const uint8_t *restrict in, size_t n) {
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i a = _mm256_loadu_si256((const __m256i *)(out + i)), b = _mm256_loadu_si256((const __m256i *)(in + i));
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_subs_epu8(_mm256_avg_epu8(a, b), _mm256_set1_epi8(3)));
    }
    for (; i < n; i++) { int v = (out[i] + in[i] + 1) >> 1; out[i] = v < 3 ? 0 : v - 3; }
}

int main(int argc, char **argv) {
    int rounds = argc > 1 ? atoi(argv[1]) : 400;
    size_t w = 1021, h = 1024;
    uint8_t *a = malloc(w * h), *b = malloc(w * h);
    uint64_t s = 8;
    for (size_t i = 0; i < w * h; i++) { s = s * 6364136223846793005ull + 1442695040888963407ull; a[i] = (i % w) / 8 + (s >> 58); }
    for (int r = 0; r < rounds; r++) {
        sharpen(b, a, w, h);
        blend(b, a, w * h);
        uint8_t *t = a; a = b; b = t;
    }
    uint64_t sum = 0;
    for (size_t i = 0; i < w * h; i++) sum = sum * 31 + a[i];
    printf("%lu\n", sum);
}
