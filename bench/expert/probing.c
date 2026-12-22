#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t key, value; } Pair;
typedef struct { uint8_t *tags; Pair *pairs; size_t mask, count; } Table;
static inline uint64_t scramble(uint64_t x) { x *= 0x9e3779b97f4a7c15ull; return x ^ x >> 32; }
static void init(Table *t, size_t size) {
    t->tags = aligned_alloc(16, size); memset(t->tags, 0x80, size);
    t->pairs = malloc(size * sizeof(Pair)); t->mask = size - 1; t->count = 0;
}
static void insert(Table *t, uint64_t key, uint64_t value);
static void widen(Table *t) {
    Table old = *t;
    init(t, (old.mask + 1) * 2);
    for (size_t i = 0; i <= old.mask; i++) if (!(old.tags[i] & 0x80)) insert(t, old.pairs[i].key, old.pairs[i].value);
    free(old.tags); free(old.pairs);
}
static inline uint64_t *find(const Table *t, uint64_t key) {
    uint64_t h = scramble(key);
    __m128i tag = _mm_set1_epi8(h & 127);
    for (size_t g = (h >> 7) & t->mask & ~15ull, step = 0;; step += 16, g = (g + step) & t->mask) {
        __m128i group = _mm_load_si128((const __m128i *)(t->tags + g));
        for (unsigned m = _mm_movemask_epi8(_mm_cmpeq_epi8(group, tag)); m; m &= m - 1) {
            Pair *p = &t->pairs[g + __builtin_ctz(m)];
            if (p->key == key) return &p->value;
        }
        if (_mm_movemask_epi8(group)) return 0;
    }
}
static void insert(Table *t, uint64_t key, uint64_t value) {
    if (t->count * 8 >= (t->mask + 1) * 7) widen(t);
    uint64_t h = scramble(key);
    for (size_t g = (h >> 7) & t->mask & ~15ull, step = 0;; step += 16, g = (g + step) & t->mask) {
        unsigned m = _mm_movemask_epi8(_mm_load_si128((const __m128i *)(t->tags + g)));
        if (m) {
            size_t i = g + __builtin_ctz(m);
            t->tags[i] = h & 127; t->pairs[i] = (Pair){ key, value }; t->count++;
            return;
        }
    }
}
int main(int argc, char **argv) {
    uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 4000000;
    Table t; init(&t, 16);
    uint64_t s = 5, sum = 0, hits = 0;
    for (uint64_t i = 0; i < n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint64_t key = s >> 44;
        uint64_t *v = find(&t, key);
        if (v) *v += i; else insert(&t, key, i);
    }
    for (uint64_t i = 0; i < n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint64_t *v = find(&t, s >> 43);
        if (v) { hits++; sum += *v; }
    }
    printf("%zu %lu %lu\n", t.count, hits, sum);
}
