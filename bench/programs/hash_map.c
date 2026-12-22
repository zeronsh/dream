#ifdef __aarch64__
#include <arm_neon.h>
#else
#include <emmintrin.h>
#endif
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GROUP 16
#define EMPTY 0xff
#define DELETED 0x80

typedef struct {
    uint64_t key, value;
} Slot;

typedef struct {
    uint8_t *control;
    Slot *slots;
    size_t mask, len, left;
} Map;

static uint64_t hash(uint64_t x) {
    unsigned __int128 wide = (unsigned __int128)(x ^ 0x9e3779b97f4a7c15u) * 0x8bb84b93962eacc9u;
    return (uint64_t)wide ^ (uint64_t)(wide >> 64);
}

#ifdef __aarch64__
static uint32_t gathered(uint8x16_t mask) {
    static const uint8_t weights[GROUP] = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
    uint8x16_t bits = vandq_u8(mask, vld1q_u8(weights));
    return vaddv_u8(vget_low_u8(bits)) | (uint32_t)vaddv_u8(vget_high_u8(bits)) << 8;
}

static uint32_t matches(const uint8_t *at, uint8_t byte) {
    return gathered(vceqq_u8(vld1q_u8(at), vdupq_n_u8(byte)));
}

static uint32_t vacancies(const uint8_t *at) {
    return gathered(vcltzq_s8(vld1q_s8((const int8_t *)at)));
}
#else
static uint32_t matches(const uint8_t *at, uint8_t byte) {
    return _mm_movemask_epi8(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i *)at), _mm_set1_epi8(byte)));
}

static uint32_t vacancies(const uint8_t *at) {
    return _mm_movemask_epi8(_mm_loadu_si128((const __m128i *)at));
}
#endif

static void mark(Map *m, size_t at, uint8_t tag) {
    m->control[at] = tag;
    m->control[((at - GROUP) & m->mask) + GROUP] = tag;
}

static size_t vacancy(const Map *m, uint64_t h) {
    size_t at = h & m->mask, stride = 0;
    for (;;) {
        uint32_t found = vacancies(m->control + at);
        if (found) return (at + __builtin_ctz(found)) & m->mask;
        stride += GROUP;
        at = (at + stride) & m->mask;
    }
}

static void allocate(Map *m, size_t count) {
    m->slots = malloc(count * sizeof(Slot));
    m->control = malloc(count + GROUP);
    memset(m->control, EMPTY, count + GROUP);
    m->mask = count - 1;
    m->left = count / 8 * 7;
    m->len = 0;
}

static void rebuild(Map *m) {
    size_t slots = m->slots ? m->mask + 1 : 0;
    Map next;
    allocate(&next, !slots ? 16 : m->len > slots / 16 * 7 ? slots * 2 : slots);
    for (size_t i = 0; i < slots; i++) {
        if (m->control[i] >= 0x80) continue;
        uint64_t h = hash(m->slots[i].key);
        size_t at = vacancy(&next, h);
        mark(&next, at, h >> 57);
        next.slots[at] = m->slots[i];
    }
    next.len = m->len;
    next.left -= m->len;
    free(m->slots);
    free(m->control);
    *m = next;
}

static Slot *find(const Map *m, uint64_t key, uint64_t h) {
    if (!m->slots) return NULL;
    size_t at = h & m->mask, stride = 0;
    for (;;) {
        const uint8_t *group = m->control + at;
        for (uint32_t found = matches(group, h >> 57); found; found &= found - 1) {
            Slot *s = &m->slots[(at + __builtin_ctz(found)) & m->mask];
            if (s->key == key) return s;
        }
        if (matches(group, EMPTY)) return NULL;
        stride += GROUP;
        at = (at + stride) & m->mask;
    }
}

static Slot *place(Map *m, uint64_t h, uint64_t key, uint64_t value) {
    if (!m->left) rebuild(m);
    size_t at = vacancy(m, h);
    m->left -= m->control[at] & 1;
    mark(m, at, h >> 57);
    m->slots[at] = (Slot){key, value};
    m->len++;
    return &m->slots[at];
}

static void insert(Map *m, uint64_t key, uint64_t value) {
    uint64_t h = hash(key);
    Slot *s = find(m, key, h);
    if (s)
        s->value = value;
    else
        place(m, h, key, value);
}

static void erase(Map *m, uint64_t key) {
    Slot *s = find(m, key, hash(key));
    if (!s) return;
    size_t at = s - m->slots;
    uint32_t before = matches(m->control + ((at - GROUP) & m->mask), EMPTY), after = matches(m->control + at, EMPTY);
    if (__builtin_clz(before << 16 | 0x8000) + __builtin_ctz(after | 0x10000) >= GROUP) {
        mark(m, at, DELETED);
    } else {
        mark(m, at, EMPTY);
        m->left++;
    }
    m->len--;
}

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 20;
}

int main(int argc, char **argv) {
    size_t count = argc > 1 ? strtoul(argv[1], 0, 10) : 1000000;
    Map map = {0};
    uint64_t state = 1;
    for (size_t i = 0; i < count; i++) insert(&map, next(&state), i);
    uint64_t found = 0, sum = 0;
    for (uint64_t round = 0; round < 4; round++) {
        state = 1 + round % 2;
        for (size_t i = 0; i < count; i++) {
            uint64_t key = next(&state);
            Slot *s = find(&map, key, hash(key));
            if (s) {
                found++;
                sum += s->value;
            }
        }
    }
    state = 1;
    for (size_t i = 0; i < count; i++) {
        uint64_t key = next(&state);
        if (i % 2 == 0) {
            erase(&map, key);
        } else {
            uint64_t h = hash(key);
            Slot *s = find(&map, key, h);
            if (!s) s = place(&map, h, key, 0);
            s->value++;
        }
    }
    uint64_t left = 0;
    for (size_t i = 0; i <= map.mask; i++)
        if (map.control[i] < 0x80) left += map.slots[i].key ^ map.slots[i].value;
    printf("%lu %lu %zu %lu\n", found, sum, map.len, left);
    free(map.slots);
    free(map.control);
}
