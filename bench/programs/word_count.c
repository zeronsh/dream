#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *const SYLLABLES[16] = {"ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl"};

static uint64_t roll(uint64_t *state, uint64_t sides) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (*state >> 33) % sides;
}

typedef struct {
    const char *text;
    uint32_t len, count;
    uint64_t hash;
} Word;

typedef struct {
    Word *slots;
    size_t mask, len;
} Counts;

static uint64_t hash_bytes(const char *p, size_t n) {
    uint64_t h = n * 0x9e3779b97f4a7c15u, w;
    while (n >= 8) {
        memcpy(&w, p, 8);
        h = (h ^ w) * 0x2d358dccaa6c78a5u;
        h ^= h >> 32;
        p += 8;
        n -= 8;
    }
    w = 0;
    for (size_t i = 0; i < n; i++) w |= (uint64_t)(uint8_t)p[i] << (8 * i);
    h = (h ^ w) * 0x8bb84b93962eacc9u;
    return h ^ h >> 32;
}

static void grow(Counts *c) {
    size_t size = c->slots ? (c->mask + 1) * 2 : 16;
    Word *next = calloc(size, sizeof(Word));
    for (size_t i = 0; c->slots && i <= c->mask; i++) {
        if (!c->slots[i].text) continue;
        size_t at = c->slots[i].hash & (size - 1);
        while (next[at].text) at = (at + 1) & (size - 1);
        next[at] = c->slots[i];
    }
    free(c->slots);
    c->slots = next;
    c->mask = size - 1;
}

static void add(Counts *c, const char *text, size_t len) {
    if (!c->slots || c->len * 4 >= (c->mask + 1) * 3) grow(c);
    uint64_t hash = hash_bytes(text, len);
    size_t at = hash & c->mask;
    while (c->slots[at].text) {
        Word *w = &c->slots[at];
        if (w->hash == hash && w->len == len && !memcmp(w->text, text, len)) {
            w->count++;
            return;
        }
        at = (at + 1) & c->mask;
    }
    c->slots[at] = (Word){text, len, 1, hash};
    c->len++;
}

static int by_count(const void *l, const void *r) {
    const Word *a = l, *b = r;
    if (a->count != b->count) return a->count > b->count ? -1 : 1;
    int order = memcmp(a->text, b->text, a->len < b->len ? a->len : b->len);
    return order ? order : (int)a->len - (int)b->len;
}

static bool is_space(char c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}

int main(int argc, char **argv) {
    size_t size = argc > 1 ? strtoul(argv[1], 0, 10) : 16000000, len = 0;
    char *text = malloc(size + 64);
    uint64_t state = 42;
    while (len < size) {
        uint64_t rarity = roll(&state, 4) + 1;
        for (uint64_t i = 0; i < rarity; i++) {
            const char *s = SYLLABLES[roll(&state, 16)];
            size_t n = strlen(s);
            memcpy(text + len, s, n);
            len += n;
        }
        text[len++] = roll(&state, 12) == 0 ? '\n' : ' ';
    }
    Counts counts = {0};
    for (size_t i = 0; i < len;) {
        while (i < len && is_space(text[i])) i++;
        size_t start = i;
        while (i < len && !is_space(text[i])) i++;
        if (i > start) add(&counts, text + start, i - start);
    }
    Word *words = malloc(counts.len * sizeof(Word));
    size_t n = 0;
    for (size_t i = 0; i <= counts.mask; i++)
        if (counts.slots[i].text) words[n++] = counts.slots[i];
    qsort(words, n, sizeof(Word), by_count);
    printf("%zu different words\n", n);
    for (size_t i = 0; i < n && i < 10; i++) printf("%u %.*s\n", words[i].count, (int)words[i].len, words[i].text);
    free(words);
    free(counts.slots);
    free(text);
}
