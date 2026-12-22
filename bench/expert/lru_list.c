#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Entry { struct Entry *before, *after, *chain; uint64_t key, value; } Entry;
#define BITS 15
static Entry *table[1 << BITS];
static Entry ends;
static Entry *pool;
static size_t used, capacity = 20000;

static inline size_t place(uint64_t key) { return key * 0x9e3779b97f4a7c15ull >> (64 - BITS); }
static inline void unlink_entry(Entry *e) { e->before->after = e->after; e->after->before = e->before; }
static inline void link_newest(Entry *e) {
    e->before = &ends; e->after = ends.after; ends.after->before = e; ends.after = e;
}
static inline Entry *find(uint64_t key) {
    Entry *e = table[place(key)];
    while (e && e->key != key) e = e->chain;
    return e;
}
static void put(uint64_t key, uint64_t value) {
    Entry *e;
    if (used < capacity) e = &pool[used++];
    else {
        e = ends.before;
        unlink_entry(e);
        Entry **p = &table[place(e->key)];
        while (*p != e) p = &(*p)->chain;
        *p = e->chain;
    }
    e->key = key; e->value = value;
    Entry **slot = &table[place(key)];
    e->chain = *slot; *slot = e;
    link_newest(e);
}

int main(int argc, char **argv) {
    uint64_t count = argc > 1 ? strtoull(argv[1], 0, 10) : 10000000;
    pool = malloc(capacity * sizeof(Entry));
    ends.before = ends.after = &ends;
    uint64_t state = 3, hits = 0, sum = 0;
    for (uint64_t i = 0; i < count; i++) {
        state = state * 6364136223846793005ull + 1442695040888963407ull;
        uint64_t wide = (uint32_t)((state >> 33) * 100000 >> 31);
        uint64_t key = wide * wide >> 17;
        Entry *e = find(key);
        if (e) { hits++; sum += e->value; unlink_entry(e); link_newest(e); }
        else put(key, i);
    }
    printf("%lu %lu\n", hits, sum);
}
