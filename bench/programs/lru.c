#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NONE 0xffffffffu

typedef struct {
    uint64_t key, value;
    uint32_t before, after;
} Entry;

typedef struct {
    Entry *entries;
    uint32_t *places;
    size_t mask, len, capacity;
    uint32_t newest, oldest;
} Lru;

static uint64_t hash(uint64_t x) {
    unsigned __int128 wide = (unsigned __int128)(x ^ 0x9e3779b97f4a7c15u) * 0x8bb84b93962eacc9u;
    return (uint64_t)wide ^ (uint64_t)(wide >> 64);
}

static size_t find(const Lru *c, uint64_t key) {
    size_t at = hash(key) & c->mask;
    while (c->places[at] != NONE && c->entries[c->places[at]].key != key) at = (at + 1) & c->mask;
    return at;
}

static void forget(Lru *c, uint64_t key) {
    size_t hole = find(c, key);
    for (size_t at = (hole + 1) & c->mask; c->places[at] != NONE; at = (at + 1) & c->mask) {
        size_t home = hash(c->entries[c->places[at]].key) & c->mask;
        if (((at - home) & c->mask) >= ((at - hole) & c->mask)) {
            c->places[hole] = c->places[at];
            hole = at;
        }
    }
    c->places[hole] = NONE;
}

static void unlink_entry(Lru *c, uint32_t at) {
    Entry *e = &c->entries[at];
    if (e->before == NONE)
        c->newest = e->after;
    else
        c->entries[e->before].after = e->after;
    if (e->after == NONE)
        c->oldest = e->before;
    else
        c->entries[e->after].before = e->before;
}

static void link_newest(Lru *c, uint32_t at) {
    c->entries[at].before = NONE;
    c->entries[at].after = c->newest;
    if (c->newest == NONE)
        c->oldest = at;
    else
        c->entries[c->newest].before = at;
    c->newest = at;
}

static bool get(Lru *c, uint64_t key, uint64_t *value) {
    uint32_t at = c->places[find(c, key)];
    if (at == NONE) return false;
    if (at != c->newest) {
        unlink_entry(c, at);
        link_newest(c, at);
    }
    *value = c->entries[at].value;
    return true;
}

static void put(Lru *c, uint64_t key, uint64_t value) {
    uint32_t at = c->places[find(c, key)];
    if (at != NONE) {
        c->entries[at].value = value;
        unlink_entry(c, at);
        link_newest(c, at);
        return;
    }
    if (c->len == c->capacity) {
        at = c->oldest;
        unlink_entry(c, at);
        forget(c, c->entries[at].key);
    } else {
        at = c->len++;
    }
    c->entries[at] = (Entry){key, value, NONE, NONE};
    c->places[find(c, key)] = at;
    link_newest(c, at);
}

int main(int argc, char **argv) {
    size_t count = argc > 1 ? strtoul(argv[1], 0, 10) : 5000000, slots = 32768;
    Lru cache = {malloc(20000 * sizeof(Entry)), malloc(slots * sizeof(uint32_t)), slots - 1, 0, 20000, NONE, NONE};
    memset(cache.places, 0xff, slots * sizeof(uint32_t));
    uint64_t state = 3, hits = 0, sum = 0;
    for (size_t i = 0; i < count; i++) {
        state = state * 6364136223846793005u + 1442695040888963407u;
        uint64_t wide = (state >> 33) % 100000, key = wide * wide / 100000, value;
        if (get(&cache, key, &value)) {
            hits++;
            sum += value;
        } else {
            put(&cache, key, i);
        }
    }
    printf("%lu %lu\n", hits, sum);
    free(cache.entries);
    free(cache.places);
}
