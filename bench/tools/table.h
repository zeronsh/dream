#pragma once
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char *key; uint32_t len; uint64_t hash; VALUE value; } Slot;
typedef struct { Slot *slots; size_t room, len, used; } Table;

static char gone[1];

static uint64_t hash_of(const char *s, size_t len) {
    uint64_t h = 0xcbf29ce484222325;
    while (len >= 8) {
        uint64_t w;
        memcpy(&w, s, 8);
        h = (h ^ w) * 0x9e3779b97f4a7c15;
        h ^= h >> 32;
        s += 8, len -= 8;
    }
    uint64_t w = 0;
    memcpy(&w, s, len);
    h = (h ^ w ^ (uint64_t)len << 56) * 0x9e3779b97f4a7c15;
    return h ^ h >> 29;
}

static Slot *find(Table *t, const char *key, size_t len, uint64_t hash) {
    if (!t->room) return NULL;
    for (size_t i = hash & (t->room - 1);; i = (i + 1) & (t->room - 1)) {
        Slot *s = &t->slots[i];
        if (!s->key) return NULL;
        if (s->key != gone && s->hash == hash && s->len == len && !memcmp(s->key, key, len)) return s;
    }
}

static void lay_out(Table *t, size_t room) {
    Table bigger = {calloc(room, sizeof(Slot)), room, t->len, t->len};
    for (size_t i = 0; i < t->room; i++) {
        if (!t->slots[i].key || t->slots[i].key == gone) continue;
        size_t at = t->slots[i].hash & (room - 1);
        while (bigger.slots[at].key) at = (at + 1) & (room - 1);
        bigger.slots[at] = t->slots[i];
    }
    free(t->slots);
    *t = bigger;
}

static Slot *add(Table *t, char *key, size_t len, uint64_t hash) {
    if (t->used * 4 >= t->room * 3) lay_out(t, t->len * 2 >= t->room ? (t->room ? t->room * 2 : 16) : t->room);
    size_t i = hash & (t->room - 1);
    while (t->slots[i].key) i = (i + 1) & (t->room - 1);
    t->slots[i] = (Slot){key, len, hash, {0}};
    t->len++, t->used++;
    return &t->slots[i];
}

static void take_out(Table *t, Slot *s) {
    s->key = gone;
    t->len--;
}
