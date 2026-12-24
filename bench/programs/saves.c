#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { COUNT = 20000, EVENTS = 600 };
enum { IDLE, HUNTING, FLEEING };

typedef struct { float x, y, z; } place;
typedef struct { uint32_t count; uint16_t kind; } item;

typedef struct {
    uint32_t id;
    place place, speed;
    uint16_t health;
    bool is_alive, has_leader;
    uint32_t leader, other;
    uint64_t until;
    const char *name;
    item *items;
    uint32_t name_len, item_count;
    uint8_t mood;
} entity;

typedef struct {
    uint32_t frame;
    uint64_t dice;
    size_t count;
    entity *entities;
} world;

typedef struct {
    uint8_t *at;
} pool;

static void *room(size_t size) {
    void *p = malloc(size);
    if (!p) exit(1);
    return p;
}

static inline void *from_pool(pool *p, size_t size, size_t align) {
    uint8_t *at = (uint8_t *)(((uintptr_t)p->at + align - 1) & ~(uintptr_t)(align - 1));
    p->at = at + size;
    return at;
}

static uint64_t next(uint64_t *dice) {
    *dice = *dice * 6364136223846793005u + 1442695040888963407u;
    return *dice >> 16;
}

static float spread(uint64_t *dice, float reach) {
    return (float)((int32_t)(next(dice) & 0xffff) - 32768) * (reach / 32768.0f);
}

static place some_place(uint64_t *dice, float reach) {
    place p;
    p.x = spread(dice, reach);
    p.y = spread(dice, reach);
    p.z = spread(dice, reach);
    return p;
}

static void set_mood(entity *e, uint64_t r) {
    uint32_t other = (uint32_t)((r >> 8) % COUNT);
    e->mood = r % 4 < 2 ? IDLE : r % 4 == 2 ? HUNTING : FLEEING;
    e->other = e->mood == IDLE ? 0 : other;
    e->until = e->mood == FLEEING ? r >> 24 : 0;
}

static void make(entity *e, uint32_t id, uint64_t *dice) {
    memset(e, 0, sizeof *e);
    uint64_t r = next(dice), letters = next(dice);
    e->id = id;
    e->name_len = 3 + r % 10;
    char *name = room(e->name_len);
    for (uint32_t i = 0; i < e->name_len; i++, letters >>= 4) name[i] = (char)('a' + letters % 16);
    e->name = name;
    e->item_count = r >> 8 & 3;
    e->items = room(4 * sizeof(item));
    for (uint32_t k = 0; k < e->item_count; k++) e->items[k] = (item){1 + k, r >> (10 + k * 6) & 63};
    e->place = some_place(dice, 1000.0f);
    e->speed = some_place(dice, 60.0f);
    e->health = 1000;
    e->is_alive = true;
    set_mood(e, next(dice));
    if ((r >> 30 & 3) == 0) {
        e->has_leader = true;
        e->leader = (uint32_t)((r >> 32) % COUNT);
    }
}

static void step(world *w) {
    w->frame++;
    for (entity *e = w->entities, *end = e + w->count; e < end; e++) {
        e->place.x += e->speed.x * 0.015625f;
        e->place.y += e->speed.y * 0.015625f;
        e->place.z += e->speed.z * 0.015625f;
    }
    for (int i = 0; i < EVENTS; i++) {
        uint64_t r = next(&w->dice);
        entity *e = &w->entities[r % COUNT];
        set_mood(e, next(&w->dice));
        e->health = (uint16_t)((r >> 20) % 1001);
        e->is_alive = e->health > 0;
        for (uint32_t k = 0; k < e->item_count; k++) e->items[k].count++;
    }
}

#define PUT(p, v) (memcpy(p, &(v), sizeof(v)), (p) += sizeof(v))

static inline uint8_t *put_count(uint8_t *p, uint64_t count) {
    if (count < 0xff) {
        *p++ = (uint8_t)count;
    } else {
        *p++ = 0xff;
        PUT(p, count);
    }
    return p;
}

static uint8_t *to_bytes(const world *w, size_t *len) {
    size_t size = w->count * 64 + 64;
    uint8_t *bytes = room(size), *p = bytes, *end = bytes + size;
    PUT(p, w->frame);
    PUT(p, w->dice);
    p = put_count(p, w->count);
    for (const entity *e = w->entities, *last = e + w->count; e < last; e++) {
        size_t most = 80 + e->name_len + (size_t)e->item_count * 6;
        if ((size_t)(end - p) < most) {
            size_t used = (size_t)(p - bytes);
            size = size * 2 + most;
            bytes = realloc(bytes, size);
            if (!bytes) exit(1);
            p = bytes + used;
            end = bytes + size;
        }
        PUT(p, e->id);
        PUT(p, e->place);
        PUT(p, e->speed);
        p = put_count(p, e->name_len);
        memcpy(p, e->name, e->name_len);
        p += e->name_len;
        PUT(p, e->health);
        *p++ = e->is_alive;
        *p++ = e->mood;
        if (e->mood != IDLE) PUT(p, e->other);
        if (e->mood == FLEEING) PUT(p, e->until);
        *p++ = e->has_leader;
        if (e->has_leader) PUT(p, e->leader);
        p = put_count(p, e->item_count);
        for (uint32_t k = 0; k < e->item_count; k++) {
            PUT(p, e->items[k].kind);
            PUT(p, e->items[k].count);
        }
    }
    *len = (size_t)(p - bytes);
    return bytes;
}

static bool is_utf8(const uint8_t *p, size_t len) {
    const uint8_t *end = p + len;
    while (p < end) {
        if (*p < 0x80) {
            p++;
            continue;
        }
        uint8_t a = *p, low = 0x80, high = 0xbf;
        int more = a >= 0xc2 && a <= 0xdf ? 1 : a >= 0xe0 && a <= 0xef ? 2 : a >= 0xf0 && a <= 0xf4 ? 3 : 0;
        if (more == 0 || end - p <= more) return false;
        if (a == 0xe0) low = 0xa0;
        if (a == 0xed) high = 0x9f;
        if (a == 0xf0) low = 0x90;
        if (a == 0xf4) high = 0x8f;
        if (p[1] < low || p[1] > high) return false;
        for (int i = 2; i <= more; i++) if ((p[i] & 0xc0) != 0x80) return false;
        p += more + 1;
    }
    return true;
}

typedef struct {
    const uint8_t *at, *end;
} reader;

static inline bool take(reader *from, void *into, size_t size) {
    if ((size_t)(from->end - from->at) < size) return false;
    memcpy(into, from->at, size);
    from->at += size;
    return true;
}

static inline bool take_count(reader *from, uint64_t *count) {
    uint8_t small;
    if (!take(from, &small, 1)) return false;
    *count = small;
    return small < 0xff || take(from, count, 8);
}

static inline bool take_flag(reader *from, bool *flag) {
    uint8_t v;
    if (!take(from, &v, 1) || v > 1) return false;
    *flag = v;
    return true;
}

static bool take_entity(reader *from, pool *p, entity *e) {
    uint64_t len, count;
    if (!take(from, &e->id, 4) || !take(from, &e->place, 12) || !take(from, &e->speed, 12)) return false;
    if (!take_count(from, &len) || len > (size_t)(from->end - from->at) || !is_utf8(from->at, len)) return false;
    char *name = from_pool(p, len, 1);
    memcpy(name, from->at, len);
    from->at += len;
    e->name = name;
    e->name_len = (uint32_t)len;
    if (!take(from, &e->health, 2) || !take_flag(from, &e->is_alive) || !take(from, &e->mood, 1) || e->mood > FLEEING) return false;
    e->other = 0;
    e->until = 0;
    e->leader = 0;
    if (e->mood != IDLE && !take(from, &e->other, 4)) return false;
    if (e->mood == FLEEING && !take(from, &e->until, 8)) return false;
    if (!take_flag(from, &e->has_leader) || (e->has_leader && !take(from, &e->leader, 4))) return false;
    if (!take_count(from, &count) || count > (size_t)(from->end - from->at) / 6) return false;
    e->items = from_pool(p, count * sizeof(item), _Alignof(item));
    e->item_count = (uint32_t)count;
    for (uint32_t k = 0; k < count; k++) {
        if (!take(from, &e->items[k].kind, 2) || !take(from, &e->items[k].count, 4)) return false;
    }
    return true;
}

static bool from_bytes(const uint8_t *bytes, size_t len, world *w, void **memory) {
    reader from = {bytes, bytes + len};
    uint64_t count;
    if (!take(&from, &w->frame, 4) || !take(&from, &w->dice, 8) || !take_count(&from, &count)) return false;
    if (count > (size_t)(from.end - from.at) / 34) return false;
    pool p;
    p.at = *memory = room(count * (sizeof(entity) + 4) + len * 2 + 64);
    w->count = count;
    w->entities = from_pool(&p, count * sizeof(entity), _Alignof(entity));
    for (size_t i = 0; i < count; i++) if (!take_entity(&from, &p, &w->entities[i])) return false;
    return from.at == from.end;
}

static bool same_place(place a, place b) { return a.x == b.x && a.y == b.y && a.z == b.z; }

static bool same(const world *a, const world *b) {
    if (a->frame != b->frame || a->dice != b->dice || a->count != b->count) return false;
    for (size_t i = 0; i < a->count; i++) {
        const entity *x = &a->entities[i], *y = &b->entities[i];
        if (x->id != y->id || !same_place(x->place, y->place) || !same_place(x->speed, y->speed)) return false;
        if (x->name_len != y->name_len || memcmp(x->name, y->name, x->name_len) != 0) return false;
        if (x->health != y->health || x->is_alive != y->is_alive || x->mood != y->mood || x->other != y->other || x->until != y->until) return false;
        if (x->has_leader != y->has_leader || x->leader != y->leader || x->item_count != y->item_count) return false;
        for (uint32_t k = 0; k < x->item_count; k++) {
            if (x->items[k].kind != y->items[k].kind || x->items[k].count != y->items[k].count) return false;
        }
    }
    return true;
}

static uint64_t mixed(uint64_t sum, uint64_t value) { return (sum ^ value) * 0x9e3779b97f4a7c15u ^ sum >> 29; }

static uint64_t read_padded(const uint8_t *bytes, size_t len) {
    uint64_t word = 0;
    if (len >= 8) memcpy(&word, bytes, 8);
    else memcpy(&word, bytes, len);
    return word;
}

static uint64_t hashed(const uint8_t *bytes, size_t len) {
    uint64_t sum = len;
    for (size_t i = 0; i < len; i += 8) sum = mixed(sum, read_padded(bytes + i, len - i));
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void stop(const char *why) {
    fprintf(stderr, "%s\n", why);
    exit(101);
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoull(argv[1], NULL, 10) : 12;
    uint64_t dice = 11;
    world w = {0, 0, COUNT, room(COUNT * sizeof(entity))};
    for (uint32_t i = 0; i < COUNT; i++) make(&w.entities[i], i, &dice);
    w.dice = dice;
    size_t saved = 0, len;
    uint64_t sum = 0, spent = 0, worst = 0, counted = 0;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        step(&w);
        uint8_t *bytes = to_bytes(&w, &len);
        world again;
        void *memory = NULL;
        if (!from_bytes(bytes, len, &again, &memory)) stop("refused");
        if (!same(&again, &w)) stop("something else came back");
        saved += len;
        sum = mixed(sum, read_padded(bytes + len / 2, len - len / 2));
        free(memory);
        free(bytes);
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    uint8_t *bytes = to_bytes(&w, &len);
    printf("saved %zu %016" PRIx64 " %016" PRIx64 "\n", saved, sum, hashed(bytes, len));
    size_t refused = 0;
    uint64_t others = 0;
    for (int turn = 0; turn < 32; turn++) {
        uint8_t *broken = room(len);
        memcpy(broken, bytes, len);
        size_t at = next(&dice) % len, size = len;
        if (turn % 4 == 0) size = at;
        else broken[at] ^= (uint8_t)(1 << next(&dice) % 8);
        world again;
        void *memory = NULL;
        if (from_bytes(broken, size, &again, &memory)) {
            size_t length;
            uint8_t *packed = to_bytes(&again, &length);
            others = mixed(others, hashed(packed, length));
            free(packed);
        } else {
            refused++;
        }
        free(memory);
        free(broken);
    }
    printf("refused %zu %016" PRIx64 "\n", refused, others);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
