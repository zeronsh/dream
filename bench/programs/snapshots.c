#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { COUNT = 20000, EVENTS = 600, MOVING = 1, NAME = 16 };
#define DT 0.015625f
#define EDGE 1000.0f
#define FAR 1048576.0f
#define MAGIC 0x31766173u

typedef struct { uint32_t some, value; } target;

typedef struct {
    float x, y, z, vx, vy, vz;
    target target;
    uint64_t name[2];
    uint16_t health, kind, team;
    uint8_t flags, name_len;
} entity;

typedef struct {
    int32_t x, y, z;
    int16_t vx, vy, vz;
    uint16_t health, team;
    uint8_t flags, name_len;
    target target;
    uint64_t name[2];
} wire;

_Static_assert(sizeof(entity) == 56 && sizeof(wire) == 48, "no gaps");

static uint64_t next(uint64_t *dice) {
    *dice = *dice * 6364136223846793005u + 1442695040888963407u;
    return *dice >> 16;
}

static inline uint64_t read8(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline uint32_t read4(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static inline uint64_t kept(uint64_t word, size_t bytes) {
    return bytes >= 8 ? word : word & (((uint64_t)1 << (bytes * 8)) - 1);
}

static inline size_t less(size_t a, size_t b) { return a > b ? a - b : 0; }

static uint64_t letters(uint64_t *dice) {
    uint64_t word = next(dice);
    word ^= next(dice) << 32;
    return (word & 0x0f0f0f0f0f0f0f0fu) + 0x6161616161616161u;
}

static void rename_to(entity *e, uint64_t *dice, size_t len) {
    uint64_t low = letters(dice), high = letters(dice);
    e->name[0] = kept(low, len);
    e->name[1] = kept(high, less(len, 8));
    e->name_len = (uint8_t)len;
}

static float spread(uint64_t *dice, float reach) {
    return (float)((int32_t)(next(dice) & 0xffff) - 32768) * (reach / 32768.0f);
}

static void make(entity *e, uint64_t *dice) {
    memset(e, 0, sizeof *e);
    e->x = spread(dice, EDGE);
    e->y = spread(dice, EDGE);
    e->z = spread(dice, EDGE);
    e->vx = spread(dice, 60.0f);
    e->vy = spread(dice, 60.0f);
    e->vz = spread(dice, 60.0f);
    e->health = 1000;
    uint64_t r = next(dice);
    e->kind = (uint16_t)(r % 300);
    e->team = r >> 16 & 7;
    e->flags = (r >> 20) % 10 < 3 ? MOVING : 0;
    if ((r >> 30 & 3) == 0) e->target = (target){1, (uint32_t)((r >> 32) % COUNT)};
    rename_to(e, dice, 3 + (r >> 40) % 14);
}

static void step(entity *entities, uint64_t *dice) {
    for (entity *e = entities; e < entities + COUNT; e++) {
        if (!(e->flags & MOVING)) continue;
        e->x += e->vx * DT;
        e->y += e->vy * DT;
        e->z += e->vz * DT;
        if (e->x < -EDGE || e->x > EDGE) e->vx = -e->vx;
        if (e->y < -EDGE || e->y > EDGE) e->vy = -e->vy;
        if (e->z < -EDGE || e->z > EDGE) e->vz = -e->vz;
    }
    for (int i = 0; i < EVENTS; i++) {
        uint64_t r = next(dice);
        uint32_t v = r >> 20 & 0xffffff;
        entity *e = &entities[r % COUNT];
        switch (r >> 44) {
        case 0: case 1: case 2: case 3: case 4: case 5: e->health = (uint16_t)(v % 1001); break;
        case 6: case 7: case 8: e->target = v & 3 ? (target){1, (v >> 2) % COUNT} : (target){0, 0}; break;
        case 9: case 10: case 11: e->flags ^= MOVING; break;
        case 12: case 13: case 14: e->flags ^= (uint8_t)(2 << v % 6); break;
        default: rename_to(e, dice, 3 + v % 14);
        }
    }
}

static inline int32_t quantized(float v, float scale) { return (int32_t)floorf(v * scale + 0.5f); }

static void quantize(const entity *restrict e, wire *restrict w) {
    for (size_t i = 0; i < COUNT; i++, e++, w++) {
        w->x = quantized(e->x, 64.0f);
        w->y = quantized(e->y, 64.0f);
        w->z = quantized(e->z, 64.0f);
        w->vx = (int16_t)quantized(e->vx, 256.0f);
        w->vy = (int16_t)quantized(e->vy, 256.0f);
        w->vz = (int16_t)quantized(e->vz, 256.0f);
        w->health = e->health;
        w->team = e->team;
        w->flags = e->flags;
        w->name_len = e->name_len;
        w->target = e->target;
        memcpy(w->name, e->name, NAME);
    }
}

typedef struct {
    uint8_t *at;
    uint64_t bits;
    uint32_t count;
} writer;

static const uint8_t WIDTHS[4] = {6, 10, 16, 32};

static inline void put(writer *out, uint64_t value, uint32_t count) {
    out->bits |= value << out->count;
    out->count += count;
    memcpy(out->at, &out->bits, 8);
    out->at += out->count >> 3;
    out->bits >>= out->count & 0x38;
    out->count &= 7;
}

static inline void put_number(writer *out, uint32_t value) {
    for (; value >= 16; value >>= 4) put(out, (value & 15) | 16, 5);
    put(out, value, 5);
}

static inline void put_difference(writer *out, int32_t old, int32_t new) {
    int32_t d = (int32_t)((uint32_t)new - (uint32_t)old);
    uint32_t z = (uint32_t)d << 1 ^ (uint32_t)(d >> 31);
    uint32_t class = (z >= 64) + (z >= 1024) + (z >= 65536);
    put(out, class | (uint64_t)z << 2, WIDTHS[class] + 2u);
}

static size_t encode(const wire *restrict a, const wire *restrict b, uint32_t frame, uint8_t *restrict bytes) {
    writer out = {bytes, 0, 0};
    put(&out, frame, 32);
    put(&out, COUNT, 16);
    uint32_t run = 0;
    for (size_t i = 0; i < COUNT; i++, a++, b++) {
        if (memcmp(a, b, sizeof *a) == 0) {
            run++;
            continue;
        }
        put_number(&out, run);
        run = 0;
        bool place = memcmp(&a->x, &b->x, 12) != 0;
        bool speed = memcmp(&a->vx, &b->vx, 6) != 0;
        bool health = a->health != b->health;
        bool flags = a->flags != b->flags;
        bool aim = memcmp(&a->target, &b->target, 8) != 0;
        bool name = a->name_len != b->name_len || memcmp(a->name, b->name, NAME) != 0;
        put(&out, place | speed << 1 | health << 2 | flags << 3 | aim << 4 | name << 5, 6);
        if (place) {
            put_difference(&out, a->x, b->x);
            put_difference(&out, a->y, b->y);
            put_difference(&out, a->z, b->z);
        }
        if (speed) put(&out, (uint16_t)b->vx | (uint64_t)(uint16_t)b->vy << 16 | (uint64_t)(uint16_t)b->vz << 32, 48);
        if (health) put(&out, b->health, 10);
        if (flags) put(&out, b->flags, 8);
        if (aim) put(&out, b->target.some | b->target.value << 1, b->target.some ? 16 : 1);
        if (name) {
            put(&out, b->name_len, 5);
            uint32_t left = b->name_len;
            for (int k = 0; k < 2; k++) {
                uint32_t first = left < 4 ? left : 4;
                put(&out, b->name[k] & 0xffffffff, first * 8);
                left -= first;
                uint32_t second = left < 4 ? left : 4;
                put(&out, b->name[k] >> 32, second * 8);
                left -= second;
            }
        }
    }
    if (run > 0) put_number(&out, run);
    return (size_t)(out.at - bytes) + (out.count > 0);
}

typedef struct {
    const uint8_t *bytes;
    size_t len, at;
} reader;

static inline uint64_t read_padded(const uint8_t *bytes, size_t len, size_t at) {
    if (at + 8 <= len) return read8(bytes + at);
    uint64_t word = 0;
    if (at < len) memcpy(&word, bytes + at, len - at);
    return word;
}

static inline bool take(reader *from, uint32_t count, uint32_t *value) {
    size_t end = from->at + count;
    if (end > from->len * 8) return false;
    uint64_t word = read_padded(from->bytes, from->len, from->at >> 3) >> (from->at & 7);
    from->at = end;
    *value = (uint32_t)(word & (((uint64_t)1 << count) - 1));
    return true;
}

static inline bool take_number(reader *from, size_t *value) {
    *value = 0;
    for (uint32_t shift = 0; shift < 20; shift += 4) {
        uint32_t part;
        if (!take(from, 5, &part)) return false;
        *value |= (size_t)(part & 15) << shift;
        if (part < 16) return true;
    }
    return false;
}

static inline bool take_difference(reader *from, int32_t *value) {
    uint32_t class, z;
    if (!take(from, 2, &class) || !take(from, WIDTHS[class], &z)) return false;
    *value = (int32_t)((uint32_t)*value + (z >> 1 ^ -(z & 1)));
    return true;
}

static bool decode(reader *from, const wire *restrict old, wire *restrict into, uint32_t *frame) {
    uint32_t v;
    if (!take(from, 32, frame) || !take(from, 16, &v) || v != COUNT) return false;
    memcpy(into, old, COUNT * sizeof *into);
    size_t at = 0;
    while (at < COUNT) {
        size_t run;
        if (!take_number(from, &run)) return false;
        at += run;
        if (at == COUNT) break;
        if (at > COUNT) return false;
        wire *w = &into[at++];
        uint32_t mask;
        if (!take(from, 6, &mask) || mask == 0) return false;
        if (mask & 1 && (!take_difference(from, &w->x) || !take_difference(from, &w->y) || !take_difference(from, &w->z))) return false;
        if (mask & 2) {
            if (!take(from, 16, &v)) return false;
            w->vx = (int16_t)v;
            if (!take(from, 16, &v)) return false;
            w->vy = (int16_t)v;
            if (!take(from, 16, &v)) return false;
            w->vz = (int16_t)v;
        }
        if (mask & 4) {
            if (!take(from, 10, &v) || v > 1000) return false;
            w->health = (uint16_t)v;
        }
        if (mask & 8) {
            if (!take(from, 8, &v)) return false;
            w->flags = (uint8_t)v;
        }
        if (mask & 16) {
            w->target = (target){0, 0};
            if (!take(from, 1, &v)) return false;
            if (v) {
                if (!take(from, 15, &v) || v >= COUNT) return false;
                w->target = (target){1, v};
            }
        }
        if (mask & 32) {
            if (!take(from, 5, &v) || v > NAME) return false;
            w->name_len = (uint8_t)v;
            uint32_t left = v;
            for (int k = 0; k < 2; k++) {
                uint32_t low, high;
                uint32_t first = left < 4 ? left : 4;
                if (!take(from, first * 8, &low)) return false;
                left -= first;
                uint32_t second = left < 4 ? left : 4;
                if (!take(from, second * 8, &high)) return false;
                left -= second;
                w->name[k] = low | (uint64_t)high << 32;
            }
        }
    }
    return (from->at + 7) >> 3 == from->len && take(from, (uint32_t)(from->len * 8 - from->at), &v) && v == 0;
}

static inline uint8_t *put_word(uint8_t *p, uint32_t value) {
    memcpy(p, &value, 4);
    return p + 4;
}

static inline uint8_t *put_leb(uint8_t *p, uint32_t value) {
    for (; value >= 128; value >>= 7) *p++ = (uint8_t)(value | 128);
    *p++ = (uint8_t)value;
    return p;
}

static size_t save(const entity *restrict e, uint32_t frame, uint8_t *restrict bytes) {
    uint8_t *p = put_word(put_word(put_word(bytes, MAGIC), frame), COUNT);
    for (const entity *end = e + COUNT; e < end; e++) {
        bool fast = e->vx != 0.0f || e->vy != 0.0f || e->vz != 0.0f;
        *p++ = e->flags;
        *p++ = (uint8_t)(e->target.some | fast << 1 | e->name_len << 2);
        memcpy(p, &e->x, 12);
        p += 12;
        if (fast) {
            memcpy(p, &e->vx, 12);
            p += 12;
        }
        p = put_leb(p, e->health);
        p = put_leb(p, e->kind);
        p = put_leb(p, e->team);
        if (e->target.some) p = put_leb(p, e->target.value);
        memcpy(p, e->name, NAME);
        p += e->name_len;
    }
    return (size_t)(p - bytes);
}

static inline bool get_word(reader *from, uint32_t *value) {
    if (from->len - from->at < 4) return false;
    *value = read4(from->bytes + from->at);
    from->at += 4;
    return true;
}

static inline bool get_byte(reader *from, uint8_t *value) {
    if (from->at >= from->len) return false;
    *value = from->bytes[from->at++];
    return true;
}

static inline bool get_leb(reader *from, uint32_t limit, uint32_t *value) {
    *value = 0;
    for (uint32_t shift = 0; shift < 21; shift += 7) {
        uint8_t part;
        if (!get_byte(from, &part)) return false;
        *value |= (uint32_t)(part & 127) << shift;
        if (part < 128) return *value < limit;
    }
    return false;
}

static inline bool get_real(reader *from, float *value) {
    uint32_t bits;
    if (!get_word(from, &bits)) return false;
    memcpy(value, &bits, 4);
    return fabsf(*value) < FAR;
}

static bool load(reader *from, entity *restrict into, uint32_t *frame) {
    uint32_t v;
    if (!get_word(from, &v) || v != MAGIC || !get_word(from, frame) || !get_word(from, &v) || v != COUNT) return false;
    for (entity *e = into; e < into + COUNT; e++) {
        uint8_t mark;
        if (!get_byte(from, &e->flags) || !get_byte(from, &mark)) return false;
        if (!get_real(from, &e->x) || !get_real(from, &e->y) || !get_real(from, &e->z)) return false;
        e->vx = e->vy = e->vz = 0.0f;
        if (mark & 2 && (!get_real(from, &e->vx) || !get_real(from, &e->vy) || !get_real(from, &e->vz))) return false;
        if (!get_leb(from, 1001, &v)) return false;
        e->health = (uint16_t)v;
        if (!get_leb(from, 65536, &v)) return false;
        e->kind = (uint16_t)v;
        if (!get_leb(from, 65536, &v)) return false;
        e->team = (uint16_t)v;
        e->target = (target){0, 0};
        if (mark & 1) {
            if (!get_leb(from, COUNT, &v)) return false;
            e->target = (target){1, v};
        }
        size_t len = mark >> 2;
        if (len > NAME || from->len - from->at < len) return false;
        e->name[0] = kept(read_padded(from->bytes, from->len, from->at), len);
        e->name[1] = kept(read_padded(from->bytes, from->len, from->at + 8), less(len, 8));
        e->name_len = (uint8_t)len;
        from->at += len;
    }
    return from->at == from->len;
}

static inline uint64_t mixed(uint64_t sum, uint64_t value) { return (sum ^ value) * 0x9e3779b97f4a7c15u ^ sum >> 29; }

static uint64_t hashed(const wire *w) {
    uint64_t sum = 1;
    for (const wire *end = w + COUNT; w < end; w++) {
        sum = mixed(sum, (uint32_t)w->x | (uint64_t)(uint32_t)w->y << 32);
        sum = mixed(sum, (uint32_t)w->z | (uint64_t)(uint16_t)w->vx << 32 | (uint64_t)(uint16_t)w->vy << 48);
        sum = mixed(sum, (uint16_t)w->vz | (uint64_t)w->health << 16 | (uint64_t)w->team << 32 | (uint64_t)w->flags << 48);
        sum = mixed(sum, (w->target.some ? w->target.value : UINT32_MAX) | (uint64_t)w->name_len << 32);
        sum = mixed(mixed(sum, w->name[0]), w->name[1]);
    }
    return sum;
}

static size_t damage(const uint8_t *whole, size_t len, uint8_t *into, int turn, uint64_t *dice) {
    size_t at = next(dice) % len;
    if (turn % 4 == 0) {
        memcpy(into, whole, at);
        return at;
    }
    memcpy(into, whole, len);
    into[at] ^= (uint8_t)(1 << next(dice) % 8);
    return len;
}

static void *room(size_t size) {
    void *p = calloc(size, 1);
    if (!p) exit(1);
    return p;
}

static void stop(const char *why) {
    fprintf(stderr, "%s\n", why);
    exit(101);
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void rotate(wire **history) {
    wire *last = history[3];
    memmove(history + 1, history, 3 * sizeof *history);
    history[0] = last;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoull(argv[1], NULL, 10) : 12;
    uint64_t dice = 7;
    entity *entities = room(COUNT * sizeof *entities), *again = room(COUNT * sizeof *again);
    for (size_t i = 0; i < COUNT; i++) make(&entities[i], &dice);
    wire *server[4], *client[4];
    for (int k = 0; k < 4; k++) {
        server[k] = room(COUNT * sizeof(wire));
        client[k] = room(COUNT * sizeof(wire));
        quantize(entities, server[k]);
        quantize(entities, client[k]);
    }
    uint8_t *message = room(COUNT * 48 + 64), *file = room(COUNT * 64 + 64), *broken = room(COUNT * 64 + 64);
    size_t sent = 0, saved = 0, size = 0, filed = 0;
    uint64_t sum = 0, spent = 0, worst = 0, counted = 0;
    uint32_t seen;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        step(entities, &dice);
        rotate(server);
        rotate(client);
        quantize(entities, server[0]);
        size = encode(server[3], server[0], (uint32_t)f, message);
        if (!decode(&(reader){message, size, 0}, client[3], client[0], &seen)) stop("message refused");
        if (seen != f || memcmp(client[0], server[0], COUNT * sizeof(wire)) != 0) stop("the client sees something else");
        filed = save(entities, (uint32_t)f, file);
        if (!load(&(reader){file, filed, 0}, again, &seen)) stop("file refused");
        if (seen != f || memcmp(again, entities, COUNT * sizeof(entity)) != 0) stop("the file holds something else");
        sent += size;
        saved += filed;
        sum = mixed(sum, message[size / 2] | (uint64_t)size << 8);
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    printf("sent %zu saved %zu %016" PRIx64 " %016" PRIx64 "\n", sent, saved, sum, hashed(client[0]));
    size_t refused = 0, places = 0;
    uint64_t others = 0;
    for (int turn = 0; turn < 40; turn++) {
        reader from = {broken, damage(message, size, broken, turn, &dice), 0};
        if (decode(&from, client[3], client[1], &seen)) {
            others = mixed(others, hashed(client[1]) ^ seen);
        } else {
            refused++;
            places += from.at;
        }
    }
    printf("messages refused %zu %zu %016" PRIx64 "\n", refused, places, others);
    refused = places = others = 0;
    for (int turn = 0; turn < 40; turn++) {
        reader from = {broken, damage(file, filed, broken, turn, &dice), 0};
        if (load(&from, again, &seen)) {
            quantize(again, client[1]);
            others = mixed(others, hashed(client[1]) ^ seen);
        } else {
            refused++;
            places += from.at;
        }
    }
    printf("files refused %zu %zu %016" PRIx64 "\n", refused, places, others);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
