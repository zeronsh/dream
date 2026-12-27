#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { COUNT = 3000, CLIENTS = 32, ROOM = 1200 };
#define EDGE 512.0f
#define DT 0.03125f

typedef struct {
    uint32_t x, y;
    uint16_t turn, health;
    uint8_t weapon, flags;
} seen;
typedef struct {
    float x[COUNT], y[COUNT], vx[COUNT], vy[COUNT];
    seen seen[COUNT];
} moving;
typedef struct {
    size_t of;
    uint32_t next_packet;
    float urgent[COUNT];
    seen known[COUNT], shows[COUNT];
} client;
typedef struct {
    float weight;
    uint32_t index;
} pick;
typedef struct {
    uint8_t bytes[ROOM + 64];
    size_t len;
    uint64_t held;
    uint32_t count;
} writer;
typedef struct {
    const uint8_t *bytes;
    size_t len, at;
    uint64_t held;
    uint32_t count;
} reader;

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 24;
}

static bool same(const seen *a, const seen *b) {
    return a->x == b->x && a->y == b->y && a->turn == b->turn && a->health == b->health && a->weapon == b->weapon && a->flags == b->flags;
}

static void put(writer *w, uint64_t value, uint32_t bits) {
    w->held |= value << w->count;
    w->count += bits;
    while (w->count >= 8) {
        w->bytes[w->len++] = (uint8_t)w->held;
        w->held >>= 8;
        w->count -= 8;
    }
}
static void put_number(writer *w, uint32_t value) {
    uint32_t bits = 32 - __builtin_clz(value | 1);
    put(w, bits - 1, 5);
    put(w, value, bits);
}
static void put_signed(writer *w, int32_t value) { put_number(w, (uint32_t)value << 1 ^ (uint32_t)(value >> 31)); }

static bool take(reader *r, uint32_t bits, uint64_t *value) {
    while (r->count < bits) {
        if (r->at >= r->len) return false;
        r->held |= (uint64_t)r->bytes[r->at++] << r->count;
        r->count += 8;
    }
    *value = r->held & ((UINT64_C(1) << bits) - 1);
    r->held >>= bits;
    r->count -= bits;
    return true;
}
static bool take_signed(reader *r, int32_t *value) {
    uint64_t bits, n;
    if (!take(r, 5, &bits) || !take(r, (uint32_t)bits + 1, &n)) return false;
    *value = (int32_t)(n >> 1) ^ -(int32_t)(n & 1);
    return true;
}

static float clamp(float v, float low, float high) { return v < low ? low : v > high ? high : v; }

static void advance(moving *restrict m, uint64_t *dice) {
    for (size_t i = 0; i < COUNT; i++) {
        m->x[i] += m->vx[i] * DT;
        m->y[i] += m->vy[i] * DT;
        m->vx[i] = m->x[i] < 0 || m->x[i] > EDGE ? -m->vx[i] : m->vx[i];
        m->vy[i] = m->y[i] < 0 || m->y[i] > EDGE ? -m->vy[i] : m->vy[i];
        m->x[i] = clamp(m->x[i], 0, EDGE);
        m->y[i] = clamp(m->y[i], 0, EDGE);
    }
    for (size_t i = 0; i < COUNT; i++) {
        m->seen[i].x = (uint32_t)(m->x[i] * 128.0f);
        m->seen[i].y = (uint32_t)(m->y[i] * 128.0f);
    }
    for (size_t k = 0; k < COUNT / 10; k++) {
        uint64_t r = next(dice);
        seen *s = &m->seen[r % COUNT];
        switch (r >> 16 & 7) {
        case 0: case 1: case 2: case 3: s->turn = (uint16_t)(r >> 20); break;
        case 4: case 5: s->health = (r >> 20) % 101; break;
        case 6: s->weapon = r >> 20 & 15; break;
        default: s->flags ^= (uint8_t)(1 << (r >> 20 & 7));
        }
    }
}

static void weigh(client *restrict c, const moving *restrict m) {
    float px = m->x[c->of], py = m->y[c->of];
    for (size_t i = 0; i < COUNT; i++) {
        float dx = m->x[i] - px, dy = m->y[i] - py;
        c->urgent[i] += 1.0f / (1.0f + (dx * dx + dy * dy) * 0.001f);
    }
}

static int by_weight(const void *l, const void *r) {
    const pick *a = l, *b = r;
    if (a->weight != b->weight) return a->weight > b->weight ? -1 : 1;
    return a->index < b->index ? -1 : 1;
}

static size_t picked(const client *c, const moving *m, pick *picks) {
    size_t n = 0;
    for (size_t i = 0; i < COUNT; i++)
        if (c->urgent[i] > 0.75f && !same(&c->known[i], &m->seen[i])) picks[n++] = (pick){c->urgent[i], (uint32_t)i};
    qsort(picks, n, sizeof *picks, by_weight);
    return n;
}

static size_t write_packet(client *c, const moving *m, const pick *picks, size_t n, writer *w) {
    w->len = 0;
    w->held = w->count = 0;
    put(w, ++c->next_packet, 32);
    size_t sent = 0;
    for (; sent < n && w->len <= ROOM - 24; sent++) {
        size_t i = picks[sent].index;
        const seen *old = &c->known[i], *new = &m->seen[i];
        put(w, 1, 1);
        put(w, i, 12);
        bool moved = old->x != new->x || old->y != new->y;
        put(w, moved, 1);
        if (moved) {
            put_signed(w, (int32_t)new->x - (int32_t)old->x);
            put_signed(w, (int32_t)new->y - (int32_t)old->y);
        }
        put(w, old->turn != new->turn, 1);
        if (old->turn != new->turn) put(w, new->turn, 16);
        put(w, old->health != new->health, 1);
        if (old->health != new->health) put(w, new->health, 7);
        put(w, old->weapon != new->weapon, 1);
        if (old->weapon != new->weapon) put(w, new->weapon, 4);
        put(w, old->flags != new->flags, 1);
        if (old->flags != new->flags) put(w, new->flags, 8);
    }
    put(w, 0, 1);
    if (w->count) put(w, 0, 8 - w->count);
    return sent;
}

static bool read_packet(client *c, const uint8_t *bytes, size_t len, uint32_t *packet) {
    reader r = {.bytes = bytes, .len = len};
    uint64_t v;
    if (!take(&r, 32, &v)) return false;
    *packet = (uint32_t)v;
    for (;;) {
        uint64_t i;
        int32_t by;
        if (!take(&r, 1, &v)) return false;
        if (!v) return true;
        if (!take(&r, 12, &i) || i >= COUNT) return false;
        seen s = c->shows[i];
        if (!take(&r, 1, &v)) return false;
        if (v) {
            if (!take_signed(&r, &by)) return false;
            s.x += (uint32_t)by;
            if (!take_signed(&r, &by)) return false;
            s.y += (uint32_t)by;
        }
        if (!take(&r, 1, &v)) return false;
        if (v) {
            if (!take(&r, 16, &v)) return false;
            s.turn = (uint16_t)v;
        }
        if (!take(&r, 1, &v)) return false;
        if (v) {
            if (!take(&r, 7, &v)) return false;
            s.health = (uint16_t)v;
        }
        if (!take(&r, 1, &v)) return false;
        if (v) {
            if (!take(&r, 4, &v)) return false;
            s.weapon = (uint8_t)v;
        }
        if (!take(&r, 1, &v)) return false;
        if (v) {
            if (!take(&r, 8, &v)) return false;
            s.flags = (uint8_t)v;
        }
        c->shows[i] = s;
    }
}

static uint64_t mixed(uint64_t sum, uint64_t value) { return ((sum ^ value) * 0x9e3779b97f4a7c15u) ^ sum >> 29; }
static uint64_t hashed(const uint8_t *bytes, size_t len) {
    uint64_t sum = len;
    for (size_t at = 0; at < len; at += 8) {
        uint64_t part = 0;
        if (len - at >= 8) memcpy(&part, bytes + at, 8);
        else memcpy(&part, bytes + at, len - at);
        sum = mixed(sum, part);
    }
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 60;
    uint64_t dice = 21;
    moving *m = calloc(1, sizeof *m);
    for (size_t i = 0; i < COUNT; i++) {
        m->x[i] = (float)(next(&dice) & 0xffff) * (EDGE / 65536.0f);
        m->y[i] = (float)(next(&dice) & 0xffff) * (EDGE / 65536.0f);
        m->vx[i] = (float)(next(&dice) & 0xffff) * (24.0f / 65536.0f) - 12.0f;
        m->vy[i] = (float)(next(&dice) & 0xffff) * (24.0f / 65536.0f) - 12.0f;
        m->seen[i].health = 100;
    }
    client *clients = calloc(CLIENTS, sizeof *clients);
    for (size_t k = 0; k < CLIENTS; k++) clients[k].of = k * 91;
    pick *picks = malloc(COUNT * sizeof *picks);
    writer w;
    uint64_t sum = 0, bytes = 0, sent = 0, lost = 0, spent = 0, worst = 0, counted = 0;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        advance(m, &dice);
        for (size_t k = 0; k < CLIENTS; k++) {
            client *c = &clients[k];
            weigh(c, m);
            size_t n = picked(c, m, picks), count = write_packet(c, m, picks, n, &w);
            bytes += w.len;
            sum = mixed(sum, hashed(w.bytes, w.len));
            if (next(&dice) % 16 == 0) {
                lost++;
                continue;
            }
            uint32_t packet;
            if (!read_packet(c, w.bytes, w.len, &packet) || packet != c->next_packet) abort();
            for (size_t p = 0; p < count; p++) {
                size_t i = picks[p].index;
                c->known[i] = m->seen[i];
                c->urgent[i] = 0;
                if (!same(&c->shows[i], &m->seen[i])) abort();
            }
            sent += count;
        }
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    printf("%" PRIu64 " sent %" PRIu64 " bytes %" PRIu64 " lost %016" PRIx64 "\n", sent, bytes, lost, sum);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
