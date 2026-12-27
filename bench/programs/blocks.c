#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { SIDE = 32, ACROSS = 8, LAYERS = 3, CHUNKS = ACROSS * ACROSS * LAYERS, WIDE = ACROSS * SIDE, TALL = LAYERS * SIDE, DIGS = 5, KINDS = 6 };

typedef struct {
    uint8_t blocks[SIDE * SIDE * SIDE];
    uint64_t *faces;
    size_t count, room;
    bool is_stale;
} chunk;

typedef struct {
    uint64_t solid[3][34 * 34];
    uint32_t rows[SIDE * KINDS][SIDE];
    uint32_t used[KINDS];
} columns;

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 24;
}

static size_t chunk_at(size_t x, size_t y, size_t z) { return (y / SIDE * ACROSS + z / SIDE) * ACROSS + x / SIDE; }
static size_t block_at(size_t x, size_t y, size_t z) { return (y % SIDE * SIDE + z % SIDE) * SIDE + x % SIDE; }
static bool inside(int x, int y, int z) { return x >= 0 && y >= 0 && z >= 0 && x < WIDE && y < TALL && z < WIDE; }

static uint8_t get(const chunk *w, int x, int y, int z) {
    return inside(x, y, z) ? w[chunk_at(x, y, z)].blocks[block_at(x, y, z)] : 0;
}

static void set(chunk *w, int x, int y, int z, uint8_t kind) {
    static const int BESIDE[6][3] = {{1, 0, 0}, {-1, 0, 0}, {0, 1, 0}, {0, -1, 0}, {0, 0, 1}, {0, 0, -1}};
    if (!inside(x, y, z)) return;
    chunk *c = &w[chunk_at(x, y, z)];
    size_t at = block_at(x, y, z);
    if (c->blocks[at] == kind) return;
    c->blocks[at] = kind;
    c->is_stale = true;
    for (int k = 0; k < 6; k++) {
        int p = x + BESIDE[k][0], q = y + BESIDE[k][1], r = z + BESIDE[k][2];
        if (inside(p, q, r)) w[chunk_at(p, q, r)].is_stale = true;
    }
}

static void gather(const chunk *w, size_t at, columns *c) {
    int left = at % ACROSS * SIDE, back = at / ACROSS % ACROSS * SIDE, low = at / (ACROSS * ACROSS) * SIDE;
    memset(c->solid, 0, sizeof c->solid);
    const uint8_t *blocks = w[at].blocks;
    for (int y = 0; y < SIDE; y++)
        for (int z = 0; z < SIDE; z++)
            for (int x = 0; x < SIDE; x++) {
                uint64_t full = blocks[(y * SIDE + z) * SIDE + x] != 0;
                c->solid[0][(y + 1) * 34 + z + 1] |= full << (x + 1);
                c->solid[1][(z + 1) * 34 + x + 1] |= full << (y + 1);
                c->solid[2][(y + 1) * 34 + x + 1] |= full << (z + 1);
            }
#define FULL(x, y, z) ((uint64_t)(get(w, left + (x), low + (y), back + (z)) != 0))
    for (int a = 0; a < SIDE; a++)
        for (int b = 0; b < SIDE; b++) {
            size_t k = (a + 1) * 34 + b + 1;
            c->solid[0][k] |= FULL(-1, a, b) | FULL(32, a, b) << 33;
            c->solid[1][k] |= FULL(b, -1, a) | FULL(b, 32, a) << 33;
            c->solid[2][k] |= FULL(b, a, -1) | FULL(b, a, 32) << 33;
        }
}

static size_t kind_at(const uint8_t *blocks, int axis, size_t a, size_t b, size_t depth) {
    size_t at = axis == 0 ? (a * SIDE + b) * SIDE + depth : axis == 1 ? (depth * SIDE + a) * SIDE + b : (a * SIDE + depth) * SIDE + b;
    return blocks[at & 32767];
}

static void push(chunk *c, uint64_t face) {
    if (c->count == c->room) {
        c->room = c->room ? c->room * 2 : 64;
        c->faces = realloc(c->faces, c->room * sizeof *c->faces);
    }
    c->faces[c->count++] = face;
}

static void mesh(chunk *it, columns *c) {
    it->count = 0;
    for (int side = 0; side < 6; side++) {
        int axis = side / 2;
        memset(c->used, 0, sizeof c->used);
        for (size_t a = 0; a < SIDE; a++)
            for (size_t b = 0; b < SIDE; b++) {
                uint64_t solid = c->solid[axis][(a + 1) * 34 + b + 1];
                uint64_t seen = side % 2 == 0 ? solid & ~(solid << 1) : solid & ~(solid >> 1);
                for (uint32_t bits = seen >> 1; bits; bits &= bits - 1) {
                    size_t depth = __builtin_ctz(bits), kind = kind_at(it->blocks, axis, a, b, depth);
                    c->rows[kind * SIDE + depth][a] |= 1u << b;
                    c->used[kind] |= 1u << depth;
                }
            }
        for (size_t kind = 1; kind < KINDS; kind++)
            for (uint32_t layers = c->used[kind]; layers; layers &= layers - 1) {
                size_t depth = __builtin_ctz(layers);
                uint32_t *rows = c->rows[kind * SIDE + depth];
                for (size_t a = 0; a < SIDE; a++) {
                    uint32_t row = rows[a];
                    while (row) {
                        uint32_t from = __builtin_ctz(row), rest = ~(row >> from), wide = rest ? __builtin_ctz(rest) : 32;
                        uint32_t mask = (wide >= 32 ? UINT32_MAX : (1u << wide) - 1) << from;
                        row &= ~mask;
                        size_t high = 1;
                        while (a + high < SIDE && (rows[a + high] & mask) == mask) rows[a + high++] &= ~mask;
                        push(it, from | (uint64_t)a << 6 | (uint64_t)depth << 12 | (uint64_t)wide << 18 | (uint64_t)high << 24 | (uint64_t)side << 30 | (uint64_t)kind << 33);
                    }
                    rows[a] = 0;
                }
            }
    }
    it->is_stale = false;
}

static uint64_t mixed(uint64_t sum, uint64_t value) { return ((sum ^ value) * 0x9e3779b97f4a7c15u) ^ sum >> 29; }

static size_t wave(size_t v, size_t period, size_t high) {
    size_t at = v % (2 * period);
    return (at < period ? at : 2 * period - at) * high / period;
}
static size_t height(size_t x, size_t z) {
    return 20 + wave(x, 37, 14) + wave(z, 53, 18) + wave(x + z, 23, 7) + wave(x + 3 * z, 71, 9);
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 40;
    chunk *w = calloc(CHUNKS, sizeof *w);
    for (size_t at = 0; at < CHUNKS; at++) {
        size_t left = at % ACROSS * SIDE, back = at / ACROSS % ACROSS * SIDE, low = at / (ACROSS * ACROSS) * SIDE;
        w[at].is_stale = true;
        for (size_t z = 0; z < SIDE; z++)
            for (size_t x = 0; x < SIDE; x++) {
                size_t top = height(left + x, back + z);
                for (size_t y = 0; y < SIDE; y++) {
                    size_t h = low + y;
                    if (h >= top) continue;
                    w[at].blocks[(y * SIDE + z) * SIDE + x] = h + 1 == top ? 3 : h + 4 > top ? 2 : (((left + x) / 5 + (back + z) / 7 + h / 3) & 15) == 0 ? 4 : 1;
                }
            }
    }
    uint64_t dice = 9, sum = 0, meshed = 0, faces = 0, spent = 0, worst = 0, counted = 0;
    columns *c = calloc(1, sizeof *c);
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        for (int d = 0; d < DIGS; d++) {
            uint64_t r = next(&dice);
            int x = r % WIDE, z = (r >> 8) % WIDE, y = (int)height(x, z) - (int)(r >> 16 & 7);
            int reach = 3 + (int)(r >> 20 & 3);
            uint8_t kind = (r >> 24 & 3) == 0 ? 5 : 0;
            for (int dy = -reach; dy <= reach; dy++)
                for (int dz = -reach; dz <= reach; dz++)
                    for (int dx = -reach; dx <= reach; dx++)
                        if (dx * dx + dy * dy + dz * dz <= reach * reach) set(w, x + dx, y + dy, z + dz, kind);
        }
        for (size_t at = 0; at < CHUNKS; at++)
            if (w[at].is_stale) {
                gather(w, at, c);
                mesh(&w[at], c);
                meshed++;
                for (size_t k = 0; k < w[at].count; k++) sum = mixed(sum, w[at].faces[k]);
                faces += w[at].count;
            }
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    printf("%" PRIu64 " chunks %" PRIu64 " faces %016" PRIx64 "\n", meshed, faces, sum);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
