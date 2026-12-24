#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { SIDE = 1024, CELLS = SIDE * SIDE, AGENTS = 64, REACH = 56, LIMIT = 6000 };
static const int32_t STEPS[8] = {1, -1, 1024, -1024, 1025, 1023, -1023, -1025};
static const uint32_t LENGTHS[8] = {10, 10, 10, 10, 14, 14, 14, 14};

typedef struct { uint64_t *keys; size_t len; } Heap;
typedef struct { uint32_t spent, mark; } Place;
typedef struct { uint32_t at, goal; } Agent;
typedef struct {
    uint8_t *costs;
    Place *places;
    uint8_t *came;
    Heap open;
    uint32_t *path;
    Agent agents[AGENTS];
    uint64_t dice;
    uint32_t generation;
    uint64_t opened, walked, spent, lost;
} World;

static size_t roll(World *w, size_t below) {
    w->dice = w->dice * 6364136223846793005u + 1442695040888963407u;
    return (w->dice >> 33) % below;
}

static inline void push(Heap *h, uint64_t key) {
    uint64_t *keys = h->keys;
    size_t i = h->len++;
    while (i > 0) {
        size_t up = (i - 1) / 2;
        if (keys[up] <= key) break;
        keys[i] = keys[up];
        i = up;
    }
    keys[i] = key;
}

static inline bool pop(Heap *h, uint64_t *out) {
    uint64_t *keys = h->keys;
    if (h->len == 0) return false;
    uint64_t last = keys[--h->len];
    size_t len = h->len;
    if (len == 0) {
        *out = last;
        return true;
    }
    *out = keys[0];
    size_t i = 0;
    for (;;) {
        size_t child = 2 * i + 1;
        if (child >= len) break;
        if (child + 1 < len && keys[child + 1] < keys[child]) child++;
        if (keys[child] >= last) break;
        keys[i] = keys[child];
        i = child;
    }
    keys[i] = last;
    return true;
}

static inline uint32_t apart(uint32_t a, uint32_t b) { return a > b ? a - b : b - a; }

static inline uint32_t far_from(uint32_t at, uint32_t goal) {
    uint32_t dx = apart(at % SIDE, goal % SIDE), dy = apart(at / SIDE, goal / SIDE);
    return 10 * (dx > dy ? dx : dy) + 4 * (dx < dy ? dx : dy);
}

static uint32_t free_near(World *w, size_t x, size_t y, size_t reach) {
    for (;;) {
        size_t nx = x + roll(w, 2 * reach);
        size_t ny = y + roll(w, 2 * reach);
        if (nx < reach || ny < reach) continue;
        size_t cx = nx - reach, cy = ny - reach;
        if (cx < SIDE && cy < SIDE && w->costs[cy * SIDE + cx] != 0) return (uint32_t)(cy * SIDE + cx);
    }
}

static World *make(void) {
    World *w = calloc(1, sizeof *w);
    w->costs = calloc(CELLS, 1);
    w->places = calloc(CELLS, sizeof(Place));
    w->came = calloc(CELLS, 1);
    w->open.keys = malloc((1 << 18) * sizeof(uint64_t));
    w->path = malloc((1 << 16) * sizeof(uint32_t));
    w->dice = 17;
    uint8_t *coarse = malloc(CELLS / 64);
    for (size_t i = 0; i < CELLS / 64; i++) coarse[i] = (uint8_t)(roll(w, 4) + 1);
    for (size_t y = 1; y < SIDE - 1; y++)
        for (size_t x = 1; x < SIDE - 1; x++) w->costs[y * SIDE + x] = coarse[y / 8 * (SIDE / 8) + x / 8];
    free(coarse);
    for (int i = 0; i < 9000; i++) {
        size_t step = roll(w, 2) == 0 ? 1 : SIDE;
        size_t at = roll(w, CELLS);
        size_t length = roll(w, 36) + 4;
        for (size_t k = 0; k < length; k++) {
            if (at < CELLS) w->costs[at] = 0;
            at += step;
        }
    }
    for (size_t i = 0; i < AGENTS; i++) {
        uint32_t at = free_near(w, SIDE / 2, SIDE / 2, SIDE / 2 - 1);
        w->agents[i] = (Agent){at, at};
    }
    return w;
}

static bool search(World *w, uint32_t start, uint32_t goal) {
    w->generation += 2;
    uint32_t seen = w->generation, done = seen + 1;
    const uint8_t *restrict costs = w->costs;
    Place *restrict places = w->places;
    uint8_t *restrict came = w->came;
    Heap open = {w->open.keys, 0};
    places[start] = (Place){0, seen};
    push(&open, (uint64_t)far_from(start, goal) << 32 | start);
    size_t count = 0;
    uint64_t key;
    while (pop(&open, &key)) {
        uint32_t at = (uint32_t)key;
        if (at == goal) {
            w->opened += count;
            return true;
        }
        Place *place = &places[at];
        if (place->mark == done) continue;
        place->mark = done;
        if (++count > LIMIT) break;
        uint32_t spent = place->spent;
        for (size_t way = 0; way < 8; way++) {
            uint32_t next = at + (uint32_t)STEPS[way];
            uint8_t cost = costs[next];
            if (cost == 0) continue;
            Place *there = &places[next];
            if (there->mark == done) continue;
            uint32_t through = spent + cost * LENGTHS[way];
            if (there->mark == seen && there->spent <= through) continue;
            there->spent = through;
            there->mark = seen;
            came[next] = (uint8_t)way;
            push(&open, (uint64_t)(through + far_from(next, goal)) << 32 | next);
        }
    }
    w->opened += count;
    return false;
}

static void one_frame(World *w) {
    for (size_t i = 0; i < AGENTS; i++) {
        uint32_t at = w->agents[i].at, goal = w->agents[i].goal;
        if (at == goal) goal = free_near(w, at % SIDE, at / SIDE, REACH);
        if (search(w, at, goal)) {
            w->spent += w->places[goal].spent;
            size_t len = 0;
            for (uint32_t back = goal; back != at; back -= (uint32_t)STEPS[w->came[back]]) w->path[len++] = back;
            w->walked += len;
            at = len > 6 ? w->path[len - 6] : goal;
        } else {
            w->lost++;
            goal = at;
        }
        w->agents[i] = (Agent){at, goal};
    }
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoull(argv[1], NULL, 10) : 12;
    World *w = make();
    uint64_t total = 0, worst = 0;
    for (size_t frame = 0; frame < frames; frame++) {
        uint64_t before = now();
        one_frame(w);
        uint64_t spent = now() - before;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    printf("%lu %lu %lu %lu\n", w->opened, w->walked, w->spent, w->lost);
    if (argc > 2) fprintf(stderr, "frames %zu mean %lu worst %lu\n", frames, total / (frames > 2 ? frames - 1 : 1), worst);
    return 0;
}
