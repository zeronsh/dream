#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { SIDE = 256, CELLS = SIDE * SIDE, GOALS = 4, UNITS = 12000, WALL = 255, RING = 64, NOWHERE = 8 };
#define FAR UINT32_MAX

static const struct {
    int dx, dy;
    uint32_t step;
} BESIDE[8] = {{1, 0, 2}, {-1, 0, 2}, {0, 1, 2}, {0, -1, 2}, {1, 1, 3}, {-1, 1, 3}, {1, -1, 3}, {-1, -1, 3}};

typedef struct {
    uint32_t at, *far;
    uint8_t *way;
} goal;
typedef struct {
    float x, y, vx, vy;
    uint32_t goal;
} unit;
typedef struct {
    uint32_t *at;
    size_t len, room;
} list;

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 24;
}

static void push(list *l, uint32_t v) {
    if (l->len == l->room) {
        l->room = l->room ? l->room * 2 : 16;
        l->at = realloc(l->at, l->room * sizeof *l->at);
    }
    l->at[l->len++] = v;
}

static void spread(const uint8_t *cost, goal *g, list *ring) {
    memset(g->far, 0xff, CELLS * sizeof *g->far);
    g->far[g->at] = 0;
    push(&ring[0], g->at);
    size_t waiting = 1;
    for (uint32_t now = 0; waiting; now++) {
        list *slot = &ring[now % RING];
        for (size_t k = 0; k < slot->len; k++) {
            size_t at = slot->at[k];
            if (g->far[at] != now) continue;
            int x = at % SIDE, y = at / SIDE;
            for (int b = 0; b < 8; b++) {
                int p = x + BESIDE[b].dx, r = y + BESIDE[b].dy;
                if (p < 0 || r < 0 || p >= SIDE || r >= SIDE) continue;
                size_t to = r * SIDE + p;
                if (cost[to] == WALL) continue;
                if (BESIDE[b].step == 3 && (cost[y * SIDE + p] == WALL || cost[r * SIDE + x] == WALL)) continue;
                uint32_t reached = now + BESIDE[b].step * cost[to];
                if (reached < g->far[to]) {
                    g->far[to] = reached;
                    push(&ring[reached % RING], to);
                    waiting++;
                }
            }
        }
        waiting -= slot->len;
        slot->len = 0;
    }
}

static void point(const uint8_t *cost, goal *g) {
    for (int y = 0; y < SIDE; y++)
        for (int x = 0; x < SIDE; x++) {
            size_t at = y * SIDE + x;
            uint32_t best = g->far[at];
            uint8_t way = NOWHERE;
            if (cost[at] != WALL && best != 0)
                for (int b = 0; b < 8; b++) {
                    int p = x + BESIDE[b].dx, r = y + BESIDE[b].dy;
                    if (p < 0 || r < 0 || p >= SIDE || r >= SIDE) continue;
                    if (BESIDE[b].step == 3 && (cost[y * SIDE + p] == WALL || cost[r * SIDE + x] == WALL)) continue;
                    uint32_t far = g->far[r * SIDE + p];
                    if (far < best) best = far, way = b;
                }
            g->way[at] = way;
        }
}

static float clamp(float v, float low, float high) { return v < low ? low : v > high ? high : v; }

static uint64_t walk(unit *units, const goal *goals, const uint8_t *cost, uint64_t *dice) {
#define SLOPE 0.70710677f
    static const float WAYS[9][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}, {SLOPE, SLOPE}, {-SLOPE, SLOPE}, {SLOPE, -SLOPE}, {-SLOPE, -SLOPE}, {0, 0}};
    uint64_t arrived = 0;
    for (size_t k = 0; k < UNITS; k++) {
        unit *u = &units[k];
        size_t at = (size_t)u->y * SIDE + (size_t)u->x;
        uint8_t way = goals[u->goal].way[at];
        if (way == NOWHERE) {
            arrived++;
            u->goal = (u->goal + 1) % GOALS;
            if (cost[at] == WALL) {
                uint64_t r = next(dice);
                u->x = (float)(r % SIDE) + 0.5f;
                u->y = (float)((r >> 8) % SIDE) + 0.5f;
            }
            continue;
        }
        float wx = WAYS[way][0], wy = WAYS[way][1], pace = 1.5f / (float)cost[at];
        u->vx = u->vx * 0.5f + wx * pace * 0.5f;
        u->vy = u->vy * 0.5f + wy * pace * 0.5f;
        float x = clamp(u->x + u->vx, 0, 255.9f), y = clamp(u->y + u->vy, 0, 255.9f);
        if (cost[(size_t)y * SIDE + (size_t)x] == WALL) {
            u->x = (float)(int)u->x + 0.5f + wx;
            u->y = (float)(int)u->y + 0.5f + wy;
            u->vx = u->vy = 0;
        } else {
            u->x = x;
            u->y = y;
        }
    }
    return arrived;
}

static uint64_t mixed(uint64_t sum, uint64_t value) { return ((sum ^ value) * 0x9e3779b97f4a7c15u) ^ sum >> 29; }

static size_t free_cell(const uint8_t *cost, uint64_t *dice) {
    for (;;) {
        size_t at = next(dice) % CELLS;
        if (cost[at] != WALL) return at;
    }
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 60;
    static const uint8_t SOME[8] = {1, 1, 1, 1, 2, 2, 3, 8};
    uint64_t dice = 3;
    uint8_t *cost = malloc(CELLS);
    for (size_t k = 0; k < CELLS; k++) cost[k] = SOME[next(&dice) & 7];
    for (int w = 0; w < 500; w++) {
        uint64_t r = next(&dice);
        size_t x = r & 255, y = r >> 8 & 255, longest = 4 + (r >> 16 & 31);
        for (size_t k = 0; k < longest; k++) {
            size_t p = x + k > 255 ? 255 : x + k, q = y + k > 255 ? 255 : y + k;
            cost[(r >> 24 & 1) == 0 ? y * SIDE + p : q * SIDE + x] = WALL;
        }
    }
    goal goals[GOALS];
    for (int g = 0; g < GOALS; g++) {
        goals[g] = (goal){free_cell(cost, &dice), malloc(CELLS * sizeof(uint32_t)), malloc(CELLS)};
        memset(goals[g].far, 0xff, CELLS * sizeof(uint32_t));
        memset(goals[g].way, NOWHERE, CELLS);
    }
    unit *units = malloc(UNITS * sizeof *units);
    for (size_t k = 0; k < UNITS; k++) {
        size_t at = free_cell(cost, &dice);
        units[k] = (unit){(float)(at % SIDE) + 0.5f, (float)(at / SIDE) + 0.5f, 0, 0, k % GOALS};
    }
    list ring[RING] = {0};
    uint64_t sum = 0, arrived = 0, spent = 0, worst = 0, counted = 0;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        for (int k = 0; k < 12; k++) {
            size_t at = next(&dice) % CELLS;
            cost[at] = cost[at] == WALL ? 1 : WALL;
        }
        size_t g = f % GOALS;
        if (f / GOALS % 4 == 3 || cost[goals[g].at] == WALL) goals[g].at = free_cell(cost, &dice);
        for (size_t k = g / 2 * 2; k < g / 2 * 2 + 2; k++) {
            spread(cost, &goals[k], ring);
            point(cost, &goals[k]);
        }
        arrived += walk(units, goals, cost, &dice);
        for (size_t k = 0; k < 64; k++) {
            const unit *u = &units[(f * 64 + k) % UNITS];
            sum = mixed(sum, (uint64_t)(u->x * 4096.0f) << 32 | (uint64_t)(u->y * 4096.0f));
        }
        sum = mixed(sum, goals[g].far[next(&dice) % CELLS]);
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    printf("%" PRIu64 " arrived %016" PRIx64 "\n", arrived, sum);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
