#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define COUNT 50000
#define COLUMNS 1280
#define ROWS 80
#define STRIDE (COLUMNS + 2)
#define CELLS (STRIDE * (ROWS + 2))
#define MOST_PAIRS 200000
#define WIDTH 12800.0f
#define HEIGHT 800.0f

typedef struct { float left, right, bottom, top; } Bounds;
typedef struct { float at; uint32_t id; } Key;
typedef struct { uint32_t a, b; } Pair;
typedef struct { Pair *items; size_t len; } Pairs;

static float x[COUNT], y[COUNT], vx[COUNT], vy[COUNT], wide[COUNT], high[COUNT];
static uint32_t is_round[COUNT];
static Bounds bounds[COUNT], in_cells[COUNT], in_order[COUNT];
static uint32_t cell_of[COUNT], ids[COUNT], starts[CELLS + 2];
static Key keys[COUNT];

static uint64_t seed = 88172645463325252u;

static uint64_t draw(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static float between(float low, float up) {
    return low + (up - low) * ((float)(draw() >> 40) / 16777216.0f);
}

static void move_axis(float *restrict at, float *restrict speed, const float *restrict half, float end, float dt) {
    for (size_t i = 0; i < COUNT; i++) {
        float next = at[i] + speed[i] * dt;
        float low = half[i], up = end - half[i];
        int below = next < low, above = next > up;
        at[i] = below ? low : above ? up : next;
        speed[i] = below | above ? -speed[i] : speed[i];
    }
}

static void enclose(void) {
    for (size_t i = 0; i < COUNT; i++) {
        bounds[i] = (Bounds){x[i] - wide[i], x[i] + wide[i], y[i] - high[i], y[i] + high[i]};
    }
}

static int circle_meets_box(uint32_t circle, uint32_t box) {
    float dx = __builtin_fabsf(x[circle] - x[box]) - wide[box];
    float dy = __builtin_fabsf(y[circle] - y[box]) - high[box];
    dx = dx > 0.0f ? dx : 0.0f;
    dy = dy > 0.0f ? dy : 0.0f;
    return dx * dx + dy * dy <= wide[circle] * wide[circle];
}

static int shapes_meet(uint32_t a, uint32_t b) {
    if (is_round[a] && is_round[b]) {
        float dx = x[a] - x[b], dy = y[a] - y[b], reach = wide[a] + wide[b];
        return dx * dx + dy * dy <= reach * reach;
    }
    if (is_round[a]) return circle_meets_box(a, b);
    if (is_round[b]) return circle_meets_box(b, a);
    return 1;
}

static void add_pair(Pairs *pairs, uint32_t a, uint32_t b) {
    if (!shapes_meet(a, b)) return;
    if (pairs->len == MOST_PAIRS) abort();
    pairs->items[pairs->len++] = a < b ? (Pair){a, b} : (Pair){b, a};
}

static void fill_grid(void) {
    memset(starts, 0, sizeof starts);
    for (size_t i = 0; i < COUNT; i++) {
        cell_of[i] = (uint32_t)((int32_t)(y[i] * 0.1f) + 1) * STRIDE + (uint32_t)((int32_t)(x[i] * 0.1f) + 1);
    }
    for (size_t i = 0; i < COUNT; i++) starts[cell_of[i] + 2]++;
    for (size_t c = 2; c < CELLS + 2; c++) starts[c] += starts[c - 1];
    for (size_t i = 0; i < COUNT; i++) {
        uint32_t to = starts[cell_of[i] + 1]++;
        ids[to] = (uint32_t)i;
        in_cells[to] = bounds[i];
    }
}

static void compare_range(Pairs *pairs, Bounds a, uint32_t id, size_t from, size_t to) {
    for (size_t k = from; k < to; k++) {
        Bounds b = in_cells[k];
        if (a.left <= b.right && b.left <= a.right && a.bottom <= b.top && b.bottom <= a.top) add_pair(pairs, id, ids[k]);
    }
}

static void pairs_of_grid(Pairs *pairs) {
    pairs->len = 0;
    for (size_t row = 1; row <= ROWS; row++) {
        for (size_t c = row * STRIDE + 1; c <= row * STRIDE + COLUMNS; c++) {
            size_t end = starts[c + 1], beside = starts[c + 2];
            size_t above = starts[c + STRIDE - 1], above_end = starts[c + STRIDE + 2];
            for (size_t k = starts[c]; k < end; k++) {
                compare_range(pairs, in_cells[k], ids[k], k + 1, beside);
                compare_range(pairs, in_cells[k], ids[k], above, above_end);
            }
        }
    }
}

static void sort_axis(void) {
    for (size_t i = 0; i < COUNT; i++) keys[i].at = bounds[keys[i].id].left;
    for (size_t i = 1; i < COUNT; i++) {
        Key key = keys[i];
        size_t to = i;
        while (to > 0 && keys[to - 1].at > key.at) {
            keys[to] = keys[to - 1];
            to--;
        }
        keys[to] = key;
    }
}

static void pairs_of_sweep(Pairs *pairs) {
    pairs->len = 0;
    for (size_t i = 0; i < COUNT; i++) in_order[i] = bounds[keys[i].id];
    for (size_t i = 0; i < COUNT; i++) {
        Bounds a = in_order[i];
        for (size_t k = i + 1; k < COUNT && in_order[k].left <= a.right; k++) {
            Bounds b = in_order[k];
            if (a.bottom <= b.top && b.bottom <= a.top) add_pair(pairs, keys[i].id, keys[k].id);
        }
    }
}

static uint64_t digest(const Pairs *pairs) {
    uint64_t sum = 0;
    for (size_t i = 0; i < pairs->len; i++) {
        uint64_t h = ((uint64_t)pairs->items[i].a << 32 | pairs->items[i].b) * 0x9e3779b97f4a7c15u;
        sum += (h ^ h >> 29) * 0xbf58476d1ce4e5b9u;
    }
    return sum;
}

static int by_place(const void *a, const void *b) {
    const Key *p = a, *q = b;
    return p->at < q->at ? -1 : p->at > q->at ? 1 : p->id < q->id ? -1 : 1;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    long frames = argc > 1 ? atol(argv[1]) : 10;
    Pairs of_grid = {malloc(MOST_PAIRS * sizeof(Pair)), 0}, of_sweep = {malloc(MOST_PAIRS * sizeof(Pair)), 0};
    for (size_t i = 0; i < COUNT; i++) {
        is_round[i] = draw() >> 63;
        wide[i] = between(1.5f, 4.9f);
        high[i] = between(1.5f, 4.9f);
        if (is_round[i]) high[i] = wide[i];
        x[i] = between(5.0f, WIDTH - 5.0f);
        y[i] = between(5.0f, HEIGHT - 5.0f);
        vx[i] = between(-60.0f, 60.0f);
        vy[i] = between(-60.0f, 60.0f);
    }
    enclose();
    for (size_t i = 0; i < COUNT; i++) keys[i] = (Key){bounds[i].left, (uint32_t)i};
    qsort(keys, COUNT, sizeof(Key), by_place);
    uint64_t found = 0, sum = 0, total = 0, worst = 0;
    for (long frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        move_axis(x, vx, wide, WIDTH, 1.0f / 60.0f);
        move_axis(y, vy, high, HEIGHT, 1.0f / 60.0f);
        enclose();
        fill_grid();
        pairs_of_grid(&of_grid);
        sort_axis();
        pairs_of_sweep(&of_sweep);
        uint64_t one = digest(&of_grid), other = digest(&of_sweep);
        if (of_grid.len != of_sweep.len || one != other) {
            printf("frame %ld: the grid found %zu pairs, the sweep %zu\n", frame, of_grid.len, of_sweep.len);
            return 1;
        }
        found += of_grid.len;
        sum = sum * 31 + one;
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t places = 0;
    for (size_t i = 0; i < COUNT; i++) {
        uint32_t a, b;
        memcpy(&a, &x[i], 4);
        memcpy(&b, &y[i], 4);
        places = (places ^ ((uint64_t)a << 32 | b)) * 0x100000001b3u;
    }
    printf("%llu pairs %016llx places %016llx\n", (unsigned long long)found, (unsigned long long)sum, (unsigned long long)places);
    if (argc > 2) {
        long timed = frames > 1 ? frames - 1 : 1;
        fprintf(stderr, "frames %ld mean %llu worst %llu\n", frames, (unsigned long long)(total / timed), (unsigned long long)worst);
    }
}
