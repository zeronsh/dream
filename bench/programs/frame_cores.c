#define _GNU_SOURCE
#include <limits.h>
#include <linux/futex.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

enum { AGENTS = 1 << 17, CHUNK = 512, CHUNKS = AGENTS / CHUNK, SIDE = 256, CELLS = SIDE * SIDE, SPINS = 2000 };
#define EDGE 255.99f
#define FINE 4096.0f

typedef struct {
    float x[CHUNK], y[CHUNK], vx[CHUNK], vy[CHUNK];
    uint32_t cell[CHUNK], list[CHUNK];
    size_t seen, out;
} Chunk;

typedef struct {
    float left, right, low, high;
} Camera;

static Chunk *chunks;
static atomic_uint *counts;
static uint32_t *starts, *drawn;
static float *grid_x, *grid_y;
static size_t count;
static Camera camera;

static struct {
    void (*work)(size_t);
    _Alignas(128) atomic_uint round;
    _Alignas(128) atomic_uint next;
    _Alignas(128) atomic_uint busy;
    int others;
} pool;

static void wait_for(atomic_uint *place, unsigned old) {
    for (int i = 0; i < SPINS; i++) {
        if (atomic_load_explicit(place, memory_order_acquire) != old) return;
        __builtin_ia32_pause();
    }
    while (atomic_load_explicit(place, memory_order_acquire) == old) syscall(SYS_futex, place, FUTEX_WAIT_PRIVATE, old, NULL, NULL, 0);
}

static void take_part(void) {
    unsigned k;
    while ((k = atomic_fetch_add_explicit(&pool.next, 1, memory_order_relaxed)) < CHUNKS) pool.work(k);
}

static void *help(void *unused) {
    (void)unused;
    for (unsigned round = 0;; round++) {
        wait_for(&pool.round, round);
        take_part();
        if (atomic_fetch_sub_explicit(&pool.busy, 1, memory_order_acq_rel) == 1) syscall(SYS_futex, &pool.busy, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
    }
    return NULL;
}

static void start_pool(void) {
    cpu_set_t set;
    sched_getaffinity(0, sizeof set, &set);
    pool.others = CPU_COUNT(&set) - 1;
    for (int i = 0; i < pool.others; i++) {
        pthread_t t;
        pthread_create(&t, NULL, help, NULL);
    }
}

static void everywhere(void (*work)(size_t)) {
    pool.work = work;
    atomic_store_explicit(&pool.next, 0, memory_order_relaxed);
    atomic_store_explicit(&pool.busy, (unsigned)pool.others, memory_order_relaxed);
    atomic_fetch_add_explicit(&pool.round, 1, memory_order_release);
    if (pool.others) syscall(SYS_futex, &pool.round, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
    take_part();
    unsigned left;
    while ((left = atomic_load_explicit(&pool.busy, memory_order_acquire)) != 0) wait_for(&pool.busy, left);
}

static float next(uint32_t *seed) {
    *seed = *seed * 1664525u + 1013904223u;
    return (float)(*seed >> 8) / 16777216.0f;
}

static void setup(void) {
    uint32_t seed = 12345;
    chunks = aligned_alloc(64, CHUNKS * sizeof(Chunk) + 63 & ~63ul);
    memset(chunks, 0, CHUNKS * sizeof(Chunk));
    counts = calloc(CELLS, 4);
    starts = calloc(CELLS + 1, 4);
    drawn = calloc(AGENTS, 4);
    grid_x = calloc(AGENTS, 4);
    grid_y = calloc(AGENTS, 4);
    for (int k = 0; k < CHUNKS; k++)
        for (int i = 0; i < CHUNK; i++) {
            chunks[k].x[i] = next(&seed) * EDGE;
            chunks[k].y[i] = next(&seed) * EDGE;
            chunks[k].vx[i] = next(&seed) * 2.0f - 1.0f;
            chunks[k].vy[i] = next(&seed) * 2.0f - 1.0f;
        }
}

static void count_cells(size_t k) {
    Chunk *c = &chunks[k];
    for (int i = 0; i < CHUNK; i++) c->cell[i] = (uint32_t)((int)c->y[i] * SIDE + (int)c->x[i]);
    for (int i = 0; i < CHUNK; i++) atomic_fetch_add_explicit(&counts[c->cell[i]], 1, memory_order_relaxed);
}

static void lay_out(void) {
    uint32_t sum = 0;
    uint32_t *plain = (uint32_t *)counts;
    for (int cell = 0; cell < CELLS; cell++) {
        uint32_t n = plain[cell];
        starts[cell] = sum;
        plain[cell] = sum;
        sum += n;
    }
    starts[CELLS] = sum;
}

static void scatter(size_t k) {
    const Chunk *c = &chunks[k];
    for (int i = 0; i < CHUNK; i++) {
        uint32_t slot = atomic_fetch_add_explicit(&counts[c->cell[i]], 1, memory_order_relaxed);
        grid_x[slot] = c->x[i];
        grid_y[slot] = c->y[i];
    }
}

static inline void push_from(float x, float y, int cell, float *px, float *py) {
    int row = cell / SIDE, column = cell % SIDE;
    int left = column > 0 ? column - 1 : 0, right = column + 1 < SIDE ? column + 1 : SIDE - 1;
    int low = row > 0 ? row - 1 : 0, high = row + 1 < SIDE ? row + 1 : SIDE - 1;
    int fx = 0, fy = 0;
    for (int r = low; r <= high; r++) {
        uint32_t to = starts[r * SIDE + right + 1];
        for (uint32_t slot = starts[r * SIDE + left]; slot < to; slot++) {
            float dx = x - grid_x[slot], dy = y - grid_y[slot];
            float d2 = dx * dx + dy * dy;
            if (d2 < 1.0f) {
                float w = (1.0f - d2) * FINE;
                fx += (int)(dx * w);
                fy += (int)(dy * w);
            }
        }
    }
    *px = (float)fx / FINE;
    *py = (float)fy / FINE;
}

static inline float held(float v) {
    v = v > 0.0f ? v : 0.0f;
    return v < EDGE ? v : EDGE;
}

static void think(size_t k) {
    Chunk *c = &chunks[k];
    Camera cam = camera;
    float dt = 0.016f;
    size_t seen = 0;
    for (int i = 0; i < CHUNK; i++) {
        float x = c->x[i], y = c->y[i], fx, fy;
        push_from(x, y, (int)c->cell[i], &fx, &fy);
        float vx = c->vx[i] * 0.99f + (fx * 8.0f + (128.0f - x) * 0.01f) * dt;
        float vy = c->vy[i] * 0.99f + (fy * 8.0f + (128.0f - y) * 0.01f) * dt;
        float nx = held(x + vx * dt), ny = held(y + vy * dt);
        c->vx[i] = vx;
        c->vy[i] = vy;
        c->x[i] = nx;
        c->y[i] = ny;
        if (nx > cam.left && nx < cam.right && ny > cam.low && ny < cam.high) c->list[seen++] = (uint32_t)(k * CHUNK + i);
    }
    c->seen = seen;
}

static void draw(size_t k) { memcpy(drawn + chunks[k].out, chunks[k].list, chunks[k].seen * 4); }

static void frame(size_t number) {
    memset(counts, 0, CELLS * 4);
    everywhere(count_cells);
    lay_out();
    everywhere(scatter);
    float at = (float)(number % 100);
    camera = (Camera){at, at + 160.0f, 50.0f, 140.0f};
    everywhere(think);
    size_t out = 0;
    for (int k = 0; k < CHUNKS; k++) {
        chunks[k].out = out;
        out += chunks[k].seen;
    }
    count = out;
    everywhere(draw);
}

static uint32_t bits(float v) {
    uint32_t b;
    memcpy(&b, &v, 4);
    return b;
}

static int64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ll + t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 10;
    setup();
    start_pool();
    int64_t total = 0, worst = 0;
    for (size_t number = 0; number < frames; number++) {
        int64_t start = now();
        frame(number);
        int64_t spent = now() - start;
        if (number > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t sum = 0;
    for (int k = 0; k < CHUNKS; k++)
        for (int i = 0; i < CHUNK; i++) {
            sum = sum * 31 + bits(chunks[k].x[i]);
            sum = sum * 31 + bits(chunks[k].y[i]);
        }
    for (size_t k = 0; k < count; k++) sum = sum * 31 + drawn[k];
    printf("%zu drawn\n%016lx\n", count, sum);
    if (argc > 2) fprintf(stderr, "frames %zu mean %ld worst %ld\n", frames, total / (frames > 1 ? (int64_t)frames - 1 : 1), worst);
}
