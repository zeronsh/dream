#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define COUNT 20000
#define SIDE 80
#define STRIDE (SIDE + 2)
#define CELLS (STRIDE * STRIDE)
#define LANES 8
#define WORLD 320.0f
#define EDGE 319.9f
#define SIGHT 4.0f
#define SPACE 1.5f
#define BODY 0.8f
#define AHEAD 1.5f

typedef struct { float x[COUNT + LANES], y[COUNT + LANES], vx[COUNT + LANES], vy[COUNT + LANES], gx[COUNT], gy[COUNT], pace[COUNT]; } Agents;

static Agents one, other;
static uint32_t cell_of[COUNT], starts[CELLS + 2];
static float ax[COUNT], ay[COUNT];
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

static void fill_grid(const Agents *restrict from, Agents *restrict to) {
    memset(starts, 0, sizeof starts);
    for (size_t i = 0; i < COUNT; i++) {
        cell_of[i] = (uint32_t)((int32_t)(from->y[i] * 0.25f) + 1) * STRIDE + (uint32_t)((int32_t)(from->x[i] * 0.25f) + 1);
    }
    for (size_t i = 0; i < COUNT; i++) starts[cell_of[i] + 2]++;
    for (size_t c = 2; c < CELLS + 2; c++) starts[c] += starts[c - 1];
    for (size_t i = 0; i < COUNT; i++) {
        uint32_t k = starts[cell_of[i] + 1]++;
        to->x[k] = from->x[i];
        to->y[k] = from->y[i];
        to->vx[k] = from->vx[i];
        to->vy[k] = from->vy[i];
        to->gx[k] = from->gx[i];
        to->gy[k] = from->gy[i];
        to->pace[k] = from->pace[i];
    }
}

static float sum(__m256 v) {
    __m128 half = _mm_add_ps(_mm256_castps256_ps128(v), _mm256_extractf128_ps(v, 1));
    __m128 pair = _mm_add_ps(half, _mm_movehl_ps(half, half));
    return _mm_cvtss_f32(_mm_add_ss(pair, _mm_movehdup_ps(pair)));
}

static void steer(const Agents *restrict a, size_t i, size_t cell) {
    const __m256 zero = _mm256_setzero_ps(), sight = _mm256_set1_ps(SIGHT * SIGHT), space = _mm256_set1_ps(SPACE * SPACE);
    const __m256 touch = _mm256_set1_ps(BODY * BODY), ahead = _mm256_set1_ps(AHEAD), little = _mm256_set1_ps(0.01f);
    const __m256i steps = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
    float px = a->x[i], py = a->y[i], vx = a->vx[i], vy = a->vy[i];
    __m256 x = _mm256_set1_ps(px), y = _mm256_set1_ps(py), u = _mm256_set1_ps(vx), v = _mm256_set1_ps(vy);
    __m256 apart_x = zero, apart_y = zero, along_x = zero, along_y = zero, seen = zero, avoid_x = zero, avoid_y = zero;
    for (size_t row = cell - STRIDE; row <= cell + STRIDE; row += STRIDE) {
        size_t end = starts[row + 2];
        for (size_t k = starts[row - 1]; k < end; k += LANES) {
            __m256 live = _mm256_castsi256_ps(_mm256_cmpgt_epi32(_mm256_set1_epi32((int)(end - k)), steps));
            __m256 dx = _mm256_sub_ps(_mm256_loadu_ps(a->x + k), x), dy = _mm256_sub_ps(_mm256_loadu_ps(a->y + k), y);
            __m256 du = _mm256_sub_ps(_mm256_loadu_ps(a->vx + k), u), dv = _mm256_sub_ps(_mm256_loadu_ps(a->vy + k), v);
            __m256 d2 = _mm256_add_ps(_mm256_mul_ps(dx, dx), _mm256_mul_ps(dy, dy));
            __m256 near = _mm256_and_ps(live, _mm256_and_ps(_mm256_cmp_ps(d2, sight, _CMP_LT_OQ), _mm256_cmp_ps(d2, zero, _CMP_GT_OQ)));
            __m256 close = _mm256_and_ps(near, _mm256_cmp_ps(d2, space, _CMP_LT_OQ));
            __m256 repel = _mm256_and_ps(close, _mm256_div_ps(_mm256_sub_ps(space, d2), _mm256_add_ps(d2, little)));
            apart_x = _mm256_add_ps(apart_x, _mm256_mul_ps(dx, repel));
            apart_y = _mm256_add_ps(apart_y, _mm256_mul_ps(dy, repel));
            along_x = _mm256_add_ps(along_x, _mm256_and_ps(near, du));
            along_y = _mm256_add_ps(along_y, _mm256_and_ps(near, dv));
            seen = _mm256_add_ps(seen, _mm256_and_ps(near, _mm256_set1_ps(1.0f)));
            __m256 closing = _mm256_sub_ps(zero, _mm256_add_ps(_mm256_mul_ps(dx, du), _mm256_mul_ps(dy, dv)));
            __m256 speed2 = _mm256_add_ps(_mm256_mul_ps(du, du), _mm256_mul_ps(dv, dv));
            __m256 when = _mm256_min_ps(_mm256_div_ps(closing, _mm256_add_ps(speed2, little)), ahead);
            __m256 cx = _mm256_add_ps(dx, _mm256_mul_ps(du, when)), cy = _mm256_add_ps(dy, _mm256_mul_ps(dv, when));
            __m256 c2 = _mm256_add_ps(_mm256_mul_ps(cx, cx), _mm256_mul_ps(cy, cy));
            __m256 hits = _mm256_and_ps(near, _mm256_and_ps(_mm256_cmp_ps(closing, zero, _CMP_GT_OQ), _mm256_cmp_ps(c2, touch, _CMP_LT_OQ)));
            __m256 urge = _mm256_and_ps(hits, _mm256_sub_ps(ahead, when));
            avoid_x = _mm256_add_ps(avoid_x, _mm256_mul_ps(cx, urge));
            avoid_y = _mm256_add_ps(avoid_y, _mm256_mul_ps(cy, urge));
        }
    }
    float gx = a->gx[i] - px, gy = a->gy[i] - py;
    float want = a->pace[i] / sqrtf(gx * gx + gy * gy + 0.01f);
    float share = 0.8f / (sum(seen) + 1.0f);
    ax[i] = (gx * want - vx) * 2.0f + sum(along_x) * share - sum(apart_x) * 3.0f - sum(avoid_x) * 4.0f;
    ay[i] = (gy * want - vy) * 2.0f + sum(along_y) * share - sum(apart_y) * 3.0f - sum(avoid_y) * 4.0f;
}

static void steer_all(const Agents *a) {
    for (size_t row = 1; row <= SIDE; row++) {
        for (size_t c = row * STRIDE + 1; c <= row * STRIDE + SIDE; c++) {
            for (size_t i = starts[c]; i < starts[c + 1]; i++) steer(a, i, c);
        }
    }
}

static float within(float v, float low, float up) {
    v = v > low ? v : low;
    return v < up ? v : up;
}

static void advance(Agents *restrict a, float dt) {
    for (size_t i = 0; i < COUNT; i++) {
        float vx = a->vx[i] + ax[i] * dt, vy = a->vy[i] + ay[i] * dt;
        float speed = sqrtf(vx * vx + vy * vy), most = a->pace[i] * 1.5f;
        float scale = speed > most ? most / speed : 1.0f;
        vx = vx * scale;
        vy = vy * scale;
        float x = within(a->x[i] + vx * dt, 0.0f, EDGE), y = within(a->y[i] + vy * dt, 0.0f, EDGE);
        a->vx[i] = vx;
        a->vy[i] = vy;
        a->x[i] = x;
        a->y[i] = y;
        float dx = a->gx[i] - x, dy = a->gy[i] - y;
        int there = dx * dx + dy * dy < 9.0f;
        a->gx[i] = there ? WORLD - a->gx[i] : a->gx[i];
        a->gy[i] = there ? WORLD - a->gy[i] : a->gy[i];
    }
}

static uint32_t bits(float x) {
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    long frames = argc > 1 ? atol(argv[1]) : 60;
    Agents *a = &one, *b = &other;
    for (size_t i = 0; i < COUNT; i++) {
        a->x[i] = between(1.0f, WORLD - 1.0f);
        a->y[i] = between(1.0f, WORLD - 1.0f);
        a->gx[i] = between(5.0f, WORLD - 5.0f);
        a->gy[i] = between(5.0f, WORLD - 5.0f);
        a->pace[i] = between(2.0f, 5.0f);
    }
    uint64_t total = 0, worst = 0;
    for (long frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        fill_grid(a, b);
        Agents *last = a;
        a = b;
        b = last;
        steer_all(a);
        advance(a, 1.0f / 30.0f);
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t sum = 0;
    double moving = 0.0;
    for (size_t i = 0; i < COUNT; i++) {
        sum = (sum ^ ((uint64_t)bits(a->x[i]) << 32 | bits(a->y[i]))) * 0x100000001b3u;
        sum = (sum ^ ((uint64_t)bits(a->vx[i]) << 32 | bits(a->vy[i]))) * 0x100000001b3u;
        moving += (double)(a->vx[i] * a->vx[i] + a->vy[i] * a->vy[i]);
    }
    printf("energy %.3f places %016llx\n", moving / COUNT, (unsigned long long)sum);
    if (argc > 2) {
        long timed = frames > 1 ? frames - 1 : 1;
        fprintf(stderr, "frames %ld mean %llu worst %llu\n", frames, (unsigned long long)(total / timed), (unsigned long long)worst);
    }
}
