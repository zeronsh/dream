#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { ROOM = 262144, EMITTERS = 16, RATE = 208, START = 200000 };

#define STEP 0.0166666675f
#define GRAVITY -9.8f
#define DRAG 0.6f
#define PULL 60.0f

typedef struct {
    float x, y, z, spread, lift;
    uint32_t random;
} Emitter;

typedef struct {
    size_t count;
    float *restrict x, *restrict y, *restrict z;
    float *restrict vx, *restrict vy, *restrict vz;
    float *restrict age, *restrict rate;
} Particles;

typedef struct {
    float x, y, z, size;
    uint32_t color;
} Instance;

static inline float unit(uint32_t *state) {
    uint32_t s = *state;
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    *state = s;
    return (float)(s >> 8) * 0.000000059604645f;
}

static inline float around(uint32_t *state, float width) { return (unit(state) * 2.0f - 1.0f) * width; }

static void emit(Particles *restrict p, Emitter *restrict from, size_t wanted) {
    size_t end = p->count + wanted < ROOM ? p->count + wanted : ROOM;
    uint32_t random = from->random;
    for (size_t i = p->count; i < end; i++) {
        p->x[i] = from->x + around(&random, 0.5f);
        p->y[i] = from->y;
        p->z[i] = from->z + around(&random, 0.5f);
        p->vx[i] = around(&random, from->spread);
        p->vy[i] = from->lift * (0.75f + unit(&random) * 0.5f);
        p->vz[i] = around(&random, from->spread);
        p->age[i] = 0.0f;
        p->rate[i] = 0.5f + unit(&random) * 1.0f;
    }
    from->random = random;
    p->count = end;
}

static void push(size_t n, const float *restrict x, const float *restrict y, const float *restrict z, float *restrict vx, float *restrict vy, float *restrict vz, float tx, float ty, float tz) {
    float keep = 1.0f - DRAG * STEP;
    for (size_t i = 0; i < n; i++) {
        float dx = tx - x[i], dy = ty - y[i], dz = tz - z[i];
        float square = dx * dx + dy * dy + dz * dz + 4.0f;
        float force = PULL / (square * sqrtf(square)) * STEP;
        vx[i] = (vx[i] + dx * force) * keep;
        vy[i] = (vy[i] + dy * force + GRAVITY * STEP) * keep;
        vz[i] = (vz[i] + dz * force) * keep;
    }
}

static void travel(size_t n, float *restrict x, float *restrict y, float *restrict z, const float *restrict vx, float *restrict vy, const float *restrict vz, float *restrict age, const float *restrict rate) {
    for (size_t i = 0; i < n; i++) {
        x[i] += vx[i] * STEP;
        float next = y[i] + vy[i] * STEP;
        vy[i] = next < 0.0f ? vy[i] * -0.5f : vy[i];
        y[i] = next < 0.0f ? 0.0f : next;
        z[i] += vz[i] * STEP;
        age[i] += rate[i] * STEP;
    }
}

static size_t compact(size_t n, float *restrict x, float *restrict y, float *restrict z, float *restrict vx, float *restrict vy, float *restrict vz, float *restrict age, float *restrict rate) {
    size_t kept = 0;
    for (size_t i = 0; i < n; i++) {
        x[kept] = x[i];
        y[kept] = y[i];
        z[kept] = z[i];
        vx[kept] = vx[i];
        vy[kept] = vy[i];
        vz[kept] = vz[i];
        rate[kept] = rate[i];
        bool alive = age[i] < 1.0f;
        age[kept] = age[i];
        kept += alive;
    }
    return kept;
}

static void draw(size_t n, const float *restrict x, const float *restrict y, const float *restrict z, const float *restrict age, Instance *restrict out) {
    for (size_t i = 0; i < n; i++) {
        float t = age[i];
        float left = 1.0f - t;
        float red = 255.0f * left + 60.0f * t;
        float green = 220.0f * left * left + 40.0f * t;
        float blue = 120.0f * left * left * left + 90.0f * t;
        float alpha = 255.0f * left;
        uint32_t color = (uint32_t)(int32_t)red | (uint32_t)(int32_t)green << 8 | (uint32_t)(int32_t)blue << 16 | (uint32_t)(int32_t)alpha << 24;
        out[i] = (Instance){x[i], y[i], z[i], 0.1f + t * 0.4f, color};
    }
}

static uint32_t bits(float x) {
    uint32_t b;
    memcpy(&b, &x, 4);
    return b;
}

static uint64_t mix(uint64_t sum, const float *values, size_t n) {
    for (size_t i = 0; i < n; i++) sum = sum * 31 + bits(values[i]);
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static float *floats(void) { return calloc(ROOM, sizeof(float)); }

int main(int argc, char **argv) {
    uint32_t frames = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 30;
    Particles p = {0, floats(), floats(), floats(), floats(), floats(), floats(), floats(), floats()};
    Emitter emitters[EMITTERS];
    for (uint32_t i = 0; i < EMITTERS; i++) {
        emitters[i] = (Emitter){(float)(i % 4) * 10.0f - 15.0f, 1.0f, (float)(i / 4) * 10.0f - 15.0f, 2.0f + (float)(i % 3), 8.0f + (float)(i % 5) * 2.0f, 2463534242u + i * 2654435769u};
    }
    Instance *instances = calloc(ROOM, sizeof(Instance));
    for (int i = 0; i < EMITTERS; i++) emit(&p, &emitters[i], START / EMITTERS);
    uint32_t spread = 88172645;
    for (size_t i = 0; i < p.count; i++) p.age[i] = unit(&spread);
    uint64_t drawn = 0, total = 0, worst = 0;
    for (uint32_t frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        for (int i = 0; i < EMITTERS; i++) emit(&p, &emitters[i], RATE);
        push(p.count, p.x, p.y, p.z, p.vx, p.vy, p.vz, (float)(frame % 40) - 20.0f, 12.0f, 5.0f);
        travel(p.count, p.x, p.y, p.z, p.vx, p.vy, p.vz, p.age, p.rate);
        p.count = compact(p.count, p.x, p.y, p.z, p.vx, p.vy, p.vz, p.age, p.rate);
        draw(p.count, p.x, p.y, p.z, p.age, instances);
        drawn += p.count;
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    size_t n = p.count;
    uint64_t sum = mix(mix(mix(0, p.x, n), p.y, n), p.z, n);
    sum = mix(mix(mix(sum, p.vx, n), p.vy, n), p.vz, n);
    sum = mix(mix(sum, p.age, n), p.rate, n);
    uint64_t seen = 0;
    for (size_t i = 0; i < n; i++) seen = ((seen * 31 + bits(instances[i].x)) * 31 + bits(instances[i].size)) * 31 + instances[i].color;
    printf("alive %zu drawn %llu\n", n, (unsigned long long)drawn);
    printf("%016llx %016llx\n", (unsigned long long)sum, (unsigned long long)seen);
    if (argc > 2) {
        uint64_t counted = frames > 2 ? frames - 1 : 1;
        fprintf(stderr, "frames %u mean %llu worst %llu\n", frames, (unsigned long long)(total / counted), (unsigned long long)worst);
    }
}
