#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { OBJECTS = 100000, LAYERS = 8 };

#define WORLD 400.0f
#define FAR 500.0f
#define TURN_COS 0.99955003f
#define TURN_SIN 0.0299955f

typedef struct {
    float x, y, z, away;
} Plane;

typedef struct {
    float x, z, ahead_x, ahead_z;
} Camera;

typedef struct {
    uint16_t material, mesh;
} Look;

typedef struct {
    float cells[12];
} Matrix;

typedef struct {
    uint64_t key;
    uint32_t object;
} Item;

typedef struct {
    uint16_t material, mesh;
    uint32_t first, count;
} Batch;

static struct {
    float x[OBJECTS], y[OBJECTS], z[OBJECTS], radius[OBJECTS], wide[OBJECTS], high[OBJECTS], deep[OBJECTS];
} bounds;
static Look looks[OBJECTS];
static Matrix world[OBJECTS], instances[OBJECTS];
static uint8_t inside[OBJECTS];
static uint32_t visible[OBJECTS];
static Item items[OBJECTS], spare[OBJECTS];
static Batch batches[OBJECTS];
static uint32_t counts[8][256];
static uint64_t random_state = 88172645463325252u;

static inline uint32_t next_random(void) {
    uint64_t s = random_state;
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    random_state = s;
    return s >> 32;
}

static inline uint32_t below(uint32_t limit) { return (uint64_t)next_random() * limit >> 32; }

static inline float unit(void) { return (float)(next_random() >> 8) * 0.000000059604645f; }

static inline Plane through(Camera c, float x, float y, float z, float push) {
    return (Plane){x, y, z, push - (x * c.x + z * c.z)};
}

static void frustum(Camera c, Plane planes[6]) {
    float fx = c.ahead_x, fz = c.ahead_z, rx = -fz, rz = fx;
    float cosine = 0.8f, sine = 0.6f;
    planes[0] = through(c, fx, 0.0f, fz, -0.5f);
    planes[1] = through(c, -fx, 0.0f, -fz, FAR);
    planes[2] = through(c, fx * sine + rx * cosine, 0.0f, fz * sine + rz * cosine, 0.0f);
    planes[3] = through(c, fx * sine - rx * cosine, 0.0f, fz * sine - rz * cosine, 0.0f);
    planes[4] = through(c, fx * sine, cosine, fz * sine, 0.0f);
    planes[5] = through(c, fx * sine, -cosine, fz * sine, 0.0f);
}

static void cull_spheres(const Plane planes[restrict 6]) {
    for (int i = 0; i < OBJECTS; i++) {
        bool seen = true;
        for (int k = 0; k < 6; k++) {
            const Plane *p = &planes[k];
            seen &= p->x * bounds.x[i] + p->y * bounds.y[i] + p->z * bounds.z[i] + p->away > -bounds.radius[i];
        }
        inside[i] = seen;
    }
}

static uint32_t gather(void) {
    uint32_t count = 0;
    for (uint32_t i = 0; i < OBJECTS; i++) {
        visible[count] = i;
        count += inside[i];
    }
    return count;
}

static uint32_t cull_boxes(const Plane planes[restrict 6], uint32_t candidates) {
    uint32_t count = 0;
    for (uint32_t at = 0; at < candidates; at++) {
        uint32_t i = visible[at];
        float x = bounds.x[i], y = bounds.y[i], z = bounds.z[i];
        float wide = bounds.wide[i], high = bounds.high[i], deep = bounds.deep[i];
        bool seen = true;
        for (int k = 0; k < 6; k++) {
            const Plane *p = &planes[k];
            float reach = fabsf(p->x) * wide + fabsf(p->y) * high + fabsf(p->z) * deep;
            seen &= p->x * x + p->y * y + p->z * z + p->away > -reach;
        }
        visible[count] = i;
        count += seen;
    }
    return count;
}

static void make_keys(Camera c, uint32_t count) {
    for (uint32_t at = 0; at < count; at++) {
        uint32_t i = visible[at];
        float ahead = (bounds.x[i] - c.x) * c.ahead_x + (bounds.z[i] - c.z) * c.ahead_z;
        float near = ahead > 0.0f ? ahead : 0.0f;
        uint64_t depth = (uint32_t)(int32_t)(near * (16777215.0f / (FAR * 2.0f)));
        Look look = looks[i];
        uint32_t layer = look.material % LAYERS;
        uint64_t state = (uint64_t)look.material << 12 | look.mesh;
        uint64_t key = layer == LAYERS - 1 ? 1ull << 63 | (0xffffff - depth) << 24 | state : (uint64_t)layer << 60 | state << 24 | depth;
        items[at] = (Item){key, i};
    }
}

static void scatter(const Item *restrict from, Item *restrict to, uint32_t n, uint32_t shift, uint32_t *restrict places) {
    for (uint32_t i = 0; i < n; i++) to[places[from[i].key >> shift & 255]++] = from[i];
}

static const Item *radix_sort(uint32_t n) {
    memset(counts, 0, sizeof counts);
    for (uint32_t i = 0; i < n; i++) {
        uint64_t key = items[i].key;
        for (int digit = 0; digit < 8; digit++) counts[digit][key >> (digit * 8) & 255]++;
    }
    Item *from = items, *to = spare;
    for (uint32_t digit = 0; digit < 8; digit++) {
        uint32_t *count = counts[digit];
        if (n == 0 || count[items[0].key >> (digit * 8) & 255] == n) continue;
        uint32_t sum = 0;
        for (int i = 0; i < 256; i++) {
            uint32_t here = count[i];
            count[i] = sum;
            sum += here;
        }
        scatter(from, to, n, digit * 8, count);
        Item *swap = from;
        from = to;
        to = swap;
    }
    return from;
}

static uint32_t merge(const Item *restrict sorted, uint32_t n) {
    uint32_t done = 0;
    Batch last = {0, 0, 0, 0};
    for (uint32_t at = 0; at < n; at++) {
        uint32_t i = sorted[at].object;
        Look look = looks[i];
        if (last.count == 0 || look.material != last.material || look.mesh != last.mesh) {
            if (last.count > 0) batches[done++] = last;
            last = (Batch){look.material, look.mesh, at, 0};
        }
        last.count++;
        instances[at] = world[i];
    }
    if (last.count > 0) batches[done++] = last;
    return done;
}

static Camera turned(Camera c) {
    float x = c.ahead_x * TURN_COS - c.ahead_z * TURN_SIN;
    float z = c.ahead_x * TURN_SIN + c.ahead_z * TURN_COS;
    float length = sqrtf(x * x + z * z);
    return (Camera){c.x + x * 0.2f, c.z + z * 0.2f, x / length, z / length};
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    uint32_t frames = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 40;
    for (int i = 0; i < OBJECTS; i++) {
        float x = (unit() * 2.0f - 1.0f) * WORLD;
        float z = (unit() * 2.0f - 1.0f) * WORLD;
        float y = (unit() * 2.0f - 1.0f) * 40.0f;
        float wide = 0.2f + unit() * 3.0f;
        float high = 0.2f + unit() * 3.0f;
        float deep = 0.2f + unit() * 3.0f;
        bounds.x[i] = x;
        bounds.y[i] = y;
        bounds.z[i] = z;
        bounds.radius[i] = sqrtf(wide * wide + high * high + deep * deep);
        bounds.wide[i] = wide;
        bounds.high[i] = high;
        bounds.deep[i] = deep;
        uint32_t material = below(48);
        looks[i] = (Look){(uint16_t)material, (uint16_t)(material * 4 + below(4))};
        world[i] = (Matrix){{wide, 0, 0, x, 0, high, 0, y, 0, 0, deep, z}};
    }
    Camera camera = {0.0f, 0.0f, 0.6f, 0.8f};
    uint64_t drawn = 0, near = 0, calls = 0, sum = 0, total = 0, worst = 0;
    uint32_t batch_count = 0;
    for (uint32_t frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        camera = turned(camera);
        Plane planes[6];
        frustum(camera, planes);
        cull_spheres(planes);
        uint32_t candidates = gather();
        uint32_t count = cull_boxes(planes, candidates);
        make_keys(camera, count);
        const Item *sorted = radix_sort(count);
        batch_count = merge(sorted, count);
        near += candidates;
        drawn += count;
        calls += batch_count;
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
        if (count > 0) {
            uint32_t bits;
            memcpy(&bits, &instances[count / 3].cells[3], 4);
            sum = ((sum * 31 + sorted[count / 2].key) * 31 + sorted[count - 1].object) * 31 + bits;
        }
    }
    uint64_t batched = 0;
    for (uint32_t i = 0; i < batch_count; i++) batched = (((batched * 31 + batches[i].material) * 31 + batches[i].mesh) * 31 + batches[i].first) * 31 + batches[i].count;
    printf("near %llu drawn %llu calls %llu\n", (unsigned long long)near, (unsigned long long)drawn, (unsigned long long)calls);
    printf("%016llx %016llx\n", (unsigned long long)sum, (unsigned long long)batched);
    if (argc > 2) {
        uint64_t counted = frames > 2 ? frames - 1 : 1;
        fprintf(stderr, "frames %u mean %llu worst %llu\n", frames, (unsigned long long)(total / counted), (unsigned long long)worst);
    }
}
