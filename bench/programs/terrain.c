#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { SIDE = 256, CHUNK = 32, WIDE = CHUNK + 2, AIR = 0, STONE = 1, DIRT = 2, GRASS = 3 };
static const float SLOPES[12][3] = {
    {1, 1, 0}, {-1, 1, 0}, {1, -1, 0}, {-1, -1, 0}, {1, 0, 1}, {-1, 0, 1},
    {1, 0, -1}, {-1, 0, -1}, {0, 1, 1}, {0, -1, 1}, {0, 1, -1}, {0, -1, -1},
};

typedef struct {
    float *heights, *east, *up, *south;
    uint8_t order[512];
    uint8_t *blocks;
    uint64_t *quads;
    size_t count;
} Terrain;

static inline uint32_t stir(uint32_t x, uint32_t y) {
    uint32_t h = (x * 0x1f123bb5u ^ y * 0x5f356495u) * 0x27d4eb2du;
    return h ^ h >> 15;
}

static inline float slope(uint32_t h, float x, float y) {
    float u = (h & 4) == 0 ? x : y, v = (h & 4) == 0 ? y : x;
    return ((h & 1) == 0 ? u : -u) + ((h & 2) == 0 ? 2.0f * v : -2.0f * v);
}

static inline float fade(float t) { return t * t * t * (t * (t * 6.0f - 15.0f) + 10.0f); }

static inline float mixed(float a, float b, float t) { return a + t * (b - a); }

static void add_noise(float *restrict row, size_t len, float x0, float y, float scale, float strength) {
    y *= scale;
    float low = floorf(y);
    uint32_t iy = (uint32_t)(int32_t)low;
    float fy = y - low, v = fade(fy);
    for (size_t i = 0; i < len; i++) {
        float x = (x0 + (float)(int32_t)i) * scale;
        float left = floorf(x);
        uint32_t ix = (uint32_t)(int32_t)left;
        float fx = x - left, u = fade(fx);
        float a = slope(stir(ix, iy), fx, fy);
        float b = slope(stir(ix + 1, iy), fx - 1.0f, fy);
        float c = slope(stir(ix, iy + 1), fx, fy - 1.0f);
        float d = slope(stir(ix + 1, iy + 1), fx - 1.0f, fy - 1.0f);
        row[i] += strength * mixed(mixed(a, b, u), mixed(c, d, u), v);
    }
}

static inline float corner(uint8_t h, float x, float y, float z) {
    float t = 0.6f - x * x - y * y - z * z;
    if (t < 0.0f) return 0.0f;
    const float *g = SLOPES[h % 12];
    float t2 = t * t;
    return t2 * t2 * (g[0] * x + g[1] * y + g[2] * z);
}

static float simplex(const uint8_t *restrict order, float x, float y, float z) {
    const float THIRD = 0.33333334f, SIXTH = 0.16666667f;
    float s = (x + y + z) * THIRD;
    float i = floorf(x + s), j = floorf(y + s), k = floorf(z + s);
    float t = (i + j + k) * SIXTH;
    float x0 = x - (i - t), y0 = y - (j - t), z0 = z - (k - t);
    int i1 = 0, j1 = 0, k1 = 0, i2 = 0, j2 = 0, k2 = 0;
    if (x0 >= y0) {
        if (y0 >= z0) {
            i1 = 1, i2 = 1, j2 = 1;
        } else if (x0 >= z0) {
            i1 = 1, i2 = 1, k2 = 1;
        } else {
            k1 = 1, i2 = 1, k2 = 1;
        }
    } else if (y0 < z0) {
        k1 = 1, j2 = 1, k2 = 1;
    } else if (x0 < z0) {
        j1 = 1, j2 = 1, k2 = 1;
    } else {
        j1 = 1, i2 = 1, j2 = 1;
    }
    float x1 = x0 - (float)i1 + SIXTH, y1 = y0 - (float)j1 + SIXTH, z1 = z0 - (float)k1 + SIXTH;
    float x2 = x0 - (float)i2 + THIRD, y2 = y0 - (float)j2 + THIRD, z2 = z0 - (float)k2 + THIRD;
    float x3 = x0 - 0.5f, y3 = y0 - 0.5f, z3 = z0 - 0.5f;
    size_t ii = (size_t)((int32_t)i & 255), jj = (size_t)((int32_t)j & 255), kk = (size_t)((int32_t)k & 255);
#define AT(a, b, c) order[ii + (size_t)(a) + order[jj + (size_t)(b) + order[kk + (size_t)(c)]]]
    float sum = corner(AT(0, 0, 0), x0, y0, z0) + corner(AT(i1, j1, k1), x1, y1, z1) +
                corner(AT(i2, j2, k2), x2, y2, z2) + corner(AT(1, 1, 1), x3, y3, z3);
#undef AT
    return 32.0f * sum;
}

static Terrain *make(void) {
    Terrain *t = calloc(1, sizeof *t);
    t->heights = calloc(SIDE * SIDE, sizeof(float));
    t->east = calloc(SIDE * SIDE, sizeof(float));
    t->up = calloc(SIDE * SIDE, sizeof(float));
    t->south = calloc(SIDE * SIDE, sizeof(float));
    t->blocks = calloc(WIDE * WIDE * WIDE, 1);
    t->quads = malloc(CHUNK * CHUNK * CHUNK * 3 * sizeof(uint64_t));
    for (size_t i = 0; i < 256; i++) t->order[i] = (uint8_t)i;
    uint64_t state = 99;
    for (size_t i = 0; i < 255; i++) {
        state = state * 6364136223846793005u + 1442695040888963407u;
        size_t other = (state >> 33) % (256 - i);
        uint8_t held = t->order[255 - i];
        t->order[255 - i] = t->order[other];
        t->order[other] = held;
    }
    memcpy(t->order + 256, t->order, 256);
    return t;
}

static void raise_ground(Terrain *t, float x, float y) {
    memset(t->heights, 0, SIDE * SIDE * sizeof(float));
    for (size_t r = 0; r < SIDE; r++) {
        float scale = 0.0078125f, strength = 24.0f;
        for (int octave = 0; octave < 6; octave++) {
            add_noise(t->heights + r * SIDE, SIDE, x, y + (float)(int32_t)r, scale, strength);
            scale *= 2.0f;
            strength *= 0.5f;
        }
    }
}

static void light(Terrain *t) {
    for (size_t r = 1; r < SIDE - 1; r++) {
        const float *restrict row = t->heights + r * SIDE;
        float *restrict east = t->east + r * SIDE;
        float *restrict up = t->up + r * SIDE;
        float *restrict south = t->south + r * SIDE;
        for (ptrdiff_t i = 1; i < SIDE - 1; i++) {
            float dx = row[i - 1] - row[i + 1];
            float dz = row[i - SIDE] - row[i + SIDE];
            float size = 1.0f / sqrtf(dx * dx + 4.0f + dz * dz);
            east[i] = dx * size;
            up[i] = 2.0f * size;
            south[i] = dz * size;
        }
    }
}

static void carve(Terrain *t, float x, float y) {
    for (size_t bz = 0; bz < WIDE; bz++) {
        for (size_t by = 0; by < WIDE; by++) {
            float ground = t->heights[bz * SIDE + by];
            uint8_t *restrict row = t->blocks + (bz * WIDE + by) * WIDE;
            for (size_t i = 0; i < WIDE; i++) {
                float px = (float)(int32_t)i, py = (float)(int32_t)by + x, pz = (float)(int32_t)bz + y;
                float bumps = 8.0f * simplex(t->order, px * 0.05f, py * 0.05f, pz * 0.05f) +
                              4.0f * simplex(t->order, px * 0.1f, py * 0.1f, pz * 0.1f);
                float depth = ground + 16.0f - px + bumps;
                row[i] = depth <= 0.0f ? AIR : depth < 1.0f ? GRASS : depth < 4.0f ? DIRT : STONE;
            }
        }
    }
}

static void merge(Terrain *t, uint8_t *restrict mask, uint64_t place) {
    uint64_t *restrict quads = t->quads;
    size_t count = t->count;
    for (size_t b = 0; b < CHUNK; b++) {
        size_t a = 0;
        while (a < CHUNK) {
            uint8_t kind = mask[b * CHUNK + a];
            if (kind == AIR) {
                a++;
                continue;
            }
            size_t width = 1;
            while (a + width < CHUNK && mask[b * CHUNK + a + width] == kind) width++;
            size_t height = 1;
            for (; b + height < CHUNK; height++) {
                const uint8_t *row = mask + (b + height) * CHUNK + a;
                bool same = true;
                for (size_t k = 0; k < width && same; k++) same = row[k] == kind;
                if (!same) break;
            }
            for (size_t r = b; r < b + height; r++) memset(mask + r * CHUNK + a, AIR, width);
            quads[count++] = place | (uint64_t)kind << 40 | a | b << 6 | width << 12 | height << 18;
            a += width;
        }
    }
    t->count = count;
}

static void mesh(Terrain *t) {
    static const size_t STRIDES[3] = {1, WIDE, WIDE * WIDE};
    const uint8_t *restrict blocks = t->blocks;
    t->count = 0;
    uint8_t mask[CHUNK * CHUNK];
    for (size_t axis = 0; axis < 3; axis++) {
        size_t deep = STRIDES[axis], across = STRIDES[(axis + 1) % 3], down = STRIDES[(axis + 2) % 3];
        for (size_t side = 0; side < 2; side++) {
            for (size_t slice = 1; slice < CHUNK + 1; slice++) {
                for (size_t b = 0; b < CHUNK; b++) {
                    size_t start = slice * deep + across + (b + 1) * down;
                    size_t next = side == 0 ? start + deep : start - deep;
                    for (size_t a = 0; a < CHUNK; a++)
                        mask[b * CHUNK + a] = blocks[next + a * across] != AIR ? AIR : blocks[start + a * across];
                }
                merge(t, mask, (uint64_t)(axis * 2 + side) << 32 | (uint64_t)slice << 24);
            }
        }
    }
}

static void one_frame(Terrain *t, size_t number) {
    float x = (float)(int32_t)number * 7.0f - 100.0f, y = (float)(int32_t)number * 3.0f - 50.0f;
    raise_ground(t, x, y);
    light(t);
    carve(t, x, y);
    mesh(t);
}

static uint32_t digest(const float *xs, size_t len) {
    uint32_t sum = 0;
    for (size_t i = 0; i < len; i++) {
        uint32_t bits;
        memcpy(&bits, &xs[i], 4);
        sum += bits * ((uint32_t)i | 1);
    }
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoull(argv[1], NULL, 10) : 8;
    Terrain *t = make();
    uint64_t total = 0, worst = 0, count = 0, sum = 0;
    for (size_t frame = 0; frame < frames; frame++) {
        uint64_t before = now();
        one_frame(t, frame);
        count += t->count;
        for (size_t i = 0; i < t->count; i++) sum = (sum ^ t->quads[i]) * 0x100000001b3u;
        uint64_t spent = now() - before;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint32_t normals = digest(t->east, SIDE * SIDE) ^ digest(t->up, SIDE * SIDE) ^ digest(t->south, SIDE * SIDE);
    printf("%lu %lu %u %u\n", count, sum, digest(t->heights, SIDE * SIDE), normals);
    if (argc > 2) fprintf(stderr, "frames %zu mean %lu worst %lu\n", frames, total / (frames > 2 ? frames - 1 : 1), worst);
    return 0;
}
