#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define KERNEL __attribute__((noinline))

typedef struct { float x, y, z, m; } Point;
typedef struct { double x, y, z, vx, vy, vz; } Particle;
typedef float Mat4[4][4];
typedef float Vec3[3];

typedef struct {
    size_t n, side;
    float *f1, *f2, *f3;
    double *d1, *d2, *d3;
    int32_t *i1, *i2, *i3, *sorted, *mingled;
    uint32_t *u1, *u2;
    int16_t *s1, *s2, *s3;
    uint8_t *b1, *b2, *b3, *text;
    uint64_t *w1, *w2, *w3;
    Point *points;
    Particle *particles;
    Mat4 *m1, *m2, *m3;
    Vec3 *v1, *v2;
} Data;

static uint64_t draw(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s >> 20;
}

static void *room(size_t bytes) {
    void *p = aligned_alloc(64, (bytes + 191) / 64 * 64);
    memset(p, 0, bytes);
    return p;
}

static KERNEL Data make(size_t n) {
    Data d = { .n = n, .side = 0 };
    while ((d.side + 1) * (d.side + 1) <= n) d.side++;
    d.f1 = room(n * 4); d.f2 = room(n * 4); d.f3 = room(n * 4);
    d.d1 = room(n * 8); d.d2 = room(n * 8); d.d3 = room(n * 8);
    d.i1 = room(n * 4); d.i2 = room(n * 4); d.i3 = room(n * 4); d.sorted = room(n * 4); d.mingled = room(n * 32 * 4);
    d.u1 = room(n * 4); d.u2 = room(n * 4);
    d.s1 = room(n * 2); d.s2 = room(n * 2); d.s3 = room(n * 2);
    d.b1 = room(n); d.b2 = room(n); d.b3 = room(n * 2); d.text = room(n);
    d.w1 = room(n * 8); d.w2 = room(n * 8); d.w3 = room(n * 8);
    d.points = room(n * sizeof(Point)); d.particles = room(n * sizeof(Particle));
    d.m1 = room(n / 16 * sizeof(Mat4)); d.m2 = room(n / 16 * sizeof(Mat4)); d.m3 = room(n / 16 * sizeof(Mat4));
    d.v1 = room(n / 3 * sizeof(Vec3)); d.v2 = room(n / 3 * sizeof(Vec3));
    static const char letters[] = "the quick brown fox, jumps 0123 456789\nover A LAZY Dog; {x: 1.5}";
    uint64_t s = 88172645463325252u;
    int32_t last = 0;
    for (size_t i = 0; i < n; i++) {
        d.f1[i] = (float)(draw(&s) % 1024) / 8.0f;
        d.f2[i] = (float)(draw(&s) % 1024) / 16.0f;
        d.d1[i] = (double)(draw(&s) % 1024) / 8.0;
        d.d2[i] = (double)(draw(&s) % 1024) / 16.0;
        d.i1[i] = (int32_t)(draw(&s) % 65536) - 32768;
        d.i2[i] = (int32_t)(draw(&s) % 65536) - 32768;
        last += (int32_t)(draw(&s) % 4);
        d.sorted[i] = last;
        d.u1[i] = (uint32_t)(draw(&s) % n);
        d.u2[i] = (uint32_t)draw(&s);
        d.s1[i] = (int16_t)draw(&s);
        d.s2[i] = (int16_t)draw(&s);
        d.b1[i] = (uint8_t)draw(&s);
        d.b2[i] = (uint8_t)draw(&s);
        d.text[i] = (uint8_t)letters[draw(&s) % 64];
        d.w1[i] = draw(&s) * 0x9e3779b97f4a7c15u;
        d.w2[i] = draw(&s) * 0x9e3779b97f4a7c15u;
        d.points[i] = (Point){ d.f1[i], d.f2[i], (float)i, 1.0f };
        d.particles[i] = (Particle){ d.d1[i], d.d2[i], (double)i, 1.0, 0.5, 0.25 };
    }
    last = 0;
    for (size_t i = 0; i < n * 32; i++) d.mingled[i] = last = (i == n * 16 ? 0 : last) + (int32_t)(draw(&s) % 4);
    for (size_t i = 0; i < n / 16 * 16; i++) {
        d.m1[i / 16][i / 4 % 4][i % 4] = d.f1[i];
        d.m2[i / 16][i / 4 % 4][i % 4] = d.f2[i];
    }
    for (size_t i = 0; i < n / 3 * 3; i++) d.v1[i / 3][i % 3] = d.f1[i];
    return d;
}

static KERNEL void touch(Data *d, size_t r) {
    size_t i = r % d->n;
    d->f1[i] = (float)(r % 100);
    d->d1[i] = (double)(r % 100);
    d->i1[i] = (int32_t)(r % 1000);
    d->u1[i] = (uint32_t)(r * 7 % d->n);
    d->u2[i] ^= (uint32_t)r;
    d->s1[i] = (int16_t)r;
    d->b1[i] ^= (uint8_t)r;
    d->text[i] = (uint8_t)(97 + r % 26);
    d->w1[i] ^= r;
    d->points[i].x = (float)(r % 100);
    d->m1[r % (d->n / 16)][1][2] = (float)(r % 100);
    d->v1[r % (d->n / 3)][1] = (float)(r % 100);
}

static uint64_t mix(uint64_t h, uint64_t x) { return (h ^ x) * 0x100000001b3u; }
static uint64_t bits32(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static uint64_t bits64(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }

static KERNEL uint64_t digest(Data *d) {
    uint64_t h = 0;
    for (size_t i = 0; i < d->n; i++) {
        h = mix(h, bits32(d->f3[i]));
        h = mix(h, bits64(d->d3[i]));
        h = mix(h, (uint32_t)d->i3[i]);
        h = mix(h, (uint16_t)d->s3[i]);
        h = mix(h, d->b3[i]);
        h = mix(h, d->b3[i + d->n]);
        h = mix(h, d->w3[i]);
        h = mix(h, bits32(d->points[i].x));
        h = mix(h, bits32(d->points[i].m));
        h = mix(h, bits64(d->particles[i].x));
        h = mix(h, bits64(d->particles[i].vz));
    }
    for (size_t i = 0; i < d->n / 16 * 16; i++) h = mix(h, bits32(d->m3[i / 16][i / 4 % 4][i % 4]));
    for (size_t i = 0; i < d->n / 3 * 3; i++) h = mix(h, bits32(d->v2[i / 3][i % 3]));
    return h;
}

#define VALUE(name, e) if (!strcmp(which, name)) for (size_t r = 0; r < reps; r++) { acc = mix(acc, (uint64_t)(e)); touch(&d, r); }
#define EFFECT(name, e) if (!strcmp(which, name)) for (size_t r = 0; r < reps; r++) { e; touch(&d, r); }

#define MAIN(cases) \
    int main(int argc, char **argv) { \
        if (argc < 4) return 2; \
        const char *which = argv[1]; \
        size_t reps = strtoull(argv[2], 0, 10), n = strtoull(argv[3], 0, 10); \
        Data d = make(n); \
        size_t side = d.side; \
        (void)side; \
        uint64_t acc = 0; \
        cases \
        EFFECT("none", (void)0) \
        printf("%016llx\n", (unsigned long long)mix(acc, digest(&d))); \
        return 0; \
    }
