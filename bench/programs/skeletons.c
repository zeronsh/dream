#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define SKELETONS 500
#define JOINTS 64
#define CLIPS 8
#define KEYS 32
#define VERTICES 400

typedef struct { float qx[JOINTS], qy[JOINTS], qz[JOINTS], qw[JOINTS], tx[JOINTS], ty[JOINTS], tz[JOINTS]; } Pose;
typedef struct { __m256 xy, zw; } Matrix;
typedef struct { float px, py, pz, nx, ny, nz, weights[4]; uint32_t joints[4]; } Vertex;
typedef struct { float place[4], normal[4]; } Skinned;
typedef struct { uint32_t clip; float at, speed, x, z; } Actor;

static Pose clips[CLIPS][KEYS];
static uint32_t parents[JOINTS];
static Matrix unbind[JOINTS], world[JOINTS], skins[SKELETONS][JOINTS];
static Vertex mesh[VERTICES];
static Skinned skinned[SKELETONS][VERTICES];
static Actor actors[SKELETONS];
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

static void sample(Pose *restrict out, const Pose *restrict a, const Pose *restrict b, float t) {
    for (size_t j = 0; j < JOINTS; j++) {
        float dot = a->qx[j] * b->qx[j] + a->qy[j] * b->qy[j] + a->qz[j] * b->qz[j] + a->qw[j] * b->qw[j];
        float u = dot < 0.0f ? -t : t, s = 1.0f - t;
        float x = a->qx[j] * s + b->qx[j] * u, y = a->qy[j] * s + b->qy[j] * u;
        float z = a->qz[j] * s + b->qz[j] * u, w = a->qw[j] * s + b->qw[j] * u;
        float unit = 1.0f / sqrtf(x * x + y * y + z * z + w * w);
        out->qx[j] = x * unit;
        out->qy[j] = y * unit;
        out->qz[j] = z * unit;
        out->qw[j] = w * unit;
        out->tx[j] = a->tx[j] + (b->tx[j] - a->tx[j]) * t;
        out->ty[j] = a->ty[j] + (b->ty[j] - a->ty[j]) * t;
        out->tz[j] = a->tz[j] + (b->tz[j] - a->tz[j]) * t;
    }
}

static Matrix local_matrix(const Pose *p, size_t j) {
    float x = p->qx[j], y = p->qy[j], z = p->qz[j], w = p->qw[j];
    float x2 = x + x, y2 = y + y, z2 = z + z;
    float xx = x * x2, yy = y * y2, zz = z * z2, xy = x * y2, xz = x * z2, yz = y * z2, wx = w * x2, wy = w * y2, wz = w * z2;
    return (Matrix){
        _mm256_setr_ps(1.0f - (yy + zz), xy + wz, xz - wy, 0.0f, xy - wz, 1.0f - (xx + zz), yz + wx, 0.0f),
        _mm256_setr_ps(xz + wy, yz - wx, 1.0f - (xx + yy), 0.0f, p->tx[j], p->ty[j], p->tz[j], 1.0f),
    };
}

static __m256 two_columns(Matrix a, __m256 b) {
    __m256 x = _mm256_permute2f128_ps(a.xy, a.xy, 0x00), y = _mm256_permute2f128_ps(a.xy, a.xy, 0x11);
    __m256 z = _mm256_permute2f128_ps(a.zw, a.zw, 0x00), w = _mm256_permute2f128_ps(a.zw, a.zw, 0x11);
    __m256 sum = _mm256_mul_ps(x, _mm256_permute_ps(b, 0x00));
    sum = _mm256_fmadd_ps(y, _mm256_permute_ps(b, 0x55), sum);
    sum = _mm256_fmadd_ps(z, _mm256_permute_ps(b, 0xaa), sum);
    return _mm256_fmadd_ps(w, _mm256_permute_ps(b, 0xff), sum);
}

static Matrix product(Matrix a, Matrix b) {
    return (Matrix){two_columns(a, b.xy), two_columns(a, b.zw)};
}

static void animate(size_t s, float dt) {
    Actor *actor = &actors[s];
    actor->at += actor->speed * dt;
    if (actor->at >= (float)(KEYS - 1)) actor->at -= (float)(KEYS - 1);
    size_t key = (size_t)(int32_t)actor->at;
    float t = actor->at - (float)key;
    const Pose *keys = clips[actor->clip];
    Pose pose;
    sample(&pose, &keys[key], &keys[key + 1], t);
    pose.tx[0] += actor->x;
    pose.tz[0] += actor->z;
    world[0] = local_matrix(&pose, 0);
    for (size_t j = 1; j < JOINTS; j++) world[j] = product(world[parents[j]], local_matrix(&pose, j));
    for (size_t j = 0; j < JOINTS; j++) skins[s][j] = product(world[j], unbind[j]);
}

static void skin(Skinned *restrict out, const Matrix *restrict joints) {
    for (size_t i = 0; i < VERTICES; i++) {
        const Vertex *v = &mesh[i];
        const Matrix *a = &joints[v->joints[0]], *b = &joints[v->joints[1]], *c = &joints[v->joints[2]], *d = &joints[v->joints[3]];
        __m256 wa = _mm256_set1_ps(v->weights[0]), wb = _mm256_set1_ps(v->weights[1]);
        __m256 wc = _mm256_set1_ps(v->weights[2]), wd = _mm256_set1_ps(v->weights[3]);
        __m256 xy = _mm256_mul_ps(a->xy, wa), zw = _mm256_mul_ps(a->zw, wa);
        xy = _mm256_fmadd_ps(b->xy, wb, xy);
        zw = _mm256_fmadd_ps(b->zw, wb, zw);
        xy = _mm256_fmadd_ps(c->xy, wc, xy);
        zw = _mm256_fmadd_ps(c->zw, wc, zw);
        xy = _mm256_fmadd_ps(d->xy, wd, xy);
        zw = _mm256_fmadd_ps(d->zw, wd, zw);
        __m128 x = _mm256_castps256_ps128(xy), y = _mm256_extractf128_ps(xy, 1);
        __m128 z = _mm256_castps256_ps128(zw), w = _mm256_extractf128_ps(zw, 1);
        __m128 place = _mm_fmadd_ps(x, _mm_set1_ps(v->px), w);
        place = _mm_fmadd_ps(y, _mm_set1_ps(v->py), place);
        place = _mm_fmadd_ps(z, _mm_set1_ps(v->pz), place);
        __m128 normal = _mm_mul_ps(x, _mm_set1_ps(v->nx));
        normal = _mm_fmadd_ps(y, _mm_set1_ps(v->ny), normal);
        normal = _mm_fmadd_ps(z, _mm_set1_ps(v->nz), normal);
        _mm_storeu_ps(out[i].place, place);
        _mm_storeu_ps(out[i].normal, normal);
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

static void set_up(void) {
    float bind_y[JOINTS];
    for (size_t j = 0; j < JOINTS; j++) {
        parents[j] = j == 0 ? 0 : (uint32_t)(j - 1 - draw() % (j < 3 ? j : 3));
        bind_y[j] = j == 0 ? 1.0f : bind_y[parents[j]] + 0.1f;
        unbind[j] = (Matrix){_mm256_setr_ps(1, 0, 0, 0, 0, 1, 0, 0), _mm256_setr_ps(0, 0, 1, 0, 0, -bind_y[j], 0, 1)};
    }
    for (size_t c = 0; c < CLIPS; c++) {
        for (size_t k = 0; k < KEYS; k++) {
            Pose *p = &clips[c][k];
            for (size_t j = 0; j < JOINTS; j++) {
                float x = between(-0.3f, 0.3f), y = between(-0.3f, 0.3f), z = between(-0.3f, 0.3f), w = draw() >> 63 ? 1.0f : -1.0f;
                float unit = 1.0f / sqrtf(x * x + y * y + z * z + w * w);
                p->qx[j] = x * unit;
                p->qy[j] = y * unit;
                p->qz[j] = z * unit;
                p->qw[j] = w * unit;
                p->tx[j] = between(-0.02f, 0.02f);
                p->ty[j] = j == 0 ? 1.0f : 0.1f;
                p->tz[j] = between(-0.02f, 0.02f);
            }
        }
    }
    for (size_t i = 0; i < VERTICES; i++) {
        Vertex *v = &mesh[i];
        float x = between(-1.0f, 1.0f), y = between(-1.0f, 1.0f), z = between(0.1f, 1.0f);
        float unit = 1.0f / sqrtf(x * x + y * y + z * z);
        v->nx = x * unit;
        v->ny = y * unit;
        v->nz = z * unit;
        v->px = between(-0.2f, 0.2f);
        v->py = between(0.0f, 2.0f);
        v->pz = between(-0.2f, 0.2f);
        float left = 1.0f;
        for (size_t k = 0; k < 4; k++) {
            v->joints[k] = (uint32_t)(draw() % JOINTS);
            v->weights[k] = k == 3 ? left : left * 0.5f;
            left -= v->weights[k];
        }
    }
    for (size_t s = 0; s < SKELETONS; s++) {
        actors[s].clip = (uint32_t)(draw() % CLIPS);
        actors[s].at = between(0.0f, 30.0f);
        actors[s].speed = between(20.0f, 40.0f);
        actors[s].x = between(-50.0f, 50.0f);
        actors[s].z = between(-50.0f, 50.0f);
    }
}

int main(int argc, char **argv) {
    long frames = argc > 1 ? atol(argv[1]) : 30;
    set_up();
    uint64_t total = 0, worst = 0;
    for (long frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        for (size_t s = 0; s < SKELETONS; s++) animate(s, 1.0f / 60.0f);
        for (size_t s = 0; s < SKELETONS; s++) skin(skinned[s], skins[s]);
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t sum = 0;
    float highest = 0.0f;
    for (size_t s = 0; s < SKELETONS; s++) {
        for (size_t i = 0; i < VERTICES; i++) {
            const Skinned *v = &skinned[s][i];
            sum = (sum ^ ((uint64_t)bits(v->place[0]) << 32 | bits(v->place[1]))) * 0x100000001b3u;
            sum = (sum ^ ((uint64_t)bits(v->place[2]) << 32 | bits(v->normal[0]))) * 0x100000001b3u;
            sum = (sum ^ ((uint64_t)bits(v->normal[1]) << 32 | bits(v->normal[2]))) * 0x100000001b3u;
            highest = v->place[1] > highest ? v->place[1] : highest;
        }
    }
    printf("highest %.4f vertices %016llx\n", highest, (unsigned long long)sum);
    if (argc > 2) {
        long timed = frames > 1 ? frames - 1 : 1;
        fprintf(stderr, "frames %ld mean %llu worst %llu\n", frames, (unsigned long long)(total / timed), (unsigned long long)worst);
    }
}
