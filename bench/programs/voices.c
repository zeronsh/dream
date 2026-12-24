#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { VOICES = 64, SOUNDS = 12, BLOCK = 512, BLOCKS = 8 };

typedef struct { float b0, b1, b2, a1, a2, z1, z2; } Filter;
typedef struct { int16_t *samples; size_t len; } Sound;
typedef struct {
    size_t sound;
    uint64_t at, step;
    bool smooth;
    float left, right;
    Filter filter;
} Voice;
typedef struct {
    Sound sounds[SOUNDS];
    Voice voices[VOICES];
    float dry[BLOCK], left[BLOCK], right[BLOCK];
    int16_t out[2 * BLOCK];
    uint64_t dice;
} Mixer;

static uint32_t roll(Mixer *m, uint32_t below) {
    m->dice = m->dice * 6364136223846793005u + 1442695040888963407u;
    return (uint32_t)(m->dice >> 33) % below;
}

static float part(Mixer *m) { return (float)(int32_t)roll(m, 4096) / 4096.0f; }

static void tune(Filter *f, float cutoff, float sharpness) {
    float x = 3.1415927f * cutoff;
    float k = x + x * x * x / 3.0f;
    float norm = 1.0f / (1.0f + k / sharpness + k * k);
    f->b0 = k * k * norm;
    f->b1 = 2.0f * f->b0;
    f->b2 = f->b0;
    f->a1 = 2.0f * (k * k - 1.0f) * norm;
    f->a2 = (1.0f - k / sharpness + k * k) * norm;
}

static void run(Filter *f, float *restrict xs, size_t len) {
    float b0 = f->b0, b1 = f->b1, b2 = f->b2, a1 = f->a1, a2 = f->a2, z1 = f->z1, z2 = f->z2;
    for (size_t i = 0; i < len; i++) {
        float x = xs[i];
        float y = b0 * x + z1;
        z1 = b1 * x - a1 * y + z2;
        z2 = b2 * x - a2 * y;
        xs[i] = y;
    }
    f->z1 = z1;
    f->z2 = z2;
}

static inline float part_of(uint64_t at) { return (float)(int32_t)((uint32_t)at >> 1) * 0.0000000004656612873077393f; }

static void linear(const int16_t *restrict sound, float *restrict out, size_t len, uint64_t at, uint64_t step) {
    for (size_t i = 0; i < len; i++) {
        size_t k = at >> 32;
        float t = part_of(at);
        float a = sound[k + 1], b = sound[k + 2];
        out[i] = a + t * (b - a);
        at += step;
    }
}

static void cubic(const int16_t *restrict sound, float *restrict out, size_t len, uint64_t at, uint64_t step) {
    for (size_t i = 0; i < len; i++) {
        size_t k = at >> 32;
        float t = part_of(at);
        float a = sound[k], b = sound[k + 1], c = sound[k + 2], d = sound[k + 3];
        float c1 = 0.5f * (c - a);
        float c2 = a - 2.5f * b + 2.0f * c - 0.5f * d;
        float c3 = 0.5f * (d - a) + 1.5f * (b - c);
        out[i] = ((c3 * t + c2) * t + c1) * t + b;
        at += step;
    }
}

static void add_scaled(float *restrict out, const float *restrict xs, float from, float to) {
    float step = (to - from) / (float)BLOCK;
    for (int32_t i = 0; i < BLOCK; i++) out[i] += xs[i] * (from + step * (float)i);
}

static inline float limit(float x) {
    x = x < 3.0f ? x : 3.0f;
    x = x > -3.0f ? x : -3.0f;
    return x * (27.0f + x * x) / (27.0f + 9.0f * x * x);
}

static Mixer *make(void) {
    Mixer *m = calloc(1, sizeof *m);
    m->dice = 5;
    for (size_t s = 0; s < SOUNDS; s++) {
        size_t len = roll(m, 40000) + 3000;
        int16_t *sound = malloc((len + 3) * sizeof(int16_t));
        int32_t level = 0;
        for (size_t i = 0; i < len; i++) {
            level = (level * 15 + ((int32_t)roll(m, 65536) - 32768)) / 16;
            sound[i] = (int16_t)level;
        }
        memcpy(sound + len, sound, 3 * sizeof(int16_t));
        m->sounds[s] = (Sound){sound, len};
    }
    for (size_t i = 0; i < VOICES; i++) {
        Voice *v = &m->voices[i];
        v->sound = roll(m, SOUNDS);
        v->at = (uint64_t)roll(m, 3000) << 32;
        v->step = (1ull << 31) + ((uint64_t)roll(m, 1 << 20) << 13);
        v->smooth = i % 2 == 1;
        v->filter.b0 = 1.0f;
    }
    return m;
}

static void one_block(Mixer *m) {
    memset(m->left, 0, sizeof m->left);
    memset(m->right, 0, sizeof m->right);
    for (size_t i = 0; i < VOICES; i++) {
        Voice *v = &m->voices[i];
        float volume = part(m) * 0.00002f;
        float pan = part(m);
        float cutoff = 0.01f + 0.2f * part(m);
        tune(&v->filter, cutoff, 0.7f + part(m));
        const Sound *sound = &m->sounds[v->sound];
        uint64_t end = (uint64_t)sound->len << 32;
        size_t done = 0;
        while (done < BLOCK) {
            uint64_t rest = (end - v->at + v->step - 1) / v->step;
            size_t count = rest < BLOCK - done ? rest : BLOCK - done;
            (v->smooth ? cubic : linear)(sound->samples, m->dry + done, count, v->at, v->step);
            v->at += count * v->step;
            if (v->at >= end) v->at -= end;
            done += count;
        }
        run(&v->filter, m->dry, BLOCK);
        float left = volume * sqrtf(1.0f - pan), right = volume * sqrtf(pan);
        add_scaled(m->left, m->dry, v->left, left);
        add_scaled(m->right, m->dry, v->right, right);
        v->left = left;
        v->right = right;
    }
    int16_t *restrict out = m->out;
    for (size_t i = 0; i < BLOCK; i++) {
        out[2 * i] = (int16_t)(limit(m->left[i]) * 32767.0f);
        out[2 * i + 1] = (int16_t)(limit(m->right[i]) * 32767.0f);
    }
}

static uint32_t digest(const int16_t *xs, size_t len) {
    uint32_t sum = 0;
    for (size_t i = 0; i < len; i++) sum += (uint32_t)(int32_t)xs[i] * ((uint32_t)i | 1);
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoull(argv[1], NULL, 10) : 30;
    Mixer *m = make();
    uint64_t total = 0, worst = 0, sum = 0;
    for (size_t frame = 0; frame < frames; frame++) {
        uint64_t before = now();
        for (int i = 0; i < BLOCKS; i++) {
            one_block(m);
            sum = (sum ^ digest(m->out, 2 * BLOCK)) * 0x100000001b3u;
        }
        uint64_t spent = now() - before;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    printf("%lu %d %d\n", sum, m->out[0], m->out[1023]);
    if (argc > 2) fprintf(stderr, "frames %zu mean %lu worst %lu\n", frames, total / (frames > 2 ? frames - 1 : 1), worst);
    return 0;
}
