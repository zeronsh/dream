#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { UNITS = 60000, TURRETS = 10000, SHOTS = 60000, SLOTS = UNITS + TURRETS + SHOTS };
enum { UNIT, TURRET, SHOT };

#define WORLD 1000.0f
#define STEP 0.0166666675f
#define PULL 0.5f
#define DRAG 0.995f
#define FULL 100.0f
#define HEALING 0.05f
#define DAMAGE 40.0f
#define SPEED 240.0f
#define LIFE 0.5f

typedef struct {
    uint32_t slot, generation;
} Handle;

typedef struct {
    uint32_t generation, at;
} Place;

static Place places[SLOTS];
static uint32_t free_slots[SLOTS];
static uint32_t free_count;

static struct {
    uint32_t count;
    float x[UNITS], y[UNITS], vx[UNITS], vy[UNITS], health[UNITS], timer[UNITS];
    Handle target[UNITS], me[UNITS];
} units;

static struct {
    uint32_t count;
    float x[TURRETS], y[TURRETS], health[TURRETS], timer[TURRETS];
    Handle target[TURRETS], me[TURRETS];
} turrets;

static struct {
    uint32_t count;
    float x[SHOTS], y[SHOTS], vx[SHOTS], vy[SHOTS], life[SHOTS];
    Handle target[SHOTS], me[SHOTS];
} shots;

static Handle dead[SHOTS];
static uint32_t dead_count;
static uint64_t random_state = 88172645463325252u;
static uint64_t spawned, removed, hits;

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

static inline Handle create(uint32_t kind, uint32_t row) {
    if (free_count == 0) abort();
    uint32_t slot = free_slots[--free_count];
    places[slot].at = row << 2 | kind;
    return (Handle){slot, places[slot].generation};
}

static inline void destroy(Handle h) {
    places[h.slot].generation++;
    free_slots[free_count++] = h.slot;
}

static inline void move_to(Handle h, uint32_t kind, uint32_t row) { places[h.slot].at = row << 2 | kind; }

static inline bool find(Handle h, uint32_t *at) {
    Place p = places[h.slot];
    *at = p.at;
    return p.generation == h.generation;
}

static inline bool position(Handle h, float *x, float *y) {
    uint32_t at;
    if (!find(h, &at)) return false;
    uint32_t row = at >> 2;
    if ((at & 3) == UNIT) {
        *x = units.x[row];
        *y = units.y[row];
    } else {
        *x = turrets.x[row];
        *y = turrets.y[row];
    }
    return true;
}

static void add_unit(void) {
    uint32_t i = units.count;
    Handle me = create(UNIT, i);
    units.x[i] = unit() * WORLD;
    units.y[i] = unit() * WORLD;
    units.vx[i] = unit() * 40.0f - 20.0f;
    units.vy[i] = unit() * 40.0f - 20.0f;
    units.health[i] = FULL;
    units.timer[i] = unit();
    units.target[i] = (Handle){me.slot, me.generation - 1};
    units.me[i] = me;
    units.count++;
    spawned++;
}

static void add_turret(void) {
    uint32_t i = turrets.count;
    Handle me = create(TURRET, i);
    turrets.x[i] = unit() * WORLD;
    turrets.y[i] = unit() * WORLD;
    turrets.health[i] = FULL;
    turrets.timer[i] = unit();
    turrets.target[i] = (Handle){me.slot, me.generation - 1};
    turrets.me[i] = me;
    turrets.count++;
    spawned++;
}

static inline void add_shot(float x, float y, Handle target) {
    uint32_t i = shots.count;
    if (i == SHOTS) return;
    shots.me[i] = create(SHOT, i);
    shots.x[i] = x;
    shots.y[i] = y;
    shots.vx[i] = 0.0f;
    shots.vy[i] = 0.0f;
    shots.life[i] = LIFE;
    shots.target[i] = target;
    shots.count++;
    spawned++;
}

static inline Handle any_target(void) {
    uint32_t pick = below(units.count + turrets.count);
    return pick < units.count ? units.me[pick] : turrets.me[pick - units.count];
}

static void steer(void) {
    uint32_t n = units.count;
    for (uint32_t i = 0; i < n; i++) {
        float x, y;
        if (position(units.target[i], &x, &y)) {
            float dx = x - units.x[i];
            float dy = y - units.y[i];
            float pull = PULL / sqrtf(dx * dx + dy * dy + 1.0f);
            units.vx[i] = (units.vx[i] + dx * pull) * DRAG;
            units.vy[i] = (units.vy[i] + dy * pull) * DRAG;
        } else {
            units.target[i] = any_target();
        }
    }
}

static void travel(float *restrict place, float *restrict speed, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        float next = place[i] + speed[i] * STEP;
        bool outside = next < 0.0f || next > WORLD;
        place[i] = outside ? place[i] : next;
        speed[i] = outside ? -speed[i] : speed[i];
    }
}

static void advance(float *restrict place, const float *restrict speed, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) place[i] += speed[i] * STEP;
}

static void heal(float *health, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) health[i] = health[i] + HEALING < FULL ? health[i] + HEALING : FULL;
}

static void units_fire(void) {
    uint32_t n = units.count;
    for (uint32_t i = 0; i < n; i++) {
        units.timer[i] -= STEP;
        if (units.timer[i] <= 0.0f) {
            units.timer[i] += 0.5f + unit();
            add_shot(units.x[i], units.y[i], units.target[i]);
        }
    }
}

static void turrets_fire(void) {
    uint32_t n = turrets.count;
    for (uint32_t i = 0; i < n; i++) {
        turrets.timer[i] -= STEP;
        if (turrets.timer[i] <= 0.0f) {
            turrets.timer[i] += 1.0f + unit();
            turrets.target[i] = any_target();
            add_shot(turrets.x[i], turrets.y[i], turrets.target[i]);
        }
    }
}

static void hurt(Handle target) {
    uint32_t at;
    if (!find(target, &at)) return;
    uint32_t row = at >> 2;
    float *health = (at & 3) == UNIT ? &units.health[row] : &turrets.health[row];
    float before = *health;
    *health -= DAMAGE;
    if (before > 0.0f && *health <= 0.0f) dead[dead_count++] = target;
}

static void guide(void) {
    uint32_t n = shots.count;
    for (uint32_t i = 0; i < n; i++) {
        float x, y;
        if (!position(shots.target[i], &x, &y)) continue;
        float dx = x - shots.x[i];
        float dy = y - shots.y[i];
        float square = dx * dx + dy * dy;
        float speed = SPEED / sqrtf(square + 0.01f);
        shots.vx[i] = dx * speed;
        shots.vy[i] = dy * speed;
        if (square < 25.0f) {
            shots.life[i] = 0.0f;
            hits++;
            hurt(shots.target[i]);
        }
    }
}

static void end_shots(void) {
    uint32_t i = 0;
    while (i < shots.count) {
        if (shots.life[i] > 0.0f) {
            i++;
            continue;
        }
        Handle me = shots.me[i];
        uint32_t last = --shots.count;
        shots.x[i] = shots.x[last];
        shots.y[i] = shots.y[last];
        shots.vx[i] = shots.vx[last];
        shots.vy[i] = shots.vy[last];
        shots.life[i] = shots.life[last];
        shots.target[i] = shots.target[last];
        shots.me[i] = shots.me[last];
        if (i < last) move_to(shots.me[i], SHOT, i);
        destroy(me);
        removed++;
    }
}

static void bury(void) {
    while (dead_count > 0) {
        Handle handle = dead[--dead_count];
        uint32_t at;
        if (!find(handle, &at)) continue;
        uint32_t row = at >> 2;
        if ((at & 3) == UNIT) {
            uint32_t last = --units.count;
            units.x[row] = units.x[last];
            units.y[row] = units.y[last];
            units.vx[row] = units.vx[last];
            units.vy[row] = units.vy[last];
            units.health[row] = units.health[last];
            units.timer[row] = units.timer[last];
            units.target[row] = units.target[last];
            units.me[row] = units.me[last];
            if (row < last) move_to(units.me[row], UNIT, row);
            destroy(handle);
            add_unit();
        } else {
            uint32_t last = --turrets.count;
            turrets.x[row] = turrets.x[last];
            turrets.y[row] = turrets.y[last];
            turrets.health[row] = turrets.health[last];
            turrets.timer[row] = turrets.timer[last];
            turrets.target[row] = turrets.target[last];
            turrets.me[row] = turrets.me[last];
            if (row < last) move_to(turrets.me[row], TURRET, row);
            destroy(handle);
            add_turret();
        }
        removed++;
    }
}

static void run_frame(void) {
    steer();
    travel(units.x, units.vx, units.count);
    travel(units.y, units.vy, units.count);
    heal(units.health, units.count);
    heal(turrets.health, turrets.count);
    units_fire();
    turrets_fire();
    guide();
    advance(shots.x, shots.vx, shots.count);
    advance(shots.y, shots.vy, shots.count);
    for (uint32_t i = 0; i < shots.count; i++) shots.life[i] -= STEP;
    end_shots();
    bury();
}

static uint64_t mix(uint64_t sum, const float *values, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        uint32_t bits;
        memcpy(&bits, &values[i], 4);
        sum = sum * 31 + bits;
    }
    return sum;
}

static uint64_t mix_handles(uint64_t sum, const Handle *values, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) sum = (sum * 31 + values[i].slot) * 31 + values[i].generation;
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    uint32_t frames = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 60;
    for (uint32_t i = 0; i < SLOTS; i++) free_slots[i] = SLOTS - 1 - i;
    free_count = SLOTS;
    for (int i = 0; i < UNITS; i++) add_unit();
    for (int i = 0; i < TURRETS; i++) add_turret();
    uint64_t total = 0, worst = 0;
    for (uint32_t frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        run_frame();
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint32_t u = units.count, t = turrets.count, s = shots.count;
    uint64_t sum = mix(mix(mix(0, units.x, u), units.y, u), units.vx, u);
    sum = mix(mix(mix(sum, units.vy, u), units.health, u), units.timer, u);
    sum = mix(mix(sum, turrets.health, t), turrets.timer, t);
    sum = mix(mix(mix(sum, shots.x, s), shots.y, s), shots.life, s);
    uint64_t handles = mix_handles(mix_handles(mix_handles(0, units.target, u), units.me, u), shots.me, s);
    printf("alive %u %u %u\n", u, t, s);
    printf("spawned %llu removed %llu hits %llu\n", (unsigned long long)spawned, (unsigned long long)removed, (unsigned long long)hits);
    printf("%016llx %016llx\n", (unsigned long long)sum, (unsigned long long)handles);
    if (argc > 2) {
        uint64_t counted = frames > 2 ? frames - 1 : 1;
        fprintf(stderr, "frames %u mean %llu worst %llu\n", frames, (unsigned long long)(total / counted), (unsigned long long)worst);
    }
}
