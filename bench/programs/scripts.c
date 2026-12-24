#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { AGENTS = 50000, MOST = AGENTS * 4 };

#define STEP 0.0166666675f

typedef struct {
    float x, y;
} Spot;

typedef enum { IDLE, PATROL, CHASE, ATTACK, FLEE, STUNNED, TALK, DEAD } Kind;

typedef struct {
    Kind kind;
    union {
        struct { float until; } idle, stunned, dead;
        struct { Spot to; uint32_t legs; } patrol;
        struct { uint32_t target; float patience; } chase;
        struct { uint32_t target; float ready; uint32_t swings; } attack;
        struct { uint32_t from; float until; } flee;
        struct { uint32_t with, line; float until; } talk;
    };
} State;

typedef enum { HIT, HELP, GREET, REPLY, BYE } What;

typedef struct {
    uint32_t to;
    What what;
    uint32_t from;
    union {
        float damage;
        uint32_t foe, line;
    };
} Message;

typedef struct {
    State state;
    float health;
    uint32_t random;
} Mind;

typedef struct {
    Message *items;
    uint32_t count;
} Post;

static Spot spots[AGENTS];
static Mind minds[AGENTS];
static Message first_post[MOST], second_post[MOST];
static Post inbox = {first_post, 0}, outbox = {second_post, 0};
static uint64_t sent, deaths, lines;

static inline uint32_t next(uint32_t *state) {
    uint32_t s = *state;
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return *state = s;
}

static inline float unit(uint32_t *state) { return (float)(next(state) >> 8) * 0.000000059604645f; }

static inline uint32_t neighbour(uint32_t i, uint32_t *random) {
    uint32_t other = i / 64 * 64 + (next(random) >> 20 & 63);
    return other < AGENTS - 1 ? other : AGENTS - 1;
}

static inline Spot wander(uint32_t i, uint32_t *random) {
    float x = (float)(i / 64 % 32) * 40.0f + unit(random) * 30.0f;
    float y = (float)(i / 64 / 32) * 40.0f + unit(random) * 30.0f;
    return (Spot){x, y};
}

static inline float walk(Spot *spot, Spot to, float speed) {
    float dx = to.x - spot->x, dy = to.y - spot->y;
    float far = sqrtf(dx * dx + dy * dy + 0.0001f);
    float step = speed * STEP / far;
    spot->x += dx * step;
    spot->y += dy * step;
    return far;
}

static inline void send(uint32_t to, What what, uint32_t from, uint32_t more) {
    if (outbox.count < MOST) outbox.items[outbox.count++] = (Message){.to = to, .what = what, .from = from, .line = more};
}

static inline void send_hit(uint32_t to, uint32_t from, float damage) {
    if (outbox.count < MOST) outbox.items[outbox.count++] = (Message){.to = to, .what = HIT, .from = from, .damage = damage};
}

static inline State idle(float until) { return (State){.kind = IDLE, .idle = {until}}; }
static inline State patrol(Spot to, uint32_t legs) { return (State){.kind = PATROL, .patrol = {to, legs}}; }
static inline State chase(uint32_t target, float patience) { return (State){.kind = CHASE, .chase = {target, patience}}; }
static inline State attack(uint32_t target, float ready, uint32_t swings) { return (State){.kind = ATTACK, .attack = {target, ready, swings}}; }
static inline State talk(uint32_t with, uint32_t line, float until) { return (State){.kind = TALK, .talk = {with, line, until}}; }

static State decide(uint32_t i, uint32_t *random, float now) {
    uint32_t dice = next(random) >> 24;
    if (dice < 100) return patrol(wander(i, random), 1 + (dice & 3));
    if (dice < 200) return chase(neighbour(i, random), 2.0f);
    return idle(now + 0.2f + unit(random));
}

static void think(float now) {
    for (uint32_t i = 0; i < AGENTS; i++) {
        Mind *mind = &minds[i];
        State *s = &mind->state;
        switch (s->kind) {
        case IDLE:
            if (now >= s->idle.until) {
                if (next(&mind->random) >> 30 == 0) {
                    uint32_t with = neighbour(i, &mind->random);
                    send(with, GREET, i, 0);
                    *s = talk(with, 0, now + 1.0f);
                } else {
                    *s = decide(i, &mind->random, now);
                }
            }
            break;
        case PATROL:
            if (walk(&spots[i], s->patrol.to, 6.0f) < 0.5f) {
                if (s->patrol.legs > 1) {
                    s->patrol.to = wander(i, &mind->random);
                    s->patrol.legs--;
                } else {
                    *s = idle(now + 0.5f);
                }
            }
            break;
        case CHASE: {
            uint32_t target = s->chase.target;
            float far = walk(&spots[i], spots[target], 10.0f);
            if (far < 1.5f) *s = attack(target, now + 0.1f, 3);
            else if (s->chase.patience <= 0.0f) *s = idle(now + 0.3f);
            else s->chase.patience -= STEP;
            break;
        }
        case ATTACK:
            if (now >= s->attack.ready) {
                uint32_t target = s->attack.target;
                Spot to = spots[target], at = spots[i];
                float dx = to.x - at.x, dy = to.y - at.y;
                if (dx * dx + dy * dy > 9.0f) {
                    *s = chase(target, 1.0f);
                } else {
                    send_hit(target, i, 5.0f + unit(&mind->random) * 20.0f);
                    if (s->attack.swings > 1) {
                        s->attack.ready = now + 0.25f;
                        s->attack.swings--;
                    } else {
                        *s = idle(now + 0.4f);
                    }
                }
            }
            break;
        case FLEE: {
            Spot foe = spots[s->flee.from], at = spots[i];
            walk(&spots[i], (Spot){at.x * 2.0f - foe.x, at.y * 2.0f - foe.y}, 9.0f);
            if (now >= s->flee.until) {
                mind->health = mind->health + 30.0f < 100.0f ? mind->health + 30.0f : 100.0f;
                *s = patrol(wander(i, &mind->random), 1);
            }
            break;
        }
        case STUNNED:
            if (now >= s->stunned.until) *s = decide(i, &mind->random, now);
            break;
        case TALK:
            if (now >= s->talk.until) {
                lines++;
                if (s->talk.line < 3) {
                    send(s->talk.with, REPLY, i, s->talk.line);
                    s->talk.line++;
                    s->talk.until = now + 0.3f;
                } else {
                    send(s->talk.with, BYE, 0, 0);
                    *s = decide(i, &mind->random, now);
                }
            }
            break;
        case DEAD:
            if (now >= s->dead.until) {
                spots[i] = wander(i, &mind->random);
                mind->health = 100.0f;
                *s = idle(now + 0.1f);
            }
            break;
        }
    }
}

static void deliver(float now) {
    for (uint32_t at = 0; at < inbox.count; at++) {
        const Message *m = &inbox.items[at];
        uint32_t i = m->to;
        Mind *mind = &minds[i];
        State *s = &mind->state;
        if (s->kind == DEAD) continue;
        switch (m->what) {
        case HIT:
            mind->health -= m->damage;
            if (mind->health <= 0.0f) {
                deaths++;
                *s = (State){.kind = DEAD, .dead = {now + 2.0f}};
            } else if (mind->health < 30.0f) {
                send(neighbour(i, &mind->random), HELP, i, m->from);
                *s = (State){.kind = FLEE, .flee = {m->from, now + 1.5f}};
            } else if (m->damage > 22.0f) {
                *s = (State){.kind = STUNNED, .stunned = {now + 0.5f}};
            } else if (s->kind != ATTACK && s->kind != CHASE && s->kind != STUNNED) {
                *s = chase(m->from, 3.0f);
            }
            break;
        case HELP:
            if (s->kind == CHASE) {
                if (s->chase.target == m->from) s->chase.target = m->foe;
            } else if ((s->kind == IDLE || s->kind == PATROL || s->kind == TALK) && m->foe != i) {
                *s = chase(m->foe, 1.5f);
            }
            break;
        case GREET:
            if (s->kind == IDLE || s->kind == PATROL) *s = talk(m->from, 1, now + 0.3f);
            else send(m->from, BYE, 0, 0);
            break;
        case REPLY:
            if (s->kind == TALK && s->talk.with == m->from) {
                s->talk.line = m->line + 1;
                s->talk.until = now + 0.2f;
            }
            break;
        case BYE:
            if (s->kind == TALK) *s = idle(now + 0.2f);
            break;
        }
    }
    inbox.count = 0;
}

static void run_frame(float now) {
    Post swap = inbox;
    inbox = outbox;
    outbox = swap;
    deliver(now);
    think(now);
    sent += outbox.count;
}

static uint64_t number(const State *s) {
    switch (s->kind) {
    case IDLE: return 0;
    case PATROL: return 8 + (uint64_t)s->patrol.legs;
    case CHASE: return 1ull << 32 | s->chase.target;
    case ATTACK: return 2ull << 32 | (s->attack.target ^ (uint64_t)s->attack.swings << 20);
    case FLEE: return 3ull << 32 | s->flee.from;
    case STUNNED: return 4;
    case TALK: return 5ull << 32 | (s->talk.with ^ (uint64_t)s->talk.line << 20);
    case DEAD: return 6;
    }
    return 7;
}

static uint32_t bits(float x) {
    uint32_t b;
    memcpy(&b, &x, 4);
    return b;
}

static uint64_t clock_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    uint32_t frames = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 60;
    for (uint32_t i = 0; i < AGENTS; i++) {
        uint32_t random = 2463534242u + i * 2654435769u;
        if (random == 0) random = 1;
        for (int k = 0; k < 4; k++) next(&random);
        spots[i] = wander(i, &random);
        float until = unit(&random);
        minds[i] = (Mind){idle(until), 100.0f, random};
    }
    uint64_t total = 0, worst = 0;
    for (uint32_t frame = 0; frame < frames; frame++) {
        uint64_t start = clock_now();
        run_frame((float)frame * STEP);
        uint64_t spent = clock_now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t sum = 0, states = 0;
    for (int i = 0; i < AGENTS; i++) sum = (sum * 31 + bits(spots[i].x)) * 31 + bits(spots[i].y);
    for (int i = 0; i < AGENTS; i++) {
        sum = sum * 31 + bits(minds[i].health);
        states = (states * 31 + number(&minds[i].state)) * 31 + minds[i].random;
    }
    printf("sent %llu deaths %llu lines %llu\n", (unsigned long long)sent, (unsigned long long)deaths, (unsigned long long)lines);
    printf("%016llx %016llx\n", (unsigned long long)sum, (unsigned long long)states);
    if (argc > 2) {
        uint64_t counted = frames > 2 ? frames - 1 : 1;
        fprintf(stderr, "frames %u mean %llu worst %llu\n", frames, (unsigned long long)(total / counted), (unsigned long long)worst);
    }
}
