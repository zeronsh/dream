#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PILES 10
#define BASE 14
#define COUNT (1 + PILES * (BASE * (BASE + 1) / 2 + 1))
#define MOST_CONTACTS 8192
#define TABLE 16384
#define ITERATIONS 10
#define GRAVITY -10.0f
#define FRICTION 0.6f

typedef struct { float x, y, c, s; } Place;
typedef struct { float vx, vy, spin, inv_mass, inv_inertia; } Motion;
typedef struct { float x, y; } Vec2;
typedef struct { float left, right, bottom, top; } Bounds;
typedef struct { float at; uint32_t id; } Key;
typedef struct { Vec2 at; uint32_t code; } Corner;
typedef struct { Vec2 ra, rb; float push, rub, mass_push, mass_rub, bias; uint32_t feature; } Touch;
typedef struct { uint32_t a, b, count; Vec2 normal; Touch touches[2]; } Contact;
typedef struct { Contact *items; size_t len; } Contacts;

static Place places[COUNT];
static Motion motions[COUNT];
static Vec2 halves[COUNT];
static Bounds bounds[COUNT], in_order[COUNT];
static Key keys[COUNT];
static uint32_t table[TABLE];

static float dot(Vec2 a, Vec2 b) { return a.x * b.x + a.y * b.y; }
static Vec2 minus(Vec2 a, Vec2 b) { return (Vec2){a.x - b.x, a.y - b.y}; }
static Vec2 times(Vec2 a, float k) { return (Vec2){a.x * k, a.y * k}; }
static Vec2 to_world(Place p, Vec2 v) { return (Vec2){p.x + (p.c * v.x - p.s * v.y), p.y + (p.s * v.x + p.c * v.y)}; }

static size_t clip(Corner *restrict out, const Corner *restrict in, Vec2 normal, float offset, uint32_t code) {
    size_t n = 0;
    float d0 = dot(normal, in[0].at) - offset, d1 = dot(normal, in[1].at) - offset;
    if (d0 <= 0.0f) out[n++] = in[0];
    if (d1 <= 0.0f) out[n++] = in[1];
    if (d0 * d1 < 0.0f) {
        float t = d0 / (d0 - d1);
        out[n].at = (Vec2){in[0].at.x + t * (in[1].at.x - in[0].at.x), in[0].at.y + t * (in[1].at.y - in[0].at.y)};
        out[n++].code = code;
    }
    return n;
}

static uint32_t facing_edge(Corner *out, Place p, Vec2 half, Vec2 normal) {
    float nx = -(p.c * normal.x + p.s * normal.y), ny = -(p.c * normal.y - p.s * normal.x);
    uint32_t edge;
    Vec2 first, second;
    if (fabsf(nx) > fabsf(ny)) {
        if (nx > 0.0f) {
            edge = 0;
            first = (Vec2){half.x, -half.y};
            second = (Vec2){half.x, half.y};
        } else {
            edge = 1;
            first = (Vec2){-half.x, half.y};
            second = (Vec2){-half.x, -half.y};
        }
    } else if (ny > 0.0f) {
        edge = 2;
        first = (Vec2){half.x, half.y};
        second = (Vec2){-half.x, half.y};
    } else {
        edge = 3;
        first = (Vec2){-half.x, -half.y};
        second = (Vec2){half.x, -half.y};
    }
    out[0] = (Corner){to_world(p, first), 0};
    out[1] = (Corner){to_world(p, second), 1};
    return edge;
}

static int collide(Contact *contact, uint32_t a, uint32_t b, float inv_dt) {
    Place pa = places[a], pb = places[b];
    Vec2 ha = halves[a], hb = halves[b];
    float dx = pb.x - pa.x, dy = pb.y - pa.y;
    Vec2 da = {pa.c * dx + pa.s * dy, pa.c * dy - pa.s * dx};
    Vec2 db = {pb.c * dx + pb.s * dy, pb.c * dy - pb.s * dx};
    float rc = fabsf(pa.c * pb.c + pa.s * pb.s), rs = fabsf(pa.c * pb.s - pa.s * pb.c);
    Vec2 face_a = {fabsf(da.x) - ha.x - (rc * hb.x + rs * hb.y), fabsf(da.y) - ha.y - (rs * hb.x + rc * hb.y)};
    if (face_a.x > 0.0f || face_a.y > 0.0f) return 0;
    Vec2 face_b = {fabsf(db.x) - hb.x - (rc * ha.x + rs * ha.y), fabsf(db.y) - hb.y - (rs * ha.x + rc * ha.y)};
    if (face_b.x > 0.0f || face_b.y > 0.0f) return 0;
    uint32_t axis = 0;
    float gap = face_a.x;
    if (face_a.y > 0.95f * gap + 0.01f * ha.y) {
        axis = 1;
        gap = face_a.y;
    }
    if (face_b.x > 0.95f * gap + 0.01f * hb.x) {
        axis = 2;
        gap = face_b.x;
    }
    if (face_b.y > 0.95f * gap + 0.01f * hb.y) axis = 3;
    int from_b = axis >= 2, upright = axis & 1;
    Place own = from_b ? pb : pa, other = from_b ? pa : pb;
    Vec2 own_half = from_b ? hb : ha, other_half = from_b ? ha : hb, d = from_b ? db : da;
    Vec2 along = {own.c, own.s}, across = {-own.s, own.c};
    Vec2 face = upright ? across : along, side = upright ? along : across;
    float face_half = upright ? own_half.y : own_half.x, side_half = upright ? own_half.x : own_half.y;
    Vec2 normal = (upright ? d.y : d.x) > 0.0f ? face : times(face, -1.0f);
    Vec2 front = from_b ? times(normal, -1.0f) : normal;
    Vec2 center = {own.x, own.y};
    float front_at = dot(center, front) + face_half, side_at = dot(center, side);
    Corner edge[2], once[3], twice[3];
    uint32_t facing = facing_edge(edge, other, other_half, front);
    if (clip(once, edge, times(side, -1.0f), side_half - side_at, 2) < 2) return 0;
    if (clip(twice, once, side, side_half + side_at, 3) < 2) return 0;
    Motion ma = motions[a], mb = motions[b];
    float inv_mass = ma.inv_mass + mb.inv_mass;
    Vec2 tangent = {normal.y, -normal.x};
    uint32_t count = 0;
    for (size_t i = 0; i < 2; i++) {
        float depth = dot(front, twice[i].at) - front_at;
        if (depth > 0.0f) continue;
        Vec2 at = minus(twice[i].at, times(front, depth));
        Vec2 ra = {at.x - pa.x, at.y - pa.y}, rb = {at.x - pb.x, at.y - pb.y};
        float an = ra.x * normal.y - ra.y * normal.x, bn = rb.x * normal.y - rb.y * normal.x;
        float at_ = ra.x * tangent.y - ra.y * tangent.x, bt = rb.x * tangent.y - rb.y * tangent.x;
        float excess = depth + 0.01f;
        contact->touches[count++] = (Touch){
            .ra = ra,
            .rb = rb,
            .mass_push = 1.0f / (inv_mass + ma.inv_inertia * (an * an) + mb.inv_inertia * (bn * bn)),
            .mass_rub = 1.0f / (inv_mass + ma.inv_inertia * (at_ * at_) + mb.inv_inertia * (bt * bt)),
            .bias = -0.2f * inv_dt * (excess < 0.0f ? excess : 0.0f),
            .feature = axis << 8 | facing << 4 | twice[i].code,
        };
    }
    contact->a = a;
    contact->b = b;
    contact->count = count;
    contact->normal = normal;
    return count > 0;
}

static size_t slot_of(uint32_t a, uint32_t b) { return (a << 16 | b) * 0x9e3779b1u >> 18; }

static void remember(const Contacts *old) {
    memset(table, 0, sizeof table);
    for (size_t i = 0; i < old->len; i++) {
        size_t slot = slot_of(old->items[i].a, old->items[i].b);
        while (table[slot]) slot = (slot + 1) % TABLE;
        table[slot] = (uint32_t)i + 1;
    }
}

static void take_impulses(Contact *contact, const Contacts *old) {
    size_t slot = slot_of(contact->a, contact->b);
    for (; table[slot]; slot = (slot + 1) % TABLE) {
        const Contact *before = &old->items[table[slot] - 1];
        if (before->a != contact->a || before->b != contact->b) continue;
        for (size_t i = 0; i < contact->count; i++) {
            for (size_t k = 0; k < before->count; k++) {
                if (before->touches[k].feature == contact->touches[i].feature) {
                    contact->touches[i].push = before->touches[k].push;
                    contact->touches[i].rub = before->touches[k].rub;
                }
            }
        }
        return;
    }
}

static void sort_axis(void) {
    for (size_t i = 0; i < COUNT; i++) {
        Place p = places[i];
        float c = fabsf(p.c), s = fabsf(p.s);
        float wide = c * halves[i].x + s * halves[i].y, high = s * halves[i].x + c * halves[i].y;
        bounds[i] = (Bounds){p.x - wide, p.x + wide, p.y - high, p.y + high};
    }
    for (size_t i = 0; i < COUNT; i++) keys[i].at = bounds[keys[i].id].left;
    for (size_t i = 1; i < COUNT; i++) {
        Key key = keys[i];
        size_t to = i;
        while (to > 0 && keys[to - 1].at > key.at) {
            keys[to] = keys[to - 1];
            to--;
        }
        keys[to] = key;
    }
    for (size_t i = 0; i < COUNT; i++) in_order[i] = bounds[keys[i].id];
}

static void find_contacts(Contacts *fresh, const Contacts *old, float inv_dt) {
    remember(old);
    fresh->len = 0;
    for (size_t i = 0; i < COUNT; i++) {
        Bounds one = in_order[i];
        for (size_t k = i + 1; k < COUNT && in_order[k].left <= one.right; k++) {
            if (one.bottom > in_order[k].top || in_order[k].bottom > one.top) continue;
            uint32_t a = keys[i].id < keys[k].id ? keys[i].id : keys[k].id, b = keys[i].id ^ keys[k].id ^ a;
            Contact contact;
            if (!collide(&contact, a, b, inv_dt)) continue;
            take_impulses(&contact, old);
            if (fresh->len == MOST_CONTACTS) abort();
            fresh->items[fresh->len++] = contact;
        }
    }
}

static void apply(Motion *a, Motion *b, const Touch *t, Vec2 impulse) {
    a->vx -= a->inv_mass * impulse.x;
    a->vy -= a->inv_mass * impulse.y;
    a->spin -= a->inv_inertia * (t->ra.x * impulse.y - t->ra.y * impulse.x);
    b->vx += b->inv_mass * impulse.x;
    b->vy += b->inv_mass * impulse.y;
    b->spin += b->inv_inertia * (t->rb.x * impulse.y - t->rb.y * impulse.x);
}

static Vec2 approach(const Motion *a, const Motion *b, const Touch *t) {
    return (Vec2){
        b->vx - b->spin * t->rb.y - (a->vx - a->spin * t->ra.y),
        b->vy + b->spin * t->rb.x - (a->vy + a->spin * t->ra.x),
    };
}

static void warm_start(const Contacts *contacts) {
    for (size_t i = 0; i < contacts->len; i++) {
        const Contact *c = &contacts->items[i];
        Motion a = motions[c->a], b = motions[c->b];
        for (size_t k = 0; k < c->count; k++) {
            const Touch *t = &c->touches[k];
            Vec2 impulse = {t->push * c->normal.x + t->rub * c->normal.y, t->push * c->normal.y - t->rub * c->normal.x};
            apply(&a, &b, t, impulse);
        }
        motions[c->a] = a;
        motions[c->b] = b;
    }
}

static void solve(Contacts *contacts) {
    for (size_t i = 0; i < contacts->len; i++) {
        Contact *c = &contacts->items[i];
        Motion a = motions[c->a], b = motions[c->b];
        Vec2 normal = c->normal, tangent = {normal.y, -normal.x};
        for (size_t k = 0; k < c->count; k++) {
            Touch *t = &c->touches[k];
            float push = t->push + t->mass_push * (t->bias - dot(approach(&a, &b, t), normal));
            push = push > 0.0f ? push : 0.0f;
            apply(&a, &b, t, times(normal, push - t->push));
            t->push = push;
            float most = FRICTION * push;
            float rub = t->rub - t->mass_rub * dot(approach(&a, &b, t), tangent);
            rub = rub > most ? most : rub;
            rub = rub < -most ? -most : rub;
            apply(&a, &b, t, times(tangent, rub - t->rub));
            t->rub = rub;
        }
        motions[c->a] = a;
        motions[c->b] = b;
    }
}

static void fall(float dt) {
    for (size_t i = 0; i < COUNT; i++) motions[i].vy += motions[i].inv_mass > 0.0f ? GRAVITY * dt : 0.0f;
}

static void advance(float dt) {
    for (size_t i = 0; i < COUNT; i++) {
        Place p = places[i];
        float turn = motions[i].spin * dt;
        float c = p.c - turn * p.s, s = p.s + turn * p.c;
        float unit = 1.0f / sqrtf(c * c + s * s);
        places[i] = (Place){p.x + motions[i].vx * dt, p.y + motions[i].vy * dt, c * unit, s * unit};
    }
}

static void put_box(size_t i, float x, float y, float half, float density) {
    float mass = density * 4.0f * half * half;
    places[i] = (Place){x, y, 1.0f, 0.0f};
    halves[i] = (Vec2){half, half};
    motions[i] = (Motion){0.0f, 0.0f, 0.0f, 1.0f / mass, 3.0f / (mass * (half * half + half * half))};
}

static int by_place(const void *a, const void *b) {
    const Key *p = a, *q = b;
    return p->at < q->at ? -1 : p->at > q->at ? 1 : p->id < q->id ? -1 : 1;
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
    long frames = argc > 1 ? atol(argv[1]) : 100;
    Contacts fresh = {malloc(MOST_CONTACTS * sizeof(Contact)), 0}, old = {malloc(MOST_CONTACTS * sizeof(Contact)), 0};
    places[0] = (Place){0.0f, -1.0f, 1.0f, 0.0f};
    halves[0] = (Vec2){200.0f, 1.0f};
    size_t n = 1;
    for (int pile = 0; pile < PILES; pile++) {
        float middle = (float)pile * 22.0f - 99.0f;
        for (int row = 0; row < BASE; row++) {
            for (int i = 0; i < BASE - row; i++) {
                put_box(n++, middle + ((float)i - (float)(BASE - 1 - row) * 0.5f) * 1.125f, 0.5f + (float)row * 1.05f, 0.5f, 1.0f);
            }
        }
        put_box(n, middle - 9.0f + (float)pile, 20.0f + (float)pile * 3.0f, 1.0f, 4.0f);
        motions[n++].vx = 6.0f;
    }
    for (size_t i = 0; i < COUNT; i++) keys[i] = (Key){places[i].x - halves[i].x, (uint32_t)i};
    qsort(keys, COUNT, sizeof(Key), by_place);
    float dt = 1.0f / 60.0f;
    uint64_t touching = 0, total = 0, worst = 0;
    for (long frame = 0; frame < frames; frame++) {
        uint64_t start = now();
        sort_axis();
        find_contacts(&fresh, &old, 60.0f);
        fall(dt);
        warm_start(&fresh);
        for (int i = 0; i < ITERATIONS; i++) solve(&fresh);
        advance(dt);
        touching += fresh.len;
        Contacts last = old;
        old = fresh;
        fresh = last;
        uint64_t spent = now() - start;
        if (frame > 0 || frames == 1) {
            total += spent;
            if (spent > worst) worst = spent;
        }
    }
    uint64_t sum = 0;
    float highest = 0.0f;
    for (size_t i = 0; i < COUNT; i++) {
        sum = (sum ^ ((uint64_t)bits(places[i].x) << 32 | bits(places[i].y))) * 0x100000001b3u;
        sum = (sum ^ ((uint64_t)bits(places[i].c) << 32 | bits(motions[i].spin))) * 0x100000001b3u;
        highest = places[i].y > highest ? places[i].y : highest;
    }
    printf("%llu contacts, highest %.3f, places %016llx\n", (unsigned long long)touching, highest, (unsigned long long)sum);
    if (argc > 2) {
        long timed = frames > 1 ? frames - 1 : 1;
        fprintf(stderr, "frames %ld mean %llu worst %llu\n", frames, (unsigned long long)(total / timed), (unsigned long long)worst);
    }
}
