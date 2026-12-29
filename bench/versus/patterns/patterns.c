#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

static double from;
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static u64 next(u64 *d) { return *d = *d * 6364136223846793005u + 1442695040888963407u; }
static u64 roll(u64 *d, u64 sides) { return (next(d) >> 33) % sides; }

enum { MOVI, MOV, JEQI, ANDI, JZ, MULI, ADDI, JMP, SHRI, JLT, XOR, ADD, HALT };
#define INS(op, a, b, c) ((u32)(op) | (u32)(a) << 8 | (u32)(u8)(b) << 16 | (u32)(u8)(c) << 24)
static const u32 PROGRAM[] = {
    INS(MOVI, 1, 1, 0), INS(MOV, 2, 1, 0), INS(JEQI, 2, 1, 9), INS(ANDI, 3, 2, 1), INS(JZ, 3, 0, 3), INS(MULI, 2, 2, 3),
    INS(ADDI, 2, 2, 1), INS(JMP, 0, 0, 1), INS(SHRI, 2, 2, 1), INS(ADDI, 4, 4, 1), INS(XOR, 5, 5, 2), INS(JMP, 0, 0, -10),
    INS(ADDI, 1, 1, 1), INS(ADD, 6, 6, 5), INS(JLT, 1, 0, -14), INS(HALT, 0, 0, 0),
};

__attribute__((noinline)) static u64 run(const u32 *pc, u64 *r) {
    static const void *const go[] = { &&movi, &&mov, &&jeqi, &&andi, &&jz, &&muli, &&addi, &&jmp, &&shri, &&jlt, &&xor_, &&add, &&halt };
    u32 w;
#define NEXT w = *pc++; goto *go[w & 255]
#define A ((w >> 8) & 255)
#define B ((w >> 16) & 255)
#define C (w >> 24)
#define SC ((int32_t)w >> 24)
    NEXT;
movi: r[A] = B; NEXT;
mov: r[A] = r[B]; NEXT;
jeqi: if (r[A] == B) pc += SC; NEXT;
andi: r[A] = r[B] & C; NEXT;
jz: if (r[A] == 0) pc += SC; NEXT;
muli: r[A] = r[B] * C; NEXT;
addi: r[A] = r[B] + C; NEXT;
jmp: pc += SC; NEXT;
shri: r[A] = r[B] >> (C & 63); NEXT;
jlt: if (r[A] < r[B]) pc += SC; NEXT;
xor_: r[A] = r[B] ^ r[C]; NEXT;
add: r[A] = r[B] + r[C]; NEXT;
halt: return r[4] ^ r[6];
}

typedef struct { u64 (*call)(u64 a, u64 x); u64 a; } Action;
static u64 plus(u64 a, u64 x) { return x + a; }
static u64 flip(u64 a, u64 x) { return x ^ a; }
static u64 times(u64 a, u64 x) { return x * (a | 1); }
static u64 turn(u64 a, u64 x) { x -= a; return x << 7 | x >> 57; }

static u64 callbacks(void) {
    u64 (*const kinds[])(u64, u64) = { plus, flip, times, turn };
    Action *table = malloc(64 * sizeof *table);
    u64 dice = 9, x = 1;
    for (int i = 0; i < 64; i++) table[i] = (Action){ kinds[i % 4], next(&dice) };
    for (u64 i = 0; i < 20000000; i++) {
        const Action *act = &table[x >> 58];
        x = act->call(act->a, x) + i;
    }
    return x;
}

typedef struct { u32 kind, w, h; } Shape;
static u64 area(const Shape *s) {
    switch (s->kind) {
    case 0: return 3 * (u64)s->w * s->w;
    case 1: return (u64)s->w * s->w;
    case 2: return (u64)s->w * s->h;
    default: return (u64)s->w * s->h / 2;
    }
}
static u64 shapes(void) {
    size_t n = 1000000;
    u64 dice = 4, total = 0;
    Shape *all = malloc(n * sizeof *all);
    for (size_t i = 0; i < n; i++) {
        all[i].kind = (u32)roll(&dice, 4);
        all[i].w = (u32)roll(&dice, 100) + 1;
        all[i].h = (u32)roll(&dice, 100) + 1;
    }
    for (u64 round = 0; round < 20; round++)
        for (size_t i = 0; i < n; i++) total += area(&all[i]) ^ round;
    return total;
}

typedef struct Node Node;
struct Node { u64 key, value; Node *kids[2]; };
typedef struct { char *at, *end; } Bump;
static void *bump(Bump *b, size_t n) {
    if (__builtin_expect((size_t)(b->end - b->at) < n, 0)) {
        size_t size = 1 << 22;
        b->at = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        b->end = b->at + size;
    }
    void *p = b->at;
    b->at += n;
    return p;
}

static u64 tree(void) {
    Bump b = {0};
    u64 dice = 11, sum = 0;
    Node *root = bump(&b, sizeof *root);
    *root = (Node){ 1ull << 63, 0, {0, 0} };
    for (u64 i = 0; i < 300000; i++) {
        u64 key = next(&dice);
        Node **at = &root;
        while (*at && (*at)->key != key) at = &(*at)->kids[key > (*at)->key];
        if (!*at) {
            *at = bump(&b, sizeof(Node));
            **at = (Node){ key, i, {0, 0} };
        }
    }
    dice = 11;
    for (u64 round = 0; round < 600000; round++) {
        u64 key = next(&dice) ^ (round & 1);
        for (const Node *n = root; n; n = n->kids[key > n->key])
            if (n->key == key) {
                sum += n->value;
                break;
            }
    }
    return sum;
}

typedef struct Expr Expr;
struct Expr { u64 kind; union { u64 value; struct { Expr *left, *right; }; }; };
static Expr *grow(Bump *b, u64 *dice, int depth) {
    u64 bits = next(dice) >> 40;
    if (!depth) {
        Expr *e = bump(b, sizeof *e);
        e->kind = 0;
        e->value = bits;
        return e;
    }
    Expr *left = grow(b, dice, depth - 1), *right = grow(b, dice, depth - 1), *e = bump(b, sizeof *e);
    e->kind = 1 + bits % 3;
    e->left = left;
    e->right = right;
    return e;
}
static u64 eval(const Expr *e) {
    if (!e->kind) return e->value;
    u64 a = eval(e->left), b = eval(e->right);
    return e->kind == 1 ? a + b : e->kind == 2 ? a * b : a ^ b;
}
static u64 arena(void) {
    Bump b = {0};
    u64 dice = 5, sum = 0;
    bump(&b, 1);
    char *start = b.at;
    for (int i = 0; i < 100; i++) {
        sum += eval(grow(&b, &dice, 14));
        b.at = start;
    }
    return sum;
}

#define NONE 0xffffffffu
#define CELLS 200000
typedef struct { u32 left, right; u8 marked, live; } Cell;
static Cell *cells;
static u32 *spare, *stack;
static size_t spare_len, stack_len;
static inline void reach(u32 at) {
    if (at == NONE || cells[at].marked) return;
    cells[at].marked = 1;
    stack[stack_len++] = at;
}
__attribute__((noinline)) static u64 collect(const u32 *roots) {
    u64 collected = 0;
    for (int i = 0; i < 1000; i++) reach(roots[i]);
    while (stack_len) {
        Cell c = cells[stack[--stack_len]];
        reach(c.left);
        reach(c.right);
    }
    for (u32 i = 0; i < CELLS; i++) {
        if (cells[i].marked) {
            cells[i].marked = 0;
        } else {
            collected += cells[i].live;
            cells[i].live = 0;
            spare[spare_len++] = i;
        }
    }
    return collected;
}
static u64 collector(void) {
    cells = malloc(CELLS * sizeof *cells);
    spare = malloc(CELLS * 4);
    stack = malloc(CELLS * 4);
    for (int i = 0; i < CELLS; i++) cells[i] = (Cell){ NONE, NONE, 0, 0 };
    u32 roots[1000];
    memset(roots, 255, sizeof roots);
    u64 dice = 6, collected = 0;
    for (int i = 0; i < 5000000; i++) {
        if (!spare_len) collected += collect(roots);
        u32 at = spare[--spare_len];
        u32 left = roots[roll(&dice, 1000)];
        u32 right = roll(&dice, 4) == 0 ? roots[roll(&dice, 1000)] : NONE;
        if (roll(&dice, 16) == 0) left = NONE;
        cells[at] = (Cell){ left, right, 0, 1 };
        roots[roll(&dice, 1000)] = at;
        if (roll(&dice, 3) == 0) roots[roll(&dice, 1000)] = NONE;
    }
    return collected;
}

#define ENTITIES 100000
static struct { float x[ENTITIES], y[ENTITIES], vx[ENTITIES], vy[ENTITIES]; u32 id[ENTITIES]; } w;
static void place(u64 *dice, size_t at, u32 id) {
    w.x[at] = (float)roll(dice, 1000);
    w.y[at] = (float)roll(dice, 1000);
    w.vx[at] = ((float)roll(dice, 64) - 32) / 16;
    w.vy[at] = ((float)roll(dice, 64) - 32) / 16;
    w.id[at] = id;
}
static void bounce(float *restrict at, float *restrict speed) {
    for (size_t i = 0; i < ENTITIES; i++) {
        float p = at[i] + speed[i];
        speed[i] = p < 0 || p > 1000 ? -speed[i] : speed[i];
        at[i] = p;
    }
}
static u64 entities(void) {
    u64 dice = 8, sum = 0;
    u32 fresh = 0;
    for (; fresh < ENTITIES; fresh++) place(&dice, fresh, fresh);
    for (int step = 0; step < 1000; step++) {
        bounce(w.x, w.vx);
        bounce(w.y, w.vy);
        for (int i = 0; i < 100; i++) {
            size_t at = roll(&dice, ENTITIES), last = ENTITIES - 1;
            w.x[at] = w.x[last];
            w.y[at] = w.y[last];
            w.vx[at] = w.vx[last];
            w.vy[at] = w.vy[last];
            w.id[at] = w.id[last];
            place(&dice, last, fresh++);
        }
    }
    for (size_t i = 0; i < ENTITIES; i++) sum += (u64)(w.x[i] + 2000) * w.id[i] + (u64)(w.y[i] + 2000);
    return sum;
}

static char *write_sum(char *out, u64 *dice, int depth) {
    if (!depth || roll(dice, 8) == 0) return out + sprintf(out, "%lu", roll(dice, 100000));
    *out++ = '(';
    out = write_sum(out, dice, depth - 1);
    *out++ = ' ';
    *out++ = "+-*"[roll(dice, 3)];
    *out++ = ' ';
    out = write_sum(out, dice, depth - 1);
    *out++ = ')';
    return out;
}
static const char *text;
static u64 sum_of(void);
static void blank(void) { while (*text == ' ') text++; }
static u64 atom(void) {
    blank();
    if (*text == '(') {
        text++;
        u64 a = sum_of();
        blank();
        text++;
        return a;
    }
    u64 n = 0;
    for (; (unsigned char)(*text - '0') < 10; text++) n = n * 10 + (u64)(*text - '0');
    return n;
}
static u64 product(void) {
    u64 a = atom();
    for (;;) {
        blank();
        if (*text != '*') return a;
        text++;
        a *= atom();
    }
}
static u64 sum_of(void) {
    u64 a = product();
    for (;;) {
        blank();
        if (*text == '+') text++, a += product();
        else if (*text == '-') text++, a -= product();
        else return a;
    }
}
static u64 parser(void) {
    char *all = malloc(64 << 20), *out = all;
    u64 dice = 3, sum = 0;
    for (int i = 0; i < 40; i++) {
        out = write_sum(out, &dice, 14);
        *out++ = '+';
    }
    strcpy(out, "0");
    from = now();
    for (int i = 0; i < 10; i++) {
        text = all;
        sum = sum * 31 + sum_of();
    }
    return sum;
}

enum { PLAIN, QUOTED, CLOSING };
typedef struct { int now; size_t column; u64 number, total, fields, rows; } Rows;
static inline void end_field(Rows *r) {
    if (r->column == 2) r->total += r->number;
    r->number = 0;
    r->fields++;
    r->column++;
}
static void feed(Rows *restrict to, const u8 *piece, size_t n) {
    Rows r = *to;
    for (size_t i = 0; i < n; i++) {
        u8 b = piece[i];
        if (r.now == QUOTED) {
            if (b == '"') r.now = CLOSING;
        } else if (b == '"') {
            r.now = QUOTED;
        } else if (b == ',') {
            end_field(&r);
            r.now = PLAIN;
        } else if (b == '\n') {
            end_field(&r);
            r.column = 0;
            r.rows++;
            r.now = PLAIN;
        } else if (r.column == 2) {
            r.number = r.number * 10 + (u8)(b - '0');
        }
    }
    *to = r;
}
static u64 stream(void) {
    char *all = malloc(16001000);
    size_t n = 0;
    u64 dice = 2;
    while (n < 16000000) {
        u64 a = roll(&dice, 1000), b = roll(&dice, 100000), c = roll(&dice, 1000000), d = roll(&dice, 10);
        n += (size_t)sprintf(all + n, "name%lu,\"a, \"\"quoted\"\" one %lu\",%lu,%lu\n", a, b, c, d);
    }
    from = now();
    Rows r = {0};
    for (int k = 0; k < 4; k++)
        for (size_t at = 0; at < n; at += 65536) feed(&r, (u8 *)all + at, n - at < 65536 ? n - at : 65536);
    return r.total + r.fields * 1000 + r.rows;
}

typedef struct { u64 at, id; } Timer;
static Timer timers[10001];
static size_t timers_len;
static inline int before(Timer a, Timer b) { return a.at < b.at || (a.at == b.at && a.id < b.id); }
static void push(Timer t) {
    size_t i = timers_len++;
    for (; i && before(t, timers[(i - 1) / 2]); i = (i - 1) / 2) timers[i] = timers[(i - 1) / 2];
    timers[i] = t;
}
typedef struct { float at[4]; } Bounds;
typedef struct { float at[6]; } Turn;
typedef struct { Bounds seen; bool some; } MaybeBounds;
static float least(float a, float b) { return a < b ? a : b; }
static float most(float a, float b) { return a > b ? a : b; }
__attribute__((noinline)) static Bounds placed(Turn t, Bounds b) {
    const float *m = t.at;
    float x = m[0] * b.at[0] + m[2] * b.at[1] + m[4], y = m[1] * b.at[0] + m[3] * b.at[1] + m[5];
    float w = b.at[2] - b.at[0], h = b.at[3] - b.at[1];
    float ax = m[0] * w, bx = m[2] * h, ay = m[1] * w, by = m[3] * h;
    return (Bounds){{ x + least(ax, 0) + least(bx, 0), y + least(ay, 0) + least(by, 0), x + most(ax, 0) + most(bx, 0), y + most(ay, 0) + most(by, 0) }};
}
__attribute__((noinline)) static MaybeBounds common(Bounds a, Bounds b) {
    Bounds r = {{ most(a.at[0], b.at[0]), most(a.at[1], b.at[1]), least(a.at[2], b.at[2]), least(a.at[3], b.at[3]) }};
    return (MaybeBounds){ r, r.at[0] < r.at[2] && r.at[1] < r.at[3] };
}
static u64 boxes(void) {
    size_t n = 20000;
    u64 dice = 21, total = 0;
    Bounds *all = malloc(n * sizeof *all);
    for (size_t i = 0; i < n; i++) {
        float x = (float)roll(&dice, 1000), y = (float)roll(&dice, 1000);
        float right = x + (float)(roll(&dice, 100) + 1);
        all[i] = (Bounds){{ x, y, right, y + (float)(roll(&dice, 100) + 1) }};
    }
    for (u64 round = 0; round < 200; round++) {
        Turn turn = {{ 0.5f, 0.25f, -0.125f, 0.75f, (float)(round & 31), 2 }};
        Bounds window = {{ 100, 100, 500, 500 + (float)round }};
        double area = 0;
        for (size_t i = 0; i < n; i++) {
            MaybeBounds r = common(placed(turn, all[i]), window);
            if (r.some) area += (double)(r.seen.at[2] - r.seen.at[0]) * (double)(r.seen.at[3] - r.seen.at[1]);
        }
        total += (u64)(area * 64) ^ round;
    }
    return total;
}

static void replace_first(Timer t) {
    size_t i = 0;
    for (;;) {
        size_t kid = 2 * i + 1;
        if (kid >= timers_len) break;
        if (kid + 1 < timers_len) kid += (size_t)before(timers[kid + 1], timers[kid]);
        if (!before(timers[kid], t)) break;
        timers[i] = timers[kid];
        i = kid;
    }
    timers[i] = t;
}
static u64 events(void) {
    u64 dice = 12, count = 0, sum = 0;
    for (u64 id = 0; id < 10000; id++) push((Timer){ roll(&dice, 1000), id });
    for (int i = 0; i < 3000000; i++) {
        Timer t = timers[0];
        u64 wait;
        switch (t.id % 3) {
        case 0: count++; wait = roll(&dice, 1000) + 1; break;
        case 1: sum += t.at; wait = roll(&dice, 100) + 1; break;
        default: sum ^= t.at * t.id; wait = roll(&dice, 5000) + 1;
        }
        replace_first((Timer){ t.at + wait, t.id });
    }
    return sum + count;
}

int main(int argc, char **argv) {
    const char *what = argc > 1 ? argv[1] : "";
    u64 sum, r[256] = {100000};
    from = now();
    if (!strcmp(what, "interpreter")) sum = run(PROGRAM, r);
    else if (!strcmp(what, "callbacks")) sum = callbacks();
    else if (!strcmp(what, "shapes")) sum = shapes();
    else if (!strcmp(what, "tree")) sum = tree();
    else if (!strcmp(what, "arena")) sum = arena();
    else if (!strcmp(what, "collector")) sum = collector();
    else if (!strcmp(what, "entities")) sum = entities();
    else if (!strcmp(what, "parser")) sum = parser();
    else if (!strcmp(what, "stream")) sum = stream();
    else if (!strcmp(what, "boxes")) sum = boxes();
    else sum = events();
    printf("%s %.3f ms\n", what, (now() - from) / 1e6);
    fprintf(stderr, "%lu\n", sum);
}
