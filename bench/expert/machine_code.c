#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define FORMULAS 20000
#define CALLS 1000
#define MOST 5

typedef uint64_t (*Compute)(uint64_t, uint64_t, uint64_t, uint64_t);
typedef struct { enum { GIVEN, NUMBER, MADE } kind; uint64_t n; } Place;
enum { OR, XOR, AND, LEFT, RIGHT, ADD, SUB, MUL };

#if defined(__aarch64__)
#define ARM 1
static const uint8_t made[MOST] = {16, 9, 10, 11, 12}, given[4] = {0, 1, 2, 3};
#else
#define ARM 0
static const uint8_t made[MOST] = {0, 8, 9, 10, 11}, given[4] = {7, 6, 2, 1};
#endif

static const uint8_t strength[] = {1, 2, 3, 4, 4, 5, 5, 6}, digit[] = {1, 6, 4, 0, 0, 0, 5, 0};

typedef struct { const char *at; uint8_t *code; } Compiler;

static inline void byte(Compiler *c, uint8_t b) { *c->code++ = b; }
static inline void word(Compiler *c, uint32_t w) { memcpy(c->code, &w, 4); c->code += 4; }
static inline void bytes3(Compiler *c, uint8_t a, uint8_t b, uint8_t d) { byte(c, a); byte(c, b); byte(c, d); }
static uint8_t place(Place p) { return p.kind == GIVEN ? given[p.n] : p.kind == MADE ? made[p.n] : made[0]; }
static int operator(char c) {
    switch (c) {
    case '|': return OR;
    case '^': return XOR;
    case '&': return AND;
    case '<': return LEFT;
    case '>': return RIGHT;
    case '+': return ADD;
    case '-': return SUB;
    case '*': return MUL;
    }
    return -1;
}
static void number(Compiler *c, uint8_t to, uint64_t n) {
    if (ARM) {
        word(c, 0xd2800000 | (uint32_t)(uint16_t)n << 5 | to);
        for (uint32_t i = 1; i < 4; i++) {
            uint32_t part = (uint16_t)(n >> (16 * i));
            if (part) word(c, 0xf2800000 | i << 21 | part << 5 | to);
        }
    } else if (n >> 32 == 0) {
        if (to > 7) byte(c, 0x41);
        byte(c, 0xb8 | (to & 7));
        word(c, n);
    } else {
        byte(c, 0x48 | to >> 3);
        byte(c, 0xb8 | (to & 7));
        memcpy(c->code, &n, 8);
        c->code += 8;
    }
}
static inline void pair(Compiler *c, uint8_t code, uint8_t to, uint8_t from) { bytes3(c, 0x48 | from >> 3 << 2 | to >> 3, code, 0xc0 | (from & 7) << 3 | (to & 7)); }
static Place bring(Compiler *c, Place p, int depth) {
    uint8_t to = made[depth];
    if (p.kind == NUMBER) number(c, to, p.n);
    else {
        uint8_t from = place(p);
        if (from != to) {
            if (ARM) word(c, 0xaa0003e0 | (uint32_t)from << 16 | to);
            else pair(c, 0x89, to, from);
        }
    }
    return (Place){MADE, depth};
}
static void apply(Compiler *c, int op, int depth, Place right) {
    uint8_t to = made[depth];
    int is_shift = op == LEFT || op == RIGHT;
    if (is_shift && right.kind == NUMBER) {
        uint32_t n = right.n & 63;
        if (ARM) {
            uint32_t turn = op == LEFT ? (64 - n) & 63 : n, last = op == LEFT ? 63 - n : 63;
            word(c, 0xd3400000 | turn << 16 | last << 10 | (uint32_t)to << 5 | to);
        } else {
            bytes3(c, 0x48 | to >> 3, 0xc1, (op == LEFT ? 0xe0 : 0xe8) | (to & 7));
            byte(c, n);
        }
        return;
    }
    if (!ARM && right.kind == NUMBER && right.n < 0x80000000u) {
        if (op == MUL) bytes3(c, 0x48 | to >> 3 << 2 | to >> 3, 0x69, 0xc0 | (to & 7) << 3 | (to & 7));
        else bytes3(c, 0x48 | to >> 3, 0x81, 0xc0 | digit[op] << 3 | (to & 7));
        word(c, right.n);
        return;
    }
    if (right.kind == NUMBER) right = bring(c, right, depth + 1);
    uint8_t from = place(right);
    if (ARM) {
        static const uint32_t codes[] = {0xaa000000, 0xca000000, 0x8a000000, 0x9ac02000, 0x9ac02400, 0x8b000000, 0xcb000000, 0x9b007c00};
        word(c, codes[op] | (uint32_t)from << 16 | (uint32_t)to << 5 | to);
    } else if (op == MUL) {
        bytes3(c, 0x48 | to >> 3 << 2 | from >> 3, 0x0f, 0xaf);
        byte(c, 0xc0 | (to & 7) << 3 | (from & 7));
    } else if (is_shift) {
        bytes3(c, 0xc4, 0xe2 & ~(to >> 3 << 7) & ~(to >> 3 << 5), 0x80 | (~from & 15) << 3 | (op == LEFT ? 1 : 3));
        byte(c, 0xf7);
        byte(c, 0xc0 | (to & 7) << 3 | (to & 7));
    } else pair(c, digit[op] << 3 | 1, to, from);
}
static int sum(Compiler *c, int least, int depth, Place *out);
static int leaf(Compiler *c, int depth, Place *out) {
    if (depth >= MOST) return 0;
    char first = *c->at;
    if (first == '(') {
        c->at++;
        return sum(c, 0, depth, out) && *c->at++ == ')';
    }
    if (first >= 'a' && first <= 'd') {
        c->at++;
        *out = (Place){GIVEN, first - 'a'};
        return 1;
    }
    if (first < '0' || first > '9') return 0;
    uint64_t n = 0;
    while (*c->at >= '0' && *c->at <= '9') n = n * 10 + (*c->at++ - '0');
    *out = (Place){NUMBER, n};
    return 1;
}
static int sum(Compiler *c, int least, int depth, Place *out) {
    Place left, right;
    if (!leaf(c, depth, &left)) return 0;
    for (int op; (op = operator(*c->at)) >= 0 && strength[op] > least;) {
        c->at++;
        left = bring(c, left, depth);
        if (!sum(c, strength[op], depth + 1, &right)) return 0;
        apply(c, op, depth, right);
    }
    *out = left;
    return 1;
}
static uint8_t *add(Compiler *c, const char *text) {
    while ((uintptr_t)c->code & 15) *c->code++ = 0;
    uint8_t *start = c->code;
    c->at = text;
    Place result;
    if (!sum(c, 0, 0, &result) || *c->at) return 0;
    bring(c, result, 0);
    if (ARM) {
        word(c, 0xaa1003e0);
        word(c, 0xd65f03c0);
    } else byte(c, 0xc3);
    return start;
}

static uint64_t state = 12345;
static uint64_t throw(uint64_t sides) {
    state = state * 6364136223846793005u + 1442695040888963407u;
    return (state >> 33) % sides;
}
static char *formula(char *to, int depth) {
    uint64_t parts = 2 + throw(3);
    for (uint64_t i = 0; i < parts; i++) {
        if (i) *to++ = "+-*^&|<>"[throw(8)];
        switch (throw(depth < 3 ? 4 : 3)) {
        case 0:
        case 1: *to++ = "abcd"[throw(4)]; break;
        case 2: to += sprintf(to, "%d", (int)throw(1000)); break;
        default:
            *to++ = '(';
            to = formula(to, depth + 1);
            *to++ = ')';
        }
    }
    return to;
}

int main(void) {
    size_t room = 4000000, letters = 0;
    uint8_t *code = mmap(0, room, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) return 1;
    Compiler c = {0, code};
    Compute *starts = malloc(FORMULAS * sizeof *starts);
    int count = 0, failed = 0;
    static char text[4096];
    for (int i = 0; i < FORMULAS; i++) {
        char *end = formula(text, 0);
        *end = 0;
        letters += end - text;
        uint8_t *at = add(&c, text);
        if (at) starts[count++] = (Compute)at;
        else failed++;
    }
    if (mprotect(code, room, PROT_READ | PROT_EXEC)) return 1;
    __builtin___clear_cache((char *)code, (char *)c.code);
    uint64_t result = 0;
    for (int f = 0; f < count; f++)
        for (uint64_t i = 0; i < CALLS; i++) result = result * 31 + starts[f](i, result, i * i, 7);
    printf("%zu %d %zu %lu\n", letters, failed, (size_t)(c.code - code), (unsigned long)result);
    return 0;
}
