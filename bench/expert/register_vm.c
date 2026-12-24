#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    LOAD, SMALL, MOVE, ADD, SUB, MUL, REM, ADD_SMALL, LESS, AT_MOST, SAME, JUMP, NEW, GET, SET, CALL, GIVE, FLOAT_ADD, FLOAT_MUL, FLOAT_OF, WHOLE
};
enum { WINDOW = 256, STACK = 1 << 16 };

typedef struct { uint8_t op, a, b, c; } Step;
typedef struct { const Step *steps; const int64_t *constants; } Function;
typedef struct { int64_t *items; size_t len; } Array;
typedef struct { uint32_t function, pc, base; } Frame;
typedef struct {
    const Function *functions;
    Array *arrays;
    size_t arrays_len, arrays_room;
    Frame *frames;
    size_t frames_len, frames_room;
    int64_t *stack;
} Machine;

#define S(op, a, b, c) { op, a, b, (uint8_t)(c) }
#define W(op, a, n) { op, a, (uint8_t)(n), (uint8_t)((n) >> 8) }

static const Step MAIN[] = {
    W(LOAD, 1, 0), S(CALL, 1, 1, 0), S(MOVE, 0, 1, 0), W(LOAD, 1, 1), S(CALL, 1, 2, 0), S(ADD, 0, 0, 1), W(LOAD, 1, 2), S(CALL, 1, 3, 0), S(ADD, 0, 0, 1),
    W(LOAD, 1, 3), S(CALL, 1, 4, 0), S(ADD, 0, 0, 1), S(GIVE, 0, 0, 0),
};
static const Step SIEVE[] = {
    S(NEW, 1, 0, 0), W(SMALL, 2, 2), W(SMALL, 3, 0), W(SMALL, 4, 1), W(SMALL, 6, 0), S(LESS, 2, 0, 0), W(JUMP, 0, 1), S(GIVE, 3, 0, 0), S(GET, 5, 1, 2),
    S(SAME, 5, 6, 0), W(JUMP, 0, 1), W(JUMP, 0, 8), S(ADD_SMALL, 3, 3, 1), S(MUL, 7, 2, 2), S(LESS, 7, 0, 0), W(JUMP, 0, 1), W(JUMP, 0, 3),
    S(SET, 1, 7, 4), S(ADD, 7, 7, 2), W(JUMP, 0, -6), S(ADD_SMALL, 2, 2, 1), W(JUMP, 0, -17),
};
static const Step FIB[] = {
    W(SMALL, 1, 2), S(LESS, 0, 1, 0), S(GIVE, 0, 0, 0), S(ADD_SMALL, 2, 0, -1), S(CALL, 2, 2, 0), S(ADD_SMALL, 3, 0, -2), S(CALL, 3, 2, 0),
    S(ADD, 0, 2, 3), S(GIVE, 0, 0, 0),
};
static const Step PRODUCT[] = {
    S(MUL, 1, 0, 0), S(NEW, 2, 1, 0), S(NEW, 3, 1, 0), W(SMALL, 4, 0), S(LESS, 4, 1, 0), W(JUMP, 0, 1), W(JUMP, 0, 7), S(FLOAT_OF, 5, 4, 0),
    S(SET, 2, 4, 5), S(SUB, 6, 1, 4), S(FLOAT_OF, 5, 6, 0), S(SET, 3, 4, 5), S(ADD_SMALL, 4, 4, 1), W(JUMP, 0, -10), W(SMALL, 4, 0),
    S(FLOAT_OF, 12, 4, 0), S(LESS, 4, 0, 0), W(JUMP, 0, 2), S(WHOLE, 0, 12, 0), S(GIVE, 0, 0, 0), W(SMALL, 5, 0), S(LESS, 5, 0, 0), W(JUMP, 0, 2),
    S(ADD_SMALL, 4, 4, 1), W(JUMP, 0, -9), W(SMALL, 6, 0), S(FLOAT_OF, 7, 6, 0), S(MUL, 8, 4, 0), S(MOVE, 9, 5, 0), S(LESS, 6, 0, 0), W(JUMP, 0, 3),
    S(FLOAT_ADD, 12, 12, 7), S(ADD_SMALL, 5, 5, 1), W(JUMP, 0, -13), S(GET, 10, 2, 8), S(GET, 11, 3, 9), S(FLOAT_MUL, 10, 10, 11), S(FLOAT_ADD, 7, 7, 10),
    S(ADD_SMALL, 8, 8, 1), S(ADD, 9, 9, 0), S(ADD_SMALL, 6, 6, 1), W(JUMP, 0, -13),
};
static const Step DIVISORS[] = {
    W(SMALL, 1, 1), W(SMALL, 2, 0), S(AT_MOST, 1, 0, 0), W(JUMP, 0, 1), S(GIVE, 2, 0, 0), S(MOVE, 3, 0, 0), S(MOVE, 4, 1, 0), W(SMALL, 5, 0),
    S(SAME, 4, 5, 0), W(JUMP, 0, 4), S(REM, 6, 3, 4), S(MOVE, 3, 4, 0), S(MOVE, 4, 6, 0), W(JUMP, 0, -6), S(ADD, 2, 2, 3), S(ADD_SMALL, 1, 1, 1),
    W(JUMP, 0, -15),
};
static const int64_t SIZES[] = { 2000000, 31, 130, 2000000 };
static const Function PROGRAM[] = { { MAIN, SIZES }, { SIEVE, 0 }, { FIB, 0 }, { PRODUCT, 0 }, { DIVISORS, 0 } };

static int16_t number(Step s) { return (int16_t)(s.b | s.c << 8); }
static double as_float(int64_t bits) { double x; memcpy(&x, &bits, 8); return x; }
static int64_t bits_of(double x) { int64_t bits; memcpy(&bits, &x, 8); return bits; }

__attribute__((noinline)) static bool run(Machine *m, uint32_t function, int64_t *result) {
    const Function *f = &m->functions[function];
    const Step *pc = f->steps;
    int64_t *r = m->stack;
    for (;;) {
        Step s = *pc++;
        switch (s.op) {
        case LOAD: r[s.a] = f->constants[number(s)]; break;
        case SMALL: r[s.a] = number(s); break;
        case MOVE: r[s.a] = r[s.b]; break;
        case ADD: r[s.a] = (int64_t)((uint64_t)r[s.b] + (uint64_t)r[s.c]); break;
        case SUB: r[s.a] = (int64_t)((uint64_t)r[s.b] - (uint64_t)r[s.c]); break;
        case MUL: r[s.a] = (int64_t)((uint64_t)r[s.b] * (uint64_t)r[s.c]); break;
        case REM:
            if (r[s.c] == 0) return false;
            r[s.a] = r[s.c] == -1 ? 0 : r[s.b] % r[s.c];
            break;
        case ADD_SMALL: r[s.a] = (int64_t)((uint64_t)r[s.b] + (uint64_t)(int64_t)(int8_t)s.c); break;
        case LESS: if (r[s.a] >= r[s.b]) pc++; break;
        case AT_MOST: if (r[s.a] > r[s.b]) pc++; break;
        case SAME: if (r[s.a] != r[s.b]) pc++; break;
        case JUMP: pc += number(s); break;
        case NEW: {
            int64_t count = r[s.b];
            if (count < 0) return false;
            if (m->arrays_len == m->arrays_room) {
                m->arrays_room = m->arrays_room ? 2 * m->arrays_room : 4;
                m->arrays = realloc(m->arrays, m->arrays_room * sizeof(Array));
            }
            m->arrays[m->arrays_len] = (Array){ calloc((size_t)count, 8), (size_t)count };
            r[s.a] = (int64_t)m->arrays_len++;
            break;
        }
        case GET: {
            if ((uint64_t)r[s.b] >= m->arrays_len) return false;
            Array from = m->arrays[r[s.b]];
            if ((uint64_t)r[s.c] >= from.len) return false;
            r[s.a] = from.items[r[s.c]];
            break;
        }
        case SET: {
            if ((uint64_t)r[s.a] >= m->arrays_len) return false;
            Array into = m->arrays[r[s.a]];
            if ((uint64_t)r[s.b] >= into.len) return false;
            into.items[r[s.b]] = r[s.c];
            break;
        }
        case CALL:
            if (r + s.a + WINDOW > m->stack + STACK) return false;
            if (m->frames_len == m->frames_room) {
                m->frames_room = m->frames_room ? 2 * m->frames_room : 16;
                m->frames = realloc(m->frames, m->frames_room * sizeof(Frame));
            }
            m->frames[m->frames_len++] = (Frame){ (uint32_t)(f - m->functions), (uint32_t)(pc - f->steps), (uint32_t)(r - m->stack) };
            f = &m->functions[s.b];
            pc = f->steps;
            r += s.a;
            break;
        case GIVE: {
            int64_t given = r[s.a];
            r[0] = given;
            if (m->frames_len == 0) {
                *result = given;
                return true;
            }
            Frame back = m->frames[--m->frames_len];
            f = &m->functions[back.function];
            pc = f->steps + back.pc;
            r = m->stack + back.base;
            break;
        }
        case FLOAT_ADD: r[s.a] = bits_of(as_float(r[s.b]) + as_float(r[s.c])); break;
        case FLOAT_MUL: r[s.a] = bits_of(as_float(r[s.b]) * as_float(r[s.c])); break;
        case FLOAT_OF: r[s.a] = bits_of((double)r[s.b]); break;
        case WHOLE: r[s.a] = (int64_t)as_float(r[s.b]); break;
        default: return false;
        }
    }
}

int main(void) {
    Machine m = { .functions = PROGRAM, .stack = calloc(STACK, 8) };
    int64_t n;
    printf("%ld\n", run(&m, 0, &n) ? n : -1);
}
