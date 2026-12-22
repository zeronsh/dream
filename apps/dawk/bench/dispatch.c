#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { MOVE, ADD, SUB, MUL, IF_LESS, IF_AT_MOST, JUMP, GET, PUT, CALL, RETURN, HALT };
enum { EMPTY, NUMBER, TEXT };

typedef struct { uint8_t kind; uint16_t a, b, c; } Op;
typedef struct { uint8_t kind; double number; } Cell;
typedef struct { size_t pc, base; } Frame;

static void fault(void) { fprintf(stderr, "fault\n"); exit(1); }

#ifdef CHECKED
#define IN(i, n) do { if (__builtin_expect((i) >= (n), 0)) fault(); } while (0)
#else
#define IN(i, n) do { } while (0)
#endif

static inline size_t at(uint16_t place, size_t base) {
    size_t low = place & 0x7fff;
    return place >= 0x8000 ? low + base : low;
}

static inline double number(const Cell *cells, size_t count, size_t i) {
    IN(i, count);
    if (__builtin_expect(cells[i].kind == NUMBER, 1)) return cells[i].number;
    if (cells[i].kind == EMPTY) return 0.0;
    fault();
    return 0.0;
}

static inline void put(Cell *cells, size_t count, size_t i, double x) {
    IN(i, count);
    cells[i].kind = NUMBER;
    cells[i].number = x;
}

#define N(place) number(cells, cell_count, at(place, base))
#define P(place, x) do { double value = (x); put(cells, cell_count, at(place, base), value); } while (0)

__attribute__((noinline))
double run(const Op *code, size_t op_count, Cell *cells, size_t cell_count, double *memory, size_t memory_count, Frame *frames, size_t frame_count, size_t start) {
    size_t pc = 0, base = start, depth = 0;
    Op op;
#ifdef GOTO
    static void *const places[] = { &&L_MOVE, &&L_ADD, &&L_SUB, &&L_MUL, &&L_IF_LESS, &&L_IF_AT_MOST, &&L_JUMP, &&L_GET, &&L_PUT, &&L_CALL, &&L_RETURN, &&L_HALT };
#define NEXT do { IN(pc, op_count); op = code[pc++]; goto *places[op.kind]; } while (0)
#define ON(name) L_##name:
    NEXT;
#else
#define NEXT break
#define ON(name) case name:
    for (;;) {
        IN(pc, op_count);
        op = code[pc++];
        switch (op.kind) {
#endif
    ON(MOVE) {
        size_t from = at(op.b, base), to = at(op.a, base);
        IN(from, cell_count);
        IN(to, cell_count);
        cells[to] = cells[from];
        NEXT;
    }
    ON(ADD) { P(op.a, N(op.b) + N(op.c)); NEXT; }
    ON(SUB) { P(op.a, N(op.b) - N(op.c)); NEXT; }
    ON(MUL) { P(op.a, N(op.b) * N(op.c)); NEXT; }
    ON(IF_LESS) { if (N(op.a) < N(op.b)) pc += (int16_t)op.c; NEXT; }
    ON(IF_AT_MOST) { if (N(op.a) <= N(op.b)) pc += (int16_t)op.c; NEXT; }
    ON(JUMP) { pc += (int16_t)op.a; NEXT; }
    ON(GET) {
        int64_t i = (int64_t)N(op.b);
        if (i < 0 || (size_t)i >= memory_count) fault();
        P(op.a, memory[i]);
        NEXT;
    }
    ON(PUT) {
        int64_t i = (int64_t)N(op.a);
        if (i < 0 || (size_t)i >= memory_count) fault();
        memory[i] = N(op.b);
        NEXT;
    }
    ON(CALL) {
        if (depth >= frame_count) fault();
        frames[depth].pc = pc;
        frames[depth].base = base;
        depth++;
        base = at(op.a, base);
        pc += (int16_t)op.b;
        NEXT;
    }
    ON(RETURN) {
        size_t from = at(op.a, base);
        IN(from, cell_count);
        IN(base, cell_count);
        cells[base] = cells[from];
        if (depth == 0) fault();
        depth--;
        pc = frames[depth].pc;
        base = frames[depth].base;
        NEXT;
    }
    ON(HALT) { return N(op.a); }
#ifndef GOTO
        default: __builtin_unreachable();
        }
    }
#endif
}

#define F(n) (0x8000 + (n))
#define B(n) ((uint16_t)(int16_t)(n))

static const Op LOOP[] = { {MUL, 0, 0, 3}, {ADD, 0, 0, 1}, {ADD, 1, 1, 4}, {IF_LESS, 1, 2, B(-4)}, {HALT, 0} };
static const Op CALLS[] = { {MOVE, F(0), 2}, {CALL, F(0), 1}, {HALT, F(0)}, {IF_LESS, F(0), 5, 6}, {SUB, F(1), F(0), 4}, {CALL, F(1), B(-3)}, {SUB, F(2), F(0), 5}, {CALL, F(2), B(-5)}, {ADD, F(0), F(1), F(2)}, {RETURN, F(0)}, {RETURN, F(0)} };
static const Op SORT[] = { {MOVE, 0, 4}, {GET, 6, 0}, {SUB, 7, 0, 4}, {JUMP, 3}, {ADD, 9, 7, 4}, {PUT, 9, 8}, {SUB, 7, 7, 4}, {IF_LESS, 7, 1, 2}, {GET, 8, 7}, {IF_LESS, 6, 8, B(-6)}, {ADD, 9, 7, 4}, {PUT, 9, 6}, {ADD, 0, 0, 4}, {IF_LESS, 0, 2, B(-13)}, {HALT, 0} };

static void timed(const char *name, const Op *code, size_t count, double size, size_t digits) {
    size_t cell_count = 4096, memory_count = 16384, frame_count = 256;
    Cell *cells = calloc(cell_count, sizeof(Cell));
    double *memory = calloc(memory_count, sizeof(double));
    Frame *frames = calloc(frame_count, sizeof(Frame));
    cells[2] = (Cell){NUMBER, size};
    cells[3] = (Cell){NUMBER, 0.5};
    cells[4] = (Cell){NUMBER, 1.0};
    cells[5] = (Cell){NUMBER, 2.0};
    uint64_t random = 12345;
    for (size_t i = 0; i < memory_count; i++) {
        random = random * 6364136223846793005u + 1442695040888963407u;
        memory[i] = (double)(random >> 40);
    }
    struct timespec from, to;
    clock_gettime(CLOCK_MONOTONIC, &from);
    double answer = run(code, count, cells, cell_count, memory, memory_count, frames, frame_count, 16);
    clock_gettime(CLOCK_MONOTONIC, &to);
    printf("%s %.17g %.17g %f\n", name, answer, memory[digits], (to.tv_sec - from.tv_sec) * 1e3 + (to.tv_nsec - from.tv_nsec) / 1e6);
}

int main(void) {
    timed("loop", LOOP, sizeof LOOP / sizeof *LOOP, 100000000.0, 0);
    timed("calls", CALLS, sizeof CALLS / sizeof *CALLS, 35.0, 0);
    timed("sort", SORT, sizeof SORT / sizeof *SORT, 12000.0, 6000);
}
