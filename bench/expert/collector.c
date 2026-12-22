#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t Value;
typedef struct Object { uint32_t marked; uint32_t kind; Value slots[4]; } Object;
#define TAG 0xfffc000000000000ull
#define NIL 0xfff8000000000001ull
static inline int is_object(Value v) { return (v & TAG) == TAG; }
static inline Object *object(Value v) { return (Object *)(v & 0xffffffffffffull); }
static inline Value of_object(Object *o) { return TAG | (uint64_t)o; }
static inline Value of_double(double d) { Value v; memcpy(&v, &d, 8); return v; }
static inline double to_double(Value v) { double d; memcpy(&d, &v, 8); return d; }

typedef struct { Object *cells; size_t count; Object *free; Object **stack; size_t collections, live; } Heap;
#define ROOTS 4096
static Value roots[ROOTS];

static inline void push(Object ***top, Value v) {
    if (is_object(v)) {
        Object *o = object(v);
        if (!o->marked) { o->marked = 1; *(*top)++ = o; }
    }
}

__attribute__((noinline)) static void collect(Heap *h) {
    Object **top = h->stack;
    for (size_t i = 0; i < ROOTS; i++) push(&top, roots[i]);
    while (top != h->stack) {
        Object *o = *--top;
        for (int k = 0; k < 4; k++) push(&top, o->slots[k]);
    }
    Object *free = 0;
    size_t live = 0;
    for (Object *o = h->cells + h->count; o-- != h->cells;) {
        if (o->marked) { o->marked = 0; live++; }
        else { o->kind = 0; o->slots[0] = (Value)free; free = o; }
    }
    h->free = free;
    h->live += live;
    h->collections++;
}

static inline Object *allocate(Heap *h, uint32_t kind) {
    if (__builtin_expect(!h->free, 0)) {
        collect(h);
        if (!h->free) abort();
    }
    Object *o = h->free;
    h->free = (Object *)o->slots[0];
    o->marked = 0;
    o->kind = kind;
    for (int k = 0; k < 4; k++) o->slots[k] = NIL;
    return o;
}

int main(int argc, char **argv) {
    uint64_t turns = argc > 1 ? strtoull(argv[1], 0, 10) : 12000000;
    Heap h = { malloc(400000 * sizeof(Object)), 400000, 0, malloc(400000 * sizeof(Object *)), 0, 0 };
    for (size_t i = h.count; i-- > 0;) { h.cells[i].marked = 0; h.cells[i].slots[0] = (Value)h.free; h.free = &h.cells[i]; }
    for (size_t i = 0; i < ROOTS; i++) roots[i] = NIL;
    uint64_t s = 12345;
    double sum = 0;
    for (uint64_t t = 0; t < turns; t++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint32_t a = s >> 40 & (ROOTS - 1), b = s >> 52;
        Object *o = allocate(&h, 1);
        o->slots[0] = of_double((double)(t & 1023));
        if (t & 7) o->slots[1] = roots[a];
        Value other = roots[b];
        if ((s >> 36 & 15) == 0 && is_object(other)) {
            Object *p = object(other);
            p->slots[2] = of_object(o);
            o->slots[3] = other;
            if (!is_object(p->slots[0])) sum += to_double(p->slots[0]);
        }
        roots[a] = of_object(o);
    }
    printf("%.0f %zu %zu\n", sum, h.collections, h.live);
}
