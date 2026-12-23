#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CC __attribute__((preserve_none))
#define COLD __attribute__((noinline, cold))
#define JUMP __attribute__((musttail)) return
#define INT 0xfffe000000000000ull
#define OFFSET 0x0002000000000000ull
#define NOT_CELL 0xfffe000000000002ull
#define UNDEFINED 0x0aull
#define FUNCTION 1u
#define NONE 0xffffffffu
typedef uint64_t Value;
typedef struct Step Step; typedef struct Heap Heap; typedef struct Cell Cell; typedef struct Frame Frame;
typedef CC Value (*Run)(Step *at, Value *r, Frame *f, Heap *h, uint64_t tag);
struct Step { Run run; int32_t k; uint32_t shape, slot; uint8_t a, b, c; };
struct Cell { uint32_t shape, marked; Step *code; Value slots[6]; };
struct Frame { Step *back; Value *r; };
typedef struct { uint32_t count, names[6], ways, next[6][2]; } Shape;
struct Heap { Cell *cells, **pending; size_t count; uint32_t free; Value *stack; size_t highest; Value *limit; Shape shapes[64]; size_t used; Value functions[16]; size_t collections; };
#define HANDLER(n) CC static Value n(Step *at, Value *r, Frame *f, Heap *h, uint64_t tag)
#define GO(to) do { Step *t_ = (to); JUMP t_->run(t_, r, f, h, tag); } while (0)
#define NEXT GO(at + 1)
static inline Value of_int(int32_t x) { return INT | (uint32_t)x; }
static inline Value of_double(double x) { uint64_t b; memcpy(&b, &x, 8); return b + OFFSET; }
static inline double to_double(Value v) { v -= OFFSET; double x; memcpy(&x, &v, 8); return x; }
#define IS_INT(v) ((v) >= tag)
#define INTS(a, b) (((a) & (b)) >= tag)
#define IS_NUMBER(v) (((v) & tag) != 0)
#define IS_CELL(v) (((v) & NOT_CELL) == 0)
#define DOUBLES(a, b) (!IS_INT(a) && !IS_INT(b) && IS_NUMBER(a) && IS_NUMBER(b))
static void panic(const char *s) { fprintf(stderr, "%s\n", s); exit(1); }
static double number(Value v) { if (v >= INT) return (int32_t)v; if (v & INT) return to_double(v); panic("a number is needed"); return 0; }
COLD static Value calculate(int how, Value a, Value b) { double x = number(a), y = number(b); return of_double(how == 0 ? x + y : how == 1 ? x - y : x * y); }
COLD static int is_less(Value a, Value b) { return number(a) < number(b); }
static void mark(Heap *h, Value v, size_t *top) { if (IS_CELL(v)) { Cell *c = (Cell *)v; if (!c->marked) { c->marked = 1; h->pending[(*top)++] = c; } } }
COLD static void collect(Heap *h, Value *r, int live) {
  size_t top = 0, n = (r - h->stack) + live;
  for (int i = 0; i < 16; i++) mark(h, h->functions[i], &top);
  for (size_t i = 0; i < n; i++) mark(h, h->stack[i], &top);
  for (size_t i = n; i < h->highest; i++) h->stack[i] = UNDEFINED;
  while (top) { Cell *c = h->pending[--top]; if (c->shape == FUNCTION) continue; for (int i = 0; i < 6; i++) mark(h, c->slots[i], &top); }
  uint32_t free = NONE;
  for (size_t i = h->count; i-- > 0;) { Cell *c = &h->cells[i]; if (c->marked) c->marked = 0; else { c->shape = free; free = i; } }
  h->free = free; h->collections++; if (free == NONE) panic("no room");
}
static inline Cell *allocate(Heap *h, Value *r, int live) {
  if (__builtin_expect(h->free >= h->count, 0)) collect(h, r, live);
  Cell *c = &h->cells[h->free]; h->free = c->shape; c->shape = 0; c->marked = 0; c->code = 0; for (int i = 0; i < 6; i++) c->slots[i] = UNDEFINED; return c;
}
static uint32_t slot_of(Heap *h, uint32_t shape, uint32_t name) { Shape *s = &h->shapes[shape]; for (uint32_t i = 0; i < s->count; i++) if (s->names[i] == name) return i; return NONE; }
COLD static Value find(Heap *h, Value v, uint32_t name, Step *at) { if (!IS_CELL(v)) panic("no object"); Cell *c = (Cell *)v; uint32_t s = slot_of(h, c->shape, name); if (s == NONE) return UNDEFINED; at->shape = c->shape; at->slot = s; return c->slots[s]; }
COLD static void place(Heap *h, Value v, uint32_t name, Value value, Step *at) {
  if (!IS_CELL(v)) panic("no object"); Cell *c = (Cell *)v; uint32_t s = slot_of(h, c->shape, name);
  if (s != NONE) { at->shape = c->shape; at->slot = s; c->slots[s] = value; return; }
  Shape *old = &h->shapes[c->shape]; uint32_t to = NONE;
  for (uint32_t i = 0; i < old->ways; i++) if (old->next[i][0] == name) to = old->next[i][1];
  if (to == NONE) { if (h->used == 64 || old->count == 6 || old->ways == 6) panic("too many properties"); to = h->used++; h->shapes[to] = (Shape){ .count = old->count + 1 }; memcpy(h->shapes[to].names, old->names, sizeof old->names); h->shapes[to].names[old->count] = name; old->next[old->ways][0] = name; old->next[old->ways++][1] = to; }
  c->shape = to; c->slots[h->shapes[to].count - 1] = value;
}
HANDLER(load) { r[at->a] = of_int(at->k); NEXT; }
HANDLER(load_double) { r[at->a] = of_double(at->k / 65536.0); NEXT; }
HANDLER(load_undefined) { r[at->a] = UNDEFINED; NEXT; }
HANDLER(load_function) { r[at->a] = h->functions[at->k & 15]; NEXT; }
HANDLER(copy) { r[at->a] = r[at->b]; NEXT; }
#define ARITHMETIC(n, how, builtin, op, more) HANDLER(n) { Value a = r[at->b], b = r[at->c]; int32_t s; \
  if (INTS(a, b) && !builtin((int32_t)a, (int32_t)b, &s) more) { r[at->a] = of_int(s); NEXT; } \
  if (DOUBLES(a, b)) { r[at->a] = of_double(to_double(a) op to_double(b)); NEXT; } \
  r[at->a] = calculate(how, a, b); NEXT; }
ARITHMETIC(add, 0, __builtin_sadd_overflow, +, )
ARITHMETIC(sub, 1, __builtin_ssub_overflow, -, )
ARITHMETIC(mul, 2, __builtin_smul_overflow, *, && s != 0)
HANDLER(add_small) { Value a = r[at->b]; int32_t s; if (IS_INT(a) && !__builtin_sadd_overflow((int32_t)a, (int8_t)at->c, &s)) { r[at->a] = of_int(s); NEXT; } r[at->a] = calculate(0, a, of_int((int8_t)at->c)); NEXT; }
#define JUMPS GO((Step *)((char *)at + (int64_t)at->k * (int64_t)sizeof(Step)))
HANDLER(jump) { JUMPS; }
HANDLER(unless_less) { Value a = r[at->a], b = r[at->b]; if (__builtin_expect(INTS(a, b), 1) ? (int32_t)a < (int32_t)b : is_less(a, b)) NEXT; JUMPS; }
HANDLER(if_less) { Value a = r[at->a], b = r[at->b]; if (__builtin_expect(INTS(a, b), 1) ? (int32_t)a < (int32_t)b : is_less(a, b)) JUMPS; NEXT; }
HANDLER(if_undefined) { if (r[at->a] == UNDEFINED) JUMPS; NEXT; }
HANDLER(get) { Value v = r[at->b]; if (IS_CELL(v) && ((Cell *)v)->shape == at->shape) { r[at->a] = ((Cell *)v)->slots[at->slot]; NEXT; } r[at->a] = find(h, v, at->k, at); NEXT; }
HANDLER(set) { Value v = r[at->a]; if (IS_CELL(v) && ((Cell *)v)->shape == at->shape) { ((Cell *)v)->slots[at->slot] = r[at->b]; NEXT; } place(h, v, at->k, r[at->b], at); NEXT; }
HANDLER(object) { r[at->a] = (Value)allocate(h, r, at->b); NEXT; }
HANDLER(call) { Value v = r[at->a]; if (!IS_CELL(v) || ((Cell *)v)->shape != FUNCTION || r >= h->limit) panic("no function, or calls nested too deeply"); f++; f->back = at + 1; f->r = r; r += at->a; GO(((Cell *)v)->code); }
HANDLER(give_back) { Value v = r[at->a]; Step *to = f->back; Value *up = f->r; f--; r[0] = v; r = up; GO(to); }
HANDLER(halt) { return r[1]; }
static void define(Heap *h, int index, const Step *code, size_t n) { Step *to = malloc(n * sizeof(Step)); memcpy(to, code, n * sizeof(Step)); Cell *c = allocate(h, h->stack, 0); c->shape = FUNCTION; c->code = to; h->functions[index] = (Value)c; }
#define S(run, a, b, c, k) { run, k, NONE, 0, a, b, c }
#define DEFINE(i, ...) { static const Step code[] = { __VA_ARGS__ }; define(h, i, code, sizeof code / sizeof *code); }
enum { X = 1, Y, LEFT, RIGHT };
int main(int argc, char **argv) {
  Heap *h = calloc(1, sizeof *h); h->count = 100000; h->cells = malloc(h->count * sizeof(Cell)); h->pending = malloc(h->count * 8);
  for (size_t i = 0; i < h->count; i++) h->cells[i] = (Cell){ .shape = i + 1 < h->count ? i + 1 : NONE };
  h->highest = 100000; h->stack = malloc(h->highest * 8); for (size_t i = 0; i < h->highest; i++) h->stack[i] = UNDEFINED; h->limit = h->stack + h->highest - 256; h->used = 2;
  for (int i = 0; i < 16; i++) h->functions[i] = UNDEFINED;
  DEFINE(0, S(load, 2, 0, 0, 2), S(unless_less, 1, 2, 0, 2), S(give_back, 1, 0, 0, 0), S(load_function, 3, 0, 0, 0), S(add_small, 4, 1, 255, 0), S(call, 3, 0, 0, 0), S(load_function, 4, 0, 0, 0), S(add_small, 5, 1, 254, 0), S(call, 4, 0, 0, 0), S(add, 3, 3, 4, 0), S(give_back, 3, 0, 0, 0))
  DEFINE(1, S(object, 2, 3, 0, 0), S(load, 3, 0, 0, 0), S(set, 2, 3, 0, X), S(set, 2, 3, 0, Y), S(load, 4, 0, 0, 0), S(load, 7, 0, 0, 0), S(unless_less, 4, 1, 0, 9), S(get, 5, 2, 0, X), S(add_small, 5, 5, 1, 0), S(set, 2, 5, 0, X), S(get, 6, 2, 0, Y), S(sub, 6, 4, 6, 0), S(set, 2, 6, 0, Y), S(add_small, 4, 4, 1, 0), S(if_less, 4, 1, 0, -7), S(get, 5, 2, 0, X), S(get, 6, 2, 0, Y), S(add, 5, 5, 6, 0), S(give_back, 5, 0, 0, 0))
  DEFINE(2, S(load, 2, 0, 0, 0), S(load_double, 3, 0, 0, 0), S(load_double, 4, 0, 0, 0), S(load_double, 8, 0, 0, -32768), S(load_double, 9, 0, 0, 6553), S(mul, 5, 3, 3, 0), S(mul, 6, 4, 4, 0), S(mul, 7, 3, 4, 0), S(sub, 5, 5, 6, 0), S(add, 3, 5, 8, 0), S(add, 7, 7, 7, 0), S(add, 4, 7, 9, 0), S(add_small, 2, 2, 1, 0), S(if_less, 2, 1, 0, -8), S(add, 3, 3, 4, 0), S(give_back, 3, 0, 0, 0))
  DEFINE(3, S(object, 2, 3, 0, 0), S(load, 3, 0, 0, 1), S(if_less, 1, 3, 0, 10), S(load_function, 4, 0, 0, 3), S(add_small, 5, 1, 255, 0), S(call, 4, 0, 0, 0), S(set, 2, 4, 0, LEFT), S(load_function, 5, 0, 0, 3), S(add_small, 6, 1, 255, 0), S(call, 5, 0, 0, 0), S(set, 2, 5, 0, RIGHT), S(give_back, 2, 0, 0, 0), S(load_undefined, 4, 0, 0, 0), S(set, 2, 4, 0, LEFT), S(set, 2, 4, 0, RIGHT), S(give_back, 2, 0, 0, 0))
  DEFINE(4, S(get, 2, 1, 0, LEFT), S(if_undefined, 2, 0, 0, 9), S(load_function, 3, 0, 0, 4), S(copy, 4, 2, 0, 0), S(call, 3, 0, 0, 0), S(load_function, 4, 0, 0, 4), S(get, 5, 1, 0, RIGHT), S(call, 4, 0, 0, 0), S(add, 3, 3, 4, 0), S(give_back, 3, 0, 0, 0), S(load, 3, 0, 0, 1), S(give_back, 3, 0, 0, 0))
  DEFINE(5, S(load, 2, 0, 0, 0), S(load, 3, 0, 0, 0), S(load_function, 5, 0, 0, 4), S(load_function, 6, 0, 0, 3), S(load, 7, 0, 0, 12), S(call, 6, 0, 0, 0), S(call, 5, 0, 0, 0), S(add, 3, 3, 5, 0), S(add_small, 2, 2, 1, 0), S(if_less, 2, 1, 0, -7), S(give_back, 3, 0, 0, 0))
  static const Step last = S(halt, 0, 0, 0, 0); (void)jump;
  int which = !strcmp(argv[1], "calls") ? 0 : !strcmp(argv[1], "properties") ? 1 : !strcmp(argv[1], "doubles") ? 2 : 5;
  Frame *f = calloc(100000, sizeof(Frame)); f->back = (Step *)&last; f->r = h->stack; Value *r = h->stack + 1; r[1] = of_int(atoi(argv[2])); (void)argc;
  Step *at = ((Cell *)h->functions[which])->code; Value v = at->run(at, r, f, h, INT);
  if (v >= INT) printf("%d %zu\n", (int32_t)v, h->collections); else printf("%.6f %zu\n", number(v), h->collections);
}
