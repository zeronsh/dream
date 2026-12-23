#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CC __attribute__((preserve_none))
struct Op;
typedef CC uint64_t (*Run)(const struct Op *at, uint64_t *r, const struct Op *code, uint64_t turns, uint64_t last);
struct Op { Run run; uint8_t k[8]; };
#define HANDLER(name) CC static uint64_t name(const struct Op *at, uint64_t *r, const struct Op *code, uint64_t turns, uint64_t last)
#define GO(to) { const struct Op *t = (to); __attribute__((musttail)) return t->run(t, r, code, turns, last); }
#define ADD(i) last = r[at->k[i]] = r[at->k[i + 1]] + r[at->k[i + 2]];
#define MIX(i) last = r[at->k[i]] ^= r[at->k[i + 1]];
#define SUM(i) last = r[at->k[i]] += r[at->k[i + 1]];
#define MIX_LAST(i) last = r[at->k[i]] ^= last;
#define SUM_LAST(i) last = r[at->k[i]] += last;
#define COPIES_4(X) X(0) X(1) X(2) X(3)
#define COPIES_8(X) COPIES_4(X) X(4) X(5) X(6) X(7)
#define COPIES_24(X) COPIES_8(X) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15) X(16) X(17) X(18) X(19) X(20) X(21) X(22) X(23)
#define NOTHING(n) HANDLER(nothing_##n) { GO(at + 1) }
#define ADDS(n) HANDLER(add_##n) { ADD(0) GO(at + 1) }
#define ONES(n) HANDLER(mix_##n) { MIX(0) GO(at + 1) } HANDLER(sum_##n) { SUM(0) GO(at + 1) }
#define ONES_LAST(n) HANDLER(mix_last_##n) { MIX_LAST(0) GO(at + 1) } HANDLER(sum_last_##n) { SUM_LAST(0) GO(at + 1) }
#define TWOS(n) HANDLER(add_mix_##n) { ADD(0) MIX(3) GO(at + 1) } HANDLER(sum_add_##n) { SUM(0) ADD(2) GO(at + 1) } HANDLER(mix_sum_##n) { MIX(0) SUM(2) GO(at + 1) }
#define TWOS_LAST(n) HANDLER(add_mix_last_##n) { ADD(0) MIX_LAST(3) GO(at + 1) } HANDLER(sum_add_last_##n) { SUM_LAST(0) ADD(1) GO(at + 1) } HANDLER(mix_sum_last_##n) { MIX_LAST(0) SUM_LAST(1) GO(at + 1) }
#define THREES(n) HANDLER(three_##n) { ADD(0) MIX(3) SUM(5) GO(at + 1) } HANDLER(three_last_##n) { ADD(0) MIX_LAST(3) SUM_LAST(4) GO(at + 1) }
COPIES_24(NOTHING) COPIES_24(ADDS) COPIES_8(ONES) COPIES_8(ONES_LAST) COPIES_4(TWOS) COPIES_4(TWOS_LAST) COPIES_8(THREES)
HANDLER(back) { if (!turns) return r[4]; turns--; GO(code) }
#define A(n) nothing_##n,
#define B(n) add_##n,
#define C(n) add_##n, mix_##n, sum_##n,
#define D(n) add_mix_##n, sum_add_##n, mix_sum_##n,
#define E(n) three_##n,
#define F(n) add_##n, mix_last_##n, sum_last_##n,
#define G(n) add_mix_last_##n, sum_add_last_##n, mix_sum_last_##n,
#define H(n) three_last_##n,
#define SAME(n) nothing_0,
#define SAME_ADD(n) add_0,
#define SAME_ONES(n) add_0, mix_0, sum_0,
static const struct { const char *name; int count, last; Run runs[24]; } programs[] = {
  { "nothing_shared", 24, 0, { COPIES_24(SAME) } }, { "nothing", 24, 0, { COPIES_24(A) } }, { "adds_shared", 24, 0, { COPIES_24(SAME_ADD) } }, { "adds", 24, 0, { COPIES_24(B) } },
  { "ones_shared", 24, 0, { COPIES_8(SAME_ONES) } }, { "ones", 24, 0, { COPIES_8(C) } }, { "twos", 12, 0, { COPIES_4(D) } }, { "threes", 8, 0, { COPIES_8(E) } },
  { "ones_last", 24, 1, { COPIES_8(F) } }, { "twos_last", 12, 1, { COPIES_4(G) } }, { "threes_last", 8, 1, { COPIES_8(H) } },
};
int main(int n, char **v) {
  static struct Op code[25]; static uint64_t r[256];
  for (int i = 0; i < 256; i++) r[i] = i;
  for (size_t p = 0; p < sizeof programs / sizeof *programs; p++) if (!strcmp(programs[p].name, v[1])) {
    int k = 0, count = programs[p].count, last = programs[p].last;
    for (int i = 0; i < count; i++) {
      int at = 0; code[i].run = programs[p].runs[i];
      for (int j = 0; j < 24 / count; j++, k++) {
        uint8_t a = k / 3 % 4 * 4 + 1, *to = code[i].k;
        if (k % 3 == 0) to[at++] = a, to[at++] = a, to[at++] = a + 1;
        else if (k % 3 == 1) { to[at++] = a + 2; if (!last) to[at++] = a; }
        else { to[at++] = a + 3; if (!last) to[at++] = a + 2; }
      }
    }
    code[count].run = back;
    printf("%llu\n", (unsigned long long)code[0].run(code, r, code, strtoull(v[2], 0, 10), 0));
  }
}
