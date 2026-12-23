#include "vm.h"
#define CC __attribute__((preserve_none))
struct I; typedef CC uint64_t (*H)(const struct I *pc, uint64_t *r, const struct I *code);
struct I { H run; uint32_t a, b, c, pad; };
#define F(n) CC static uint64_t n(const struct I *pc, uint64_t *r, const struct I *code)
#define NEXT { pc++; __attribute__((musttail)) return pc->run(pc, r, code); }
#define R(x) (*(uint64_t *)((char *)r + x))
F(add) { R(pc->a) = R(pc->b) + R(pc->c); NEXT }
F(sub) { R(pc->a) = R(pc->b) - R(pc->c); NEXT }
F(xor) { R(pc->a) = R(pc->b) ^ R(pc->c); NEXT }
F(addi) { R(pc->a) = R(pc->b) + (int32_t)pc->c; NEXT }
F(shr) { R(pc->a) = R(pc->b) >> (pc->c & 63); NEXT }
F(mul) { R(pc->a) = R(pc->b) * R(pc->c); NEXT }
F(jnz) { if (__builtin_expect_with_probability(R(pc->a) != 0, 1, 0.9)) { pc = code; __attribute__((musttail)) return pc->run(pc, r, code); } NEXT }
F(halt) { return r[2]; }
static const H table[256] = { add, sub, xor, addi, shr, jnz, halt, mul };
int main(int n, char **v) { static struct I code[16]; for (int i = 0; i < 9; i++) { uint32_t w = program[i]; uint8_t o = w; code[i].run = table[o]; code[i].a = (uint8_t)(w >> 8) * 8; code[i].b = (uint8_t)(w >> 16) * 8; code[i].c = o == ADDI ? (int8_t)(w >> 24) : o == SHR ? w >> 24 : (w >> 24) * 8; }
  r[0] = strtoull(v[1], 0, 10); printf("%llu\n", (unsigned long long)code[0].run(code, r, code)); }
