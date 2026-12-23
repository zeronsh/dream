#include "vm.h"
#ifdef NONE
#define CC __attribute__((preserve_none))
#else
#define CC
#endif
typedef CC uint64_t (*H)(const uint32_t *pc, uint64_t *r, const uint32_t *code, const void *t, uint32_t i);
#define F(n) CC static uint64_t n(const uint32_t *pc, uint64_t *r, const uint32_t *code, const void *t, uint32_t i)
#define A (uint8_t)(i >> 8)
#define B (uint8_t)(i >> 16)
#define C (i >> 24)
#define NEXT { uint32_t j = *pc++; __attribute__((musttail)) return ((const H *)t)[(uint8_t)j](pc, r, code, t, j); }
F(add) { r[A] = r[B] + r[C]; NEXT }
F(sub) { r[A] = r[B] - r[C]; NEXT }
F(xor) { r[A] = r[B] ^ r[C]; NEXT }
F(addi) { r[A] = r[B] + (int8_t)C; NEXT }
F(shr) { r[A] = r[B] >> (C & 63); NEXT }
F(mul) { r[A] = r[B] * r[C]; NEXT }
F(jnz) { if (r[A] != 0) pc = code; NEXT }
F(jnzb) { if (__builtin_expect_with_probability(r[A] != 0, 1, 0.9)) { pc = code; NEXT } NEXT }
F(halt) { return r[2]; }
#ifdef BRANCH
#define J jnzb
#else
#define J jnz
#endif
static const H table[256] = { add, sub, xor, addi, shr, J, halt, mul };
int main(int n, char **v) { r[0] = strtoull(v[1], 0, 10); uint32_t j = program[0]; printf("%llu\n", (unsigned long long)table[(uint8_t)j](program + 1, r, program, table, j)); }
