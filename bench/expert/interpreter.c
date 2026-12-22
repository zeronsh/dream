#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MOVI, MOV, JEQI, ANDI, JZ, MULI, ADDI, JMP, SHRI, JLT, XOR, ADD, HALT };
#define INS(op, a, b, c) ((uint32_t)(op) | (uint32_t)(a) << 8 | (uint32_t)(uint8_t)(b) << 16 | (uint32_t)(uint8_t)(c) << 24)

static const uint32_t PROGRAM[] = {
    INS(MOVI, 1, 1, 0), INS(MOV, 2, 1, 0), INS(JEQI, 2, 1, 9), INS(ANDI, 3, 2, 1), INS(JZ, 3, 0, 3), INS(MULI, 2, 2, 3),
    INS(ADDI, 2, 2, 1), INS(JMP, 0, 0, 1), INS(SHRI, 2, 2, 1), INS(ADDI, 4, 4, 1), INS(XOR, 5, 5, 2), INS(JMP, 0, 0, -10),
    INS(ADDI, 1, 1, 1), INS(ADD, 6, 6, 5), INS(JLT, 1, 0, -14), INS(HALT, 0, 0, 0),
};

__attribute__((noinline)) static uint64_t run(const uint32_t *pc, uint64_t *r) {
    static const void *const go[] = { &&movi, &&mov, &&jeqi, &&andi, &&jz, &&muli, &&addi, &&jmp, &&shri, &&jlt, &&xor_, &&add, &&halt };
    uint32_t w;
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
shri: r[A] = r[B] >> C; NEXT;
jlt: if (r[A] < r[B]) pc += SC; NEXT;
xor_: r[A] = r[B] ^ r[C]; NEXT;
add: r[A] = r[B] + r[C]; NEXT;
halt: return r[4] ^ r[6];
}

int main(int argc, char **argv) {
    uint64_t r[256] = {0};
    r[0] = argc > 1 ? strtoull(argv[1], 0, 10) : 200000;
    printf("%lu\n", run(PROGRAM, r));
}
