#include "vm.h"
__attribute__((noinline)) static uint64_t run(const uint32_t *code, uint64_t *r) {
  uint64_t pc = 0;
  for (;;) {
    uint32_t i = code[pc++]; uint8_t a = i >> 8, b = i >> 16, c = i >> 24;
    switch ((uint8_t)i) {
      case ADD: r[a] = r[b] + r[c]; break;
      case SUB: r[a] = r[b] - r[c]; break;
      case XOR: r[a] = r[b] ^ r[c]; break;
      case ADDI: r[a] = r[b] + (int8_t)c; break;
      case SHR: r[a] = r[b] >> (c & 63); break;
      case MUL: r[a] = r[b] * r[c]; break;
      case JNZ: if (r[a] != 0) pc = 0; break;
      default: return r[2];
    }
  }
}
int main(int n, char **v) { r[0] = strtoull(v[1], 0, 10); printf("%llu\n", (unsigned long long)run(program, r)); }
