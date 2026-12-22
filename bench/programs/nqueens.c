#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t place(uint32_t all, uint32_t columns, uint32_t left, uint32_t right) {
    if (columns == all) return 1;
    uint32_t free = all & ~(columns | left | right);
    uint64_t found = 0;
    while (free) {
        uint32_t bit = free & -free;
        free ^= bit;
        found += place(all, columns | bit, (left | bit) << 1, (right | bit) >> 1);
    }
    return found;
}

int main(int argc, char **argv) {
    uint32_t n = argc > 1 ? strtoul(argv[1], 0, 10) : 13;
    printf("%lu\n", place((1u << n) - 1, 0, 0, 0));
}
