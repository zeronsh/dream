#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Block { struct Block *next; } Block;
static Block *lists[17];
static char *at, *end;
static inline void *take(uint32_t class) {
    Block *b = lists[class];
    if (b) { lists[class] = b->next; return b; }
    size_t size = class * 16;
    if ((size_t)(end - at) < size) abort();
    void *p = at; at += size; return p;
}
static inline void give(void *p, uint32_t class) { Block *b = p; b->next = lists[class]; lists[class] = b; }

#define HELD 4096
int main(int argc, char **argv) {
    uint64_t turns = argc > 1 ? strtoull(argv[1], 0, 10) : 40000000;
    size_t room = 1 << 24;
    at = malloc(room); end = at + room;
    static uint64_t *held[HELD];
    static uint32_t classes[HELD];
    uint64_t s = 3, sum = 0;
    for (uint64_t t = 0; t < turns; t++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint32_t i = s >> 52, class = 1 + (s >> 40 & 15);
        uint64_t *p = held[i];
        if (p) { sum += p[0] ^ p[1]; give(p, classes[i]); }
        p = take(class);
        p[0] = t; p[1] = s;
        held[i] = p; classes[i] = class;
    }
    char *base = at;
    for (uint64_t t = 0; t < turns; t++) {
        if ((t & 1023) == 0) at = base - 65536;
        uint64_t *p = (uint64_t *)at;
        at += 16 + (t & 3) * 16;
        p[0] = t; p[1] = sum;
        sum = (sum << 1 | sum >> 63) + *(volatile uint64_t *)p;
    }
    printf("%lu\n", sum);
}
