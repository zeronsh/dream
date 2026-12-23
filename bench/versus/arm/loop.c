#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    unsigned long turns = strtoul(argv[1], NULL, 10), room[2] = { 1, 2 };
    __asm__ volatile(
        ".balign 16\n"
        "1: ldr x9, [%1]\n"
        "ldp x10, x11, [%1]\n"
        "str x9, [%1]\n"
        "add x9, x9, #1\n"
        "fadd d16, d16, d17\n"
        "add v18.4s, v18.4s, v19.4s\n"
        "subs %0, %0, #1\n"
        "b.ne 1b\n"
        : "+r"(turns) : "r"(room) : "x9", "x10", "x11", "v16", "v18", "cc", "memory");
    printf("%lu\n", turns);
    return 0;
}
