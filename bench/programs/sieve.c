#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

static size_t primes(size_t limit) {
    bool *composite = calloc(limit + 1, 1);
    size_t count = 0;
    for (size_t i = 2; i <= limit; i++) {
        if (composite[i]) continue;
        count++;
        for (size_t k = i * i; k <= limit; k += i) composite[k] = true;
    }
    free(composite);
    return count;
}

int main(int argc, char **argv) {
    size_t limit = argc > 1 ? strtoul(argv[1], 0, 10) : 20000000;
    printf("%zu\n", primes(limit));
}
