#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Node { struct Node *next[3]; uint32_t seen, weight; } Node;

int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 2000000;
    Node *nodes = malloc(n * sizeof(Node));
    uint64_t s = 99;
    for (size_t i = 0; i < n; i++) {
        for (int k = 0; k < 3; k++) {
            s = s * 6364136223846793005ull + 1442695040888963407ull;
            nodes[i].next[k] = &nodes[(uint64_t)((unsigned __int128)s * n >> 64)];
        }
        nodes[i].seen = 0;
        nodes[i].weight = s >> 50;
    }
    Node **line = malloc((n + 16) * sizeof(Node *));
    uint64_t total = 0, reached = 0;
    for (uint32_t round = 1; round <= 3; round++) {
        size_t first = 0, last = 0;
        nodes[round].seen = round;
        line[last++] = &nodes[round];
        while (first < last) {
            if (first + 16 < last) __builtin_prefetch(line[first + 16]);
            if (first + 6 < last) for (int k = 0; k < 3; k++) __builtin_prefetch(line[first + 6]->next[k]);
            Node *x = line[first++];
            total += x->weight ^ round;
            for (int k = 0; k < 3; k++) {
                Node *y = x->next[k];
                if (y->seen != round) { y->seen = round; line[last++] = y; }
            }
        }
        reached += last;
    }
    printf("%lu %lu\n", reached, total);
}
