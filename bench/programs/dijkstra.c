#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t to, cost;
} Edge;

typedef struct {
    uint64_t distance;
    uint32_t node;
} Entry;

typedef struct {
    Entry *at;
    size_t len, cap;
} Heap;

static int before(Entry a, Entry b) {
    return a.distance != b.distance ? a.distance < b.distance : a.node < b.node;
}

static void push(Heap *h, Entry e) {
    if (h->len == h->cap) {
        h->cap = h->cap ? h->cap * 2 : 16;
        h->at = realloc(h->at, h->cap * sizeof(Entry));
    }
    size_t i = h->len++;
    while (i > 0) {
        size_t parent = (i - 1) / 2;
        if (!before(e, h->at[parent])) break;
        h->at[i] = h->at[parent];
        i = parent;
    }
    h->at[i] = e;
}

static Entry pop(Heap *h) {
    Entry top = h->at[0], last = h->at[--h->len];
    size_t i = 0;
    for (;;) {
        size_t child = 2 * i + 1;
        if (child >= h->len) break;
        if (child + 1 < h->len && before(h->at[child + 1], h->at[child])) child++;
        if (!before(h->at[child], last)) break;
        h->at[i] = h->at[child];
        i = child;
    }
    h->at[i] = last;
    return top;
}

int main(int argc, char **argv) {
    size_t nodes = argc > 1 ? strtoul(argv[1], 0, 10) : 200000, degree = 6, len = 0;
    uint32_t *first = malloc((nodes + 1) * sizeof(uint32_t));
    Edge *edges = malloc(nodes * degree * sizeof(Edge));
    uint64_t state = 17;
    for (size_t node = 0; node < nodes; node++) {
        first[node] = len;
        for (size_t k = 0; k < degree; k++) {
            state = state * 6364136223846793005u + 1442695040888963407u;
            size_t to = k == 0 ? (node + 1) % nodes : (state >> 33) % nodes;
            edges[len++] = (Edge){to, (uint32_t)(state >> 20) % 1000 + 1};
        }
    }
    first[nodes] = len;
    uint64_t *best = malloc(nodes * sizeof(uint64_t)), sum = 0, furthest = 0;
    for (size_t start = 0; start < 3; start++) {
        memset(best, 0xff, nodes * sizeof(uint64_t));
        Heap todo = {0};
        best[start] = 0;
        push(&todo, (Entry){0, start});
        while (todo.len) {
            Entry e = pop(&todo);
            if (e.distance > best[e.node]) continue;
            for (uint32_t i = first[e.node]; i < first[e.node + 1]; i++) {
                uint64_t through = e.distance + edges[i].cost;
                if (through < best[edges[i].to]) {
                    best[edges[i].to] = through;
                    push(&todo, (Entry){through, edges[i].to});
                }
            }
        }
        free(todo.at);
        for (size_t i = 0; i < nodes; i++) {
            sum += best[i];
            if (best[i] > furthest) furthest = best[i];
        }
    }
    printf("%lu %lu\n", sum, furthest);
    free(best);
    free(edges);
    free(first);
}
