#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NONE 0xffffffffu

typedef struct {
    uint32_t left, right;
} Node;

typedef struct {
    Node *at;
    size_t len, cap;
} Nodes;

static uint32_t build(Nodes *nodes, uint32_t depth) {
    Node node = {NONE, NONE};
    if (depth > 0) {
        node.left = build(nodes, depth - 1);
        node.right = build(nodes, depth - 1);
    }
    if (nodes->len == nodes->cap) {
        nodes->cap = nodes->cap ? nodes->cap * 2 : 4;
        nodes->at = realloc(nodes->at, nodes->cap * sizeof(Node));
    }
    nodes->at[nodes->len++] = node;
    return nodes->len - 1;
}

static uint32_t count(const Node *nodes, uint32_t at) {
    Node n = nodes[at];
    return n.left == NONE ? 1 : 1 + count(nodes, n.left) + count(nodes, n.right);
}

static uint32_t tree(uint32_t depth) {
    Nodes nodes = {0};
    uint32_t root = build(&nodes, depth);
    uint32_t total = count(nodes.at, root);
    free(nodes.at);
    return total;
}

int main(int argc, char **argv) {
    uint32_t deepest = argc > 1 ? strtoul(argv[1], 0, 10) : 18;
    printf("stretch tree of depth %u: %u\n", deepest + 1, tree(deepest + 1));
    Nodes long_lived = {0};
    uint32_t root = build(&long_lived, deepest);
    for (uint32_t depth = 4; depth <= deepest; depth += 2) {
        uint32_t rounds = 1u << (deepest - depth + 4), total = 0;
        for (uint32_t i = 0; i < rounds; i++) total += tree(depth);
        printf("%u trees of depth %u: %u\n", rounds, depth, total);
    }
    printf("long lived tree of depth %u: %u\n", deepest, count(long_lived.at, root));
    free(long_lived.at);
}
