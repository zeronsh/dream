#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { NUMBER, NAME, UNARY, BINARY, CHOICE };
typedef struct Node Node;
struct Node {
    uint8_t kind, op;
    uint32_t name;
    union { int64_t number; Node *one; struct { Node *a, *b, *c; }; };
};
static char *at, *end;
static void *take(size_t size) {
    if ((size_t)(end - at) < size) { at = malloc(1 << 22); end = at + (1 << 22); }
    void *p = at; at += size; return p;
}
static uint64_t seed;
static uint32_t draw(void) { seed = seed * 6364136223846793005ull + 1442695040888963407ull; return seed >> 40; }

static Node *grow(int depth) {
    uint32_t r = draw();
    if (depth == 0 || (r & 15) == 0) {
        Node *n = take(16);
        if (r & 16) { n->kind = NUMBER; n->number = r >> 8 & 15; } else { n->kind = NAME; n->name = r >> 8 & 7; }
        return n;
    }
    if ((r & 15) == 1) { Node *n = take(16); n->kind = UNARY; n->one = grow(depth - 1); return n; }
    if ((r & 15) < 4) {
        Node *n = take(32); n->kind = CHOICE;
        n->a = grow(depth - 1); n->b = grow(depth - 1); n->c = grow(depth - 1);
        return n;
    }
    Node *n = take(24); n->kind = BINARY; n->op = r >> 6 & 3;
    n->a = grow(depth - 1); n->b = grow(depth - 1);
    return n;
}
static int64_t apply(uint8_t op, int64_t a, int64_t b) {
    switch (op) { case 0: return a + b; case 1: return a - b; case 2: return a * b; default: return a ^ b; }
}
static Node *fold(Node *n) {
    switch (n->kind) {
    case UNARY: {
        Node *a = fold(n->one);
        if (a->kind == NUMBER) { n->kind = NUMBER; n->number = -a->number; } else n->one = a;
        return n;
    }
    case BINARY: {
        Node *a = fold(n->a), *b = fold(n->b);
        if (a->kind == NUMBER && b->kind == NUMBER) { n->kind = NUMBER; n->number = apply(n->op, a->number, b->number); }
        else { n->a = a; n->b = b; }
        return n;
    }
    case CHOICE: {
        Node *a = fold(n->a), *b = fold(n->b), *c = fold(n->c);
        if (a->kind == NUMBER) return a->number ? b : c;
        n->a = a; n->b = b; n->c = c;
        return n;
    }
    default: return n;
    }
}
static int64_t eval(const Node *n, const int64_t *names) {
    switch (n->kind) {
    case NUMBER: return n->number;
    case NAME: return names[n->name];
    case UNARY: return -eval(n->one, names);
    case BINARY: { int64_t a = eval(n->a, names), b = eval(n->b, names); return apply(n->op, a, b); }
    default: return eval(n->a, names) ? eval(n->b, names) : eval(n->c, names);
    }
}
int main(int argc, char **argv) {
    int rounds = argc > 1 ? atoi(argv[1]) : 12;
    seed = 7;
    Node *root = grow(19);
    int64_t names[8] = {1, 2, 3, 4, 5, 6, 7, 8}, sum = 0;
    for (int i = 0; i < rounds; i++) { names[i & 7] += i; sum += eval(root, names); }
    root = fold(root);
    for (int i = 0; i < rounds; i++) { names[i & 7] -= 3; sum ^= eval(root, names); }
    printf("%ld\n", sum);
}
