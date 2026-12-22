#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MOST 31
typedef struct Node Node;
struct Node { uint64_t keys[MOST]; uint64_t values[MOST]; uint16_t count; uint16_t leaf; Node *kids[]; };
static Node *make(int leaf) {
    Node *n = malloc(sizeof(Node) + (leaf ? 0 : (MOST + 1) * sizeof(Node *)));
    n->count = 0; n->leaf = leaf;
    return n;
}
static inline int rank(const Node *n, uint64_t key) {
    int c = n->count, r = 0;
    for (int i = 0; i < c; i++) r += n->keys[i] < key;
    return r;
}
static void split(Node *p, int at) {
    Node *n = p->kids[at], *r = make(n->leaf);
    int half = MOST / 2;
    r->count = MOST - half - 1;
    memcpy(r->keys, n->keys + half + 1, r->count * 8);
    memcpy(r->values, n->values + half + 1, r->count * 8);
    if (!n->leaf) memcpy(r->kids, n->kids + half + 1, (r->count + 1) * 8);
    n->count = half;
    memmove(p->keys + at + 1, p->keys + at, (p->count - at) * 8);
    memmove(p->values + at + 1, p->values + at, (p->count - at) * 8);
    memmove(p->kids + at + 2, p->kids + at + 1, (p->count - at) * 8);
    p->keys[at] = n->keys[half]; p->values[at] = n->values[half]; p->kids[at + 1] = r;
    p->count++;
}
static void insert(Node **root, uint64_t key, uint64_t value) {
    if ((*root)->count == MOST) { Node *r = make(0); r->kids[0] = *root; *root = r; split(r, 0); }
    Node *n = *root;
    for (;;) {
        int i = rank(n, key);
        if (i < n->count && n->keys[i] == key) { n->values[i] += value; return; }
        if (n->leaf) {
            memmove(n->keys + i + 1, n->keys + i, (n->count - i) * 8);
            memmove(n->values + i + 1, n->values + i, (n->count - i) * 8);
            n->keys[i] = key; n->values[i] = value; n->count++;
            return;
        }
        if (n->kids[i]->count == MOST) {
            split(n, i);
            if (key == n->keys[i]) { n->values[i] += value; return; }
            if (key > n->keys[i]) i++;
        }
        n = n->kids[i];
    }
}
static const uint64_t *find(const Node *n, uint64_t key) {
    for (;;) {
        int i = rank(n, key);
        if (i < n->count && n->keys[i] == key) return &n->values[i];
        if (n->leaf) return 0;
        n = n->kids[i];
    }
}
int main(int argc, char **argv) {
    uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    Node *root = make(1);
    uint64_t s = 11, hits = 0, sum = 0;
    for (uint64_t i = 0; i < n; i++) { s = s * 6364136223846793005ull + 1442695040888963407ull; insert(&root, s >> 43, i); }
    for (uint64_t i = 0; i < 2 * n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        const uint64_t *v = find(root, s >> 43);
        if (v) { hits++; sum += *v; }
    }
    printf("%lu %lu\n", hits, sum);
}
