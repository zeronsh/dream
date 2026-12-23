#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>

#define STACK 65536
#define GUARD 4096

typedef struct Flow Flow;
struct Flow { void *mine, *caller; uint64_t value; int has, done; size_t index; void (*body)(Flow *, void *); void *with; char *room; };

void switch_to(void **save, void *to);
#if defined(__aarch64__)
__asm__(".text\n.p2align 4\n"
        ".globl switch_to\n.globl _switch_to\nswitch_to:\n_switch_to:\n"
        "stp x29, x30, [sp, -160]!\nstp x19, x20, [sp, 16]\nstp x21, x22, [sp, 32]\nstp x23, x24, [sp, 48]\nstp x25, x26, [sp, 64]\nstp x27, x28, [sp, 80]\n"
        "stp d8, d9, [sp, 96]\nstp d10, d11, [sp, 112]\nstp d12, d13, [sp, 128]\nstp d14, d15, [sp, 144]\n"
        "mov x9, sp\nstr x9, [x0]\nmov sp, x1\n"
        "ldp x19, x20, [sp, 16]\nldp x21, x22, [sp, 32]\nldp x23, x24, [sp, 48]\nldp x25, x26, [sp, 64]\nldp x27, x28, [sp, 80]\n"
        "ldp d8, d9, [sp, 96]\nldp d10, d11, [sp, 112]\nldp d12, d13, [sp, 128]\nldp d14, d15, [sp, 144]\n"
        "ldp x29, x30, [sp], 160\nret\n");
#else
__asm__(".text\n.p2align 4\n.globl switch_to\nswitch_to:\n"
        "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "mov %rsp, (%rdi)\nmov %rsi, %rsp\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\npop %rcx\njmp *%rcx\n");
#endif

static __thread Flow *starting;
static void enter(void) {
    Flow *f = starting;
    f->body(f, f->with);
    f->done = 1;
    for (;;) switch_to(&f->mine, f->caller);
}
static inline void give(Flow *f, uint64_t v) {
    f->value = v;
    f->has = 1;
    switch_to(&f->mine, f->caller);
}
static inline int next(Flow *f, uint64_t *v) {
    if (f->done) return 0;
    starting = f;
    switch_to(&f->caller, f->mine);
    *v = f->value;
    int has = f->has;
    f->has = 0;
    return has;
}

static char **pool;
static size_t pooled, pool_room;
static char *take_room(void) {
    if (pooled) return pool[--pooled];
    char *at = mmap(0, STACK + GUARD, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (at == MAP_FAILED || mprotect(at, GUARD, PROT_NONE)) exit(1);
    return at;
}
static void give_room(char *at) {
    if (pooled == pool_room) pool = realloc(pool, (pool_room = pool_room ? 2 * pool_room : 16) * sizeof *pool);
    pool[pooled++] = at;
}
static void begin(Flow *f, size_t index, void (*body)(Flow *, void *), void *with) {
    char *room = take_room();
    void **top = (void **)(room + STACK + GUARD);
#if defined(__aarch64__)
    top -= 20;
    top[1] = (void *)enter;
#else
    top -= 8;
    top[6] = (void *)enter;
#endif
    *f = (Flow){.mine = top, .body = body, .with = with, .room = room, .index = index};
}

typedef struct { uint32_t left, right; uint64_t value; } Node;
static Node *nodes;
static uint32_t count = 1;
static uint64_t seed = 12345;
static uint32_t plant(uint32_t depth) {
    if (!depth) return 0;
    uint32_t left = plant(depth - 1);
    seed = seed * 6364136223846793005u + 1442695040888963407u;
    uint32_t at = count++;
    nodes[at] = (Node){left, 0, seed >> 40};
    uint32_t right = plant(depth - 1);
    nodes[at].right = right;
    return at;
}
static void walk(uint32_t at, Flow *to) {
    if (!at) return;
    Node n = nodes[at];
    walk(n.left, to);
    give(to, n.value);
    walk(n.right, to);
}
static void walk_all(Flow *f, void *root) { walk(*(uint32_t *)root, f); }
static void turns(Flow *f, void *unused) {
    uint64_t mine = f->index;
    for (uint64_t i = 0; i < 5000; i++) {
        mine = mine * 31 + i;
        give(f, mine);
    }
}
static void one(Flow *f, void *value) { give(f, *(uint64_t *)value); }

int main(void) {
    nodes = calloc(1 << 17, sizeof *nodes);
    uint32_t root = plant(16);
    uint64_t sum = 0, v;
    for (int i = 0; i < 100; i++) {
        Flow f;
        begin(&f, 0, walk_all, &root);
        while (next(&f, &v)) sum = sum * 31 + v;
        give_room(f.room);
    }
    printf("%lu\n", (unsigned long)sum);

    Flow *all = malloc(1000 * sizeof *all);
    for (size_t i = 0; i < 1000; i++) begin(&all[i], i, turns, 0);
    uint64_t mixed = 0;
    for (int t = 0; t < 5000; t++)
        for (int i = 0; i < 1000; i++)
            if (next(&all[i], &v)) mixed ^= v;
    printf("%lu\n", (unsigned long)mixed);
    for (int i = 0; i < 1000; i++) give_room(all[i].room);

    uint64_t begun = 0;
    for (uint64_t i = 0; i < 300000; i++) {
        Flow f;
        begin(&f, 0, one, &i);
        if (next(&f, &v)) begun += v;
        give_room(f.room);
    }
    printf("%lu\n", (unsigned long)begun);
    return 0;
}
