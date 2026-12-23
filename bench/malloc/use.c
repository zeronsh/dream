#define _GNU_SOURCE
#include <malloc.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static void die(const char *what) {
    fprintf(stderr, "wrong: %s\n", what);
    _exit(1);
}

typedef struct Tree {
    struct Tree *left, *right;
} Tree;

static Tree *grow(int depth) {
    Tree *t = malloc(sizeof *t);
    t->left = depth ? grow(depth - 1) : NULL;
    t->right = depth ? grow(depth - 1) : NULL;
    return t;
}

static long fell(Tree *t) {
    if (!t) return 0;
    long n = 1 + fell(t->left) + fell(t->right);
    free(t);
    return n;
}

static void *trees(void *unused) {
    Tree *kept = grow(18);
    long n = 0;
    for (int i = 0; i < 600; i++) n += fell(grow(12));
    n += fell(kept);
    if (n != 600L * 8191 + 524287) die("trees");
    return NULL;
}

enum { PLACES = 16384 };

static size_t some_size(uint64_t r) {
    unsigned k = r & 1023;
    r >>= 10;
    if (k < 800) return 8 + r % 248;
    if (k < 1000) return 256 + r % 3840;
    if (k < 1022) return 4096 + r % 61440;
    return 65536 + r % 1000000;
}

static void *mixed(void *seed) {
    uint64_t s = 88172645463325252ull + (uintptr_t)seed * 7919;
    char **a = calloc(PLACES, sizeof *a);
    for (long i = 0; i < 6000000; i++) {
        uint64_t r = next(&s);
        char **p = &a[r % PLACES];
        free(*p);
        size_t n = some_size(r >> 14);
        *p = malloc(n);
        (*p)[0] = (char)i;
        (*p)[n - 1] = (char)i;
    }
    for (int i = 0; i < PLACES; i++) free(a[i]);
    free(a);
    return NULL;
}

enum { SHARED = 4096 };
static _Atomic(char *) shared[SHARED];

static void *given_away(void *seed) {
    uint64_t s = 88172645463325252ull + (uintptr_t)seed * 7919;
    for (long i = 0; i < 6000000; i++) {
        uint64_t r = next(&s);
        size_t n = 16 + (r >> 20) % 240;
        char *mine = malloc(n);
        *(size_t *)mine = n;
        char *old = atomic_exchange_explicit(&shared[r % SHARED], mine, memory_order_acq_rel);
        if (old && *(size_t *)old - 16 >= 240) die("given_away");
        free(old);
    }
    return NULL;
}

static void *growing(void *seed) {
    uint64_t s = 88172645463325252ull + (uintptr_t)seed * 7919;
    for (int i = 0; i < 40000; i++) {
        size_t limit = 64 + next(&s) % 40000, room = 16, n = 0;
        char *p = malloc(room);
        while (n < limit) {
            if (n + 16 > room) p = realloc(p, room = room * 3 / 2 + 16);
            memset(p + n, (int)n, 16);
            n += 16;
        }
        if (p[0] != 0 || p[16] != 16) die("growing");
        free(p);
    }
    return NULL;
}

static void *checked(void *seed) {
    enum { N = 3000 };
    uint64_t s = 88172645463325252ull + (uintptr_t)seed * 7919;
    unsigned char *a[N] = {0};
    size_t size[N] = {0};
    for (long i = 0; i < 1500000; i++) {
        uint64_t r = next(&s);
        int k = r % N;
        size_t n = (r >> 60) ? 1 + some_size(r >> 14) % 9000 : some_size(r >> 14);
        if ((r >> 40 & 0xfffff) == 7) n = 3000000;
        if (a[k]) {
            unsigned char v = (unsigned char)(k * 31 + size[k]);
            if (malloc_usable_size(a[k]) < size[k]) die("usable size");
            for (size_t j = 0; j < size[k]; j += 1 + size[k] / 40)
                if (a[k][j] != v) die("content");
            if (a[k][size[k] - 1] != v) die("content at the end");
        }
        size_t old = size[k];
        switch (r >> 50 & 7) {
        case 0:
        case 1:
            a[k] = realloc(a[k], n);
            for (size_t j = 0; old && j < old && j < n; j += 1 + old / 40)
                if (a[k][j] != (unsigned char)(k * 31 + old)) die("realloc");
            break;
        case 2:
            free(a[k]);
            a[k] = calloc(1, n);
            for (size_t j = 0; j < n; j++)
                if (a[k][j]) die("calloc");
            break;
        case 3: {
            free(a[k]);
            size_t align = 16ull << (r >> 54 & 15);
            if (posix_memalign((void **)&a[k], align, n)) die("posix_memalign");
            if ((uintptr_t)a[k] % align) die("align");
            break;
        }
        default:
            free(a[k]);
            a[k] = malloc(n);
        }
        if (n >= 16 && (uintptr_t)a[k] % 16) die("align of 16");
        size[k] = n;
        memset(a[k], (int)(k * 31 + n), n);
        if ((r >> 30 & 7) == 0) {
            size_t m = 16 + (r >> 20) % 240;
            unsigned char *mine = malloc(m);
            memset(mine, (int)m, m);
            mine[0] = (unsigned char)m;
            char *old_one = atomic_exchange(&shared[r % SHARED], (char *)mine);
            if (old_one && old_one[15] != old_one[0]) die("shared");
            free(old_one);
        }
    }
    for (int k = 0; k < N; k++) free(a[k]);
    return NULL;
}

static void *short_lived(void *unused) {
    void *a[200];
    for (int i = 0; i < 200; i++) a[i] = malloc(100 + i);
    for (int i = 0; i < 200; i += 2) free(a[i]);
    for (int i = 1; i < 200; i += 2) free(a[i]);
    return NULL;
}

static long most_memory(void) {
    FILE *f = fopen("/proc/self/status", "r");
    char line[200];
    long k = 0;
    while (fgets(line, sizeof line, f)) sscanf(line, "VmHWM: %ld", &k);
    fclose(f);
    return k;
}

int main(int argc, char **argv) {
    static const struct {
        const char *name;
        void *(*run)(void *);
    } all[] = {{"trees", trees},     {"mixed", mixed},     {"given_away", given_away},
               {"growing", growing}, {"checked", checked}, {"short_lived", short_lived}};
    int threads = atoi(argv[2]);
    for (unsigned i = 0; i < sizeof all / sizeof *all; i++) {
        if (strcmp(all[i].name, argv[1])) continue;
        for (int round = 0; round < (all[i].run == short_lived ? 2000 : 1); round++) {
            pthread_t t[64];
            for (long k = 0; k < threads; k++) pthread_create(&t[k], NULL, all[i].run, (void *)(k + 1));
            for (int k = 0; k < threads; k++) pthread_join(t[k], NULL);
        }
        printf("%ld\n", most_memory());
        return 0;
    }
    return 2;
}
