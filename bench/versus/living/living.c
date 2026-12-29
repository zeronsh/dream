#include <fcntl.h>
#include <malloc.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef MIMALLOC
#include "mimalloc.h"
#define malloc mi_malloc
#define calloc mi_calloc
#define realloc mi_realloc
#define free mi_free
#endif
#define NAME map
#define KEY_TY uint64_t
#define VAL_TY uint64_t
#ifdef MIMALLOC
#define MALLOC_FN mi_malloc
#define FREE_FN(p, size) mi_free(p)
#endif
#include "verstable.h"

static uint64_t next(uint64_t *state) { return *state = *state * 6364136223846793005u + 1442695040888963407u; }
static uint64_t roll(uint64_t *state, uint64_t sides) { return (next(state) >> 33) % sides; }

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static int by_size(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static void report(const char *name, uint32_t *each, size_t n, uint64_t from) {
    double total = (double)(now() - from);
    qsort(each, n, sizeof *each, by_size);
    printf("%s/mean %.3f ns\n", name, total / (double)n);
    printf("%s/one_in_1000 %u ns\n", name, each[n - 1 - n / 1000]);
    printf("%s/one_in_1000000 %u ns\n", name, each[n - 1 - n / 1000000]);
    printf("%s/worst %.1f us\n", name, each[n - 1] / 1000.0);
}

static void prepare(size_t bytes) {
#ifdef MIMALLOC
    if (mi_reserve_os_memory(bytes, 1, 1)) exit(1);
#endif
    mallopt(M_MMAP_THRESHOLD, 1 << 30);
    mallopt(M_TRIM_THRESHOLD, 1 << 30);
    volatile char *all = malloc(bytes);
    for (size_t i = 0; i < bytes; i += 4096) all[i] = 1;
    free((void *)all);
}

static uint32_t *slots(size_t n) {
    uint32_t *each = malloc(n * sizeof *each);
    for (size_t i = 0; i < n; i++) each[i] = 1;
    return each;
}

static void maps(void) {
    size_t n = 2000000;
    uint32_t *each = slots(n);
    map m;
    vt_init(&m);
    uint64_t dice = 1, from = now(), before = from;
    for (size_t i = 0; i < n; i++) {
        vt_insert(&m, next(&dice) >> 20, 1);
        uint64_t t = now();
        each[i] = (uint32_t)(t - before);
        before = t;
    }
    report("map_insert", each, n, from);
    if (!vt_size(&m)) puts("empty");
}

static void lists(const char *name) {
    size_t n = 4000000, len = 0, cap = 0;
    uint32_t *each = slots(n);
    uint64_t *list = 0, from = now(), before = from;
    for (size_t i = 0; i < n; i++) {
        if (len == cap) {
            cap = cap ? cap * 2 : 4;
            list = realloc(list, cap * sizeof *list);
        }
        list[len++] = before;
        uint64_t t = now();
        each[i] = (uint32_t)(t - before);
        before = t;
    }
    report(name, each, n, from);
    if (!list[0]) puts("empty");
}

static size_t size(uint64_t *dice) {
    if (roll(dice, 1000) == 0) return 65536 + roll(dice, 1 << 20);
    uint64_t kind = 16u << roll(dice, 9);
    return kind + roll(dice, kind);
}

static void allocs(const char *name) {
    size_t n = 2000000;
    uint32_t *each = slots(n);
    char **held = calloc(100000, sizeof *held);
    uint64_t dice = 7, from = now(), before = from;
    for (size_t i = 0; i < n; i++) {
        size_t at = roll(&dice, 100000);
        char *block = malloc(size(&dice));
        *(volatile char *)block = 1;
        free(held[at]);
        held[at] = block;
        uint64_t t = now();
        each[i] = (uint32_t)(t - before);
        before = t;
    }
    report(name, each, n, from);
}

static void sleeps(void) {
    uint32_t each[300];
    for (int i = 0; i < 300; i++) {
        struct timespec one = {0, 1000000};
        uint64_t before = now();
        nanosleep(&one, 0);
        each[i] = (uint32_t)(now() - before - 1000000);
    }
    qsort(each, 300, sizeof *each, by_size);
    printf("sleep_late/typical %.1f us\n", each[150] / 1000.0);
    printf("sleep_late/one_in_100 %.1f us\n", each[297] / 1000.0);
}

static char *block(uint64_t *dice, uint64_t round) {
    uint64_t kind = 16u << ((roll(dice, 5) + round) % 7);
    size_t n = kind + roll(dice, kind);
    return memset(malloc(n), 1, n);
}

static void resident(const char *name) {
    char text[100] = {0};
    int f = open("/proc/self/statm", O_RDONLY);
    if (read(f, text, 99) < 0) exit(1);
    close(f);
    printf("%s %.1f MB\n", name, strtod(strchr(text, ' '), 0) * 4096 / 1048576);
}

static void change(void) {
    uint64_t dice = 5;
    size_t n = 500000;
    char **held = malloc(n * sizeof *held);
    for (size_t i = 0; i < n; i++) held[i] = block(&dice, 0);
    resident("filled");
    uint64_t from = now();
    for (uint64_t round = 1; round <= 12; round++)
        for (int i = 0; i < 250000; i++) {
            size_t at = roll(&dice, n);
            char *fresh = block(&dice, round);
            free(held[at]);
            held[at] = fresh;
        }
    printf("change_time %.2f ns\n", (double)(now() - from) / 3e6);
    resident("after_change");
    for (size_t i = 0; i < n; i++)
        if (i % 10) free(held[i]);
    resident("a_tenth_kept");
    for (size_t i = 0; i < n; i += 10) free(held[i]);
    free(held);
    struct timespec wait = {0, 300000000};
    nanosleep(&wait, 0);
    resident("all_freed");
}

int main(int argc, char **argv) {
    const char *what = argc > 1 ? argv[1] : "";
    if (!strcmp(what, "map")) maps();
    else if (!strcmp(what, "list")) lists("list_push");
    else if (!strcmp(what, "alloc")) allocs("allocate_and_free");
    else if (!strcmp(what, "list_prepared")) prepare(64 << 20), lists("list_push_prepared");
    else if (!strcmp(what, "alloc_prepared")) prepare(384 << 20), allocs("allocate_and_free_prepared");
    else if (!strcmp(what, "sleep")) sleeps();
    else change();
}
