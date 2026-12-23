#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define ITEMS 20000000ull
#define THIEVES 2

typedef struct {
    _Alignas(128) _Atomic uint64_t top;
    _Alignas(128) _Atomic uint64_t bottom;
    _Alignas(128) _Atomic uint64_t *items;
    uint64_t mask;
} Deque;

static inline int push(Deque *d, uint64_t item) {
    uint64_t b = atomic_load_explicit(&d->bottom, memory_order_relaxed);
    if (b - atomic_load_explicit(&d->top, memory_order_acquire) > d->mask) return 0;
    atomic_store_explicit(&d->items[b & d->mask], item, memory_order_relaxed);
    atomic_store_explicit(&d->bottom, b + 1, memory_order_release);
    return 1;
}
static inline int pop(Deque *d, uint64_t *item) {
    uint64_t b = atomic_load_explicit(&d->bottom, memory_order_relaxed) - 1;
    atomic_store_explicit(&d->bottom, b, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    uint64_t t = atomic_load_explicit(&d->top, memory_order_relaxed);
    if (t < b) {
        *item = atomic_load_explicit(&d->items[b & d->mask], memory_order_relaxed);
        return 1;
    }
    int found = 0;
    if (t == b) {
        *item = atomic_load_explicit(&d->items[b & d->mask], memory_order_relaxed);
        found = atomic_compare_exchange_strong_explicit(&d->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed);
    }
    atomic_store_explicit(&d->bottom, b + 1, memory_order_release);
    return found;
}
static inline int steal(Deque *d, uint64_t *item) {
    uint64_t t = atomic_load_explicit(&d->top, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    if (t >= atomic_load_explicit(&d->bottom, memory_order_acquire)) return 0;
    *item = atomic_load_explicit(&d->items[t & d->mask], memory_order_relaxed);
    return atomic_compare_exchange_strong_explicit(&d->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed);
}

static Deque work;
static _Alignas(128) atomic_int is_over;
static _Alignas(128) _Atomic uint64_t sum, count;

static void *thief(void *unused) {
    uint64_t mine = 0, seen = 0, x;
    for (;;) {
        if (steal(&work, &x)) { mine += x; seen++; }
        else if (atomic_load_explicit(&is_over, memory_order_acquire)) break;
    }
    sum += mine;
    count += seen;
    return 0;
}

int main(void) {
    work.top = work.bottom = 1;
    work.items = calloc(1 << 12, sizeof *work.items);
    work.mask = (1 << 12) - 1;
    pthread_t threads[THIEVES];
    for (int i = 0; i < THIEVES; i++) pthread_create(&threads[i], 0, thief, 0);
    uint64_t mine = 0, seen = 0, x;
    for (uint64_t i = 0; i < ITEMS; i++) {
        uint64_t item = i * i;
        while (!push(&work, item))
            if (pop(&work, &x)) { mine += x; seen++; }
        if (i % 3 == 0 && pop(&work, &x)) { mine += x; seen++; }
    }
    while (pop(&work, &x)) { mine += x; seen++; }
    atomic_store_explicit(&is_over, 1, memory_order_release);
    sum += mine;
    count += seen;
    for (int i = 0; i < THIEVES; i++) pthread_join(threads[i], 0);
    printf("%lu %lu\n", (unsigned long)sum, (unsigned long)count);
    return 0;
}
