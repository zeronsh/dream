#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SIZE 1024
static struct {
    _Alignas(64) _Atomic uint64_t head; uint64_t seen_tail;
    _Alignas(64) _Atomic uint64_t tail; uint64_t seen_head;
    _Alignas(64) uint64_t items[SIZE];
} ring;
static uint64_t total;

static void *produce(void *arg) {
    uint64_t tail = 0;
    (void)arg;
    for (uint64_t i = 0; i < total; i++) {
        while (tail - ring.seen_head == SIZE) {
            ring.seen_head = atomic_load_explicit(&ring.head, memory_order_acquire);
            if (tail - ring.seen_head == SIZE) __builtin_ia32_pause();
        }
        ring.items[tail & (SIZE - 1)] = i * 3;
        tail++;
        atomic_store_explicit(&ring.tail, tail, memory_order_release);
    }
    return 0;
}

static struct {
    _Alignas(64) _Atomic int64_t top;
    _Alignas(64) _Atomic int64_t bottom;
    _Alignas(64) _Atomic uint64_t items[SIZE];
} deque;
static _Atomic int done;

static void push(uint64_t x) {
    int64_t b = atomic_load_explicit(&deque.bottom, memory_order_relaxed);
    atomic_store_explicit(&deque.items[b & (SIZE - 1)], x, memory_order_relaxed);
    atomic_store_explicit(&deque.bottom, b + 1, memory_order_release);
}
static int pop(uint64_t *x) {
    int64_t b = atomic_load_explicit(&deque.bottom, memory_order_relaxed) - 1;
    atomic_store_explicit(&deque.bottom, b, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t t = atomic_load_explicit(&deque.top, memory_order_relaxed);
    if (t > b) { atomic_store_explicit(&deque.bottom, b + 1, memory_order_relaxed); return 0; }
    *x = atomic_load_explicit(&deque.items[b & (SIZE - 1)], memory_order_relaxed);
    if (t < b) return 1;
    int won = atomic_compare_exchange_strong_explicit(&deque.top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed);
    atomic_store_explicit(&deque.bottom, b + 1, memory_order_relaxed);
    return won;
}
static int steal(uint64_t *x) {
    int64_t t = atomic_load_explicit(&deque.top, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&deque.bottom, memory_order_acquire);
    if (t >= b) return 0;
    *x = atomic_load_explicit(&deque.items[t & (SIZE - 1)], memory_order_relaxed);
    return atomic_compare_exchange_strong_explicit(&deque.top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed);
}
static void *thief(void *arg) {
    uint64_t sum = 0, x;
    (void)arg;
    while (!atomic_load_explicit(&done, memory_order_acquire)) {
        if (steal(&x)) sum += x; else for (int i = 0; i < 64; i++) __builtin_ia32_pause();
    }
    return (void *)sum;
}

int main(int argc, char **argv) {
    total = argc > 1 ? strtoull(argv[1], 0, 10) : 8000000;
    pthread_t p;
    pthread_create(&p, 0, produce, 0);
    uint64_t sum = 0, head = 0;
    for (uint64_t i = 0; i < total; i++) {
        while (ring.seen_tail == head) {
            ring.seen_tail = atomic_load_explicit(&ring.tail, memory_order_acquire);
            if (ring.seen_tail == head) __builtin_ia32_pause();
        }
        sum = sum * 5 + ring.items[head & (SIZE - 1)];
        head++;
        atomic_store_explicit(&ring.head, head, memory_order_release);
    }
    pthread_join(p, 0);
    printf("%lu\n", sum);
    pthread_create(&p, 0, thief, 0);
    uint64_t mine = 0, x;
    for (uint64_t i = 0; i < total / 8; i++) {
        for (int k = 0; k < 8; k++) push(i * 8 + k);
        while (pop(&x)) mine += x;
    }
    atomic_store_explicit(&done, 1, memory_order_release);
    void *theirs;
    pthread_join(p, &theirs);
    printf("%lu\n", mine + (uint64_t)theirs);
}
