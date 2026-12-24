#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <semaphore.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { ROUNDS = 10, CROWDS = 50, CROWD = 1000, TURNS = 20000, TRIPS = 20000, MIXED = 5000, LATE = 5000, ROOM = 1 << 16 };
typedef struct { void (*run)(uint64_t); uint64_t with; } Work;
static Work queue[ROOM];
static unsigned from, upto;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t some = PTHREAD_COND_INITIALIZER, done = PTHREAD_COND_INITIALIZER;
static atomic_int left;
static uint64_t micro;
static uint64_t waited[LATE], begun[LATE];
static atomic_int over;

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

__attribute__((noinline)) static uint64_t compute(uint64_t rounds) {
    uint64_t x = rounds | 1;
    for (uint64_t i = 0; i < rounds; i++) x = x * 6364136223846793005ull + 1442695040888963407ull;
    return x;
}

static void put(void (*run)(uint64_t), uint64_t with) {
    atomic_fetch_add(&left, 1);
    pthread_mutex_lock(&lock);
    queue[upto++ % ROOM] = (Work){run, with};
    pthread_mutex_unlock(&lock);
    pthread_cond_signal(&some);
}

static void *work(void *none) {
    for (;;) {
        pthread_mutex_lock(&lock);
        while (from == upto) pthread_cond_wait(&some, &lock);
        Work w = queue[from++ % ROOM];
        pthread_mutex_unlock(&lock);
        w.run(w.with);
        if (atomic_fetch_sub(&left, 1) == 1) {
            pthread_mutex_lock(&lock);
            pthread_cond_signal(&done);
            pthread_mutex_unlock(&lock);
        }
    }
    return none;
}

static void wait_for_all(void) {
    pthread_mutex_lock(&lock);
    while (atomic_load(&left)) pthread_cond_wait(&done, &lock);
    pthread_mutex_unlock(&lock);
}

static void measure(const char *name, int count, void (*body)(int), int with) {
    uint64_t first = 0, best = -1;
    for (int i = 0; i < ROUNDS; i++) {
        uint64_t t = now();
        body(with);
        t = now() - t;
        if (!i) first = t;
        if (t < best) best = t;
    }
    printf("%-28sfirst %10.1f  best %10.1f ns\n", name, (double)first / count, (double)best / count);
}
static void nothing(uint64_t x) { (void)x; }
static void spend(uint64_t rounds) { if (!compute(rounds)) abort(); }
static void later(uint64_t i) { waited[i] = now() - begun[i]; }
static void again(uint64_t rounds) { spend(rounds); if (!atomic_load(&over)) put(again, rounds); }
static void *turns(void *none) { for (int i = 0; i < TURNS; i++) sched_yield(); return none; }
static sem_t there, back;
static void *echo(void *none) { for (int i = 0; i < TRIPS; i++) { sem_wait(&there); sem_post(&back); } return none; }
static int by_size(const void *a, const void *b) { uint64_t x = *(uint64_t *)a, y = *(uint64_t *)b; return (x > y) - (x < y); }

static void crowds(int cores) {
    (void)cores;
    for (int i = 0; i < CROWDS; i++) {
        for (int k = 0; k < CROWD; k++) put(nothing, 0);
        wait_for_all();
    }
}

static void switches(int cores) {
    pthread_t t[1024];
    for (int i = 0; i < 4 * cores; i++) pthread_create(&t[i], 0, turns, 0);
    for (int i = 0; i < 4 * cores; i++) pthread_join(t[i], 0);
}

static void trip(int cores) {
    (void)cores;
    pthread_t t;
    sem_init(&there, 0, 0);
    sem_init(&back, 0, 0);
    pthread_create(&t, 0, echo, 0);
    for (int i = 0; i < TRIPS; i++) { sem_post(&there); sem_wait(&back); }
    pthread_join(t, 0);
}

static void uneven(int cores) {
    (void)cores;
    for (int i = 0; i < MIXED; i++) put(spend, i % 100 == 0 ? 2000 * micro : 5 * micro);
    wait_for_all();
}

int main(int argc, char **argv) {
    int cores = argc > 1 ? atoi(argv[1]) : 4;
    const char *part = argc > 2 ? argv[2] : "";
    uint64_t least = -1;
    for (int i = 0; i < 20; i++) {
        uint64_t t = now();
        spend(1000000);
        t = now() - t;
        if (t < least) least = t;
    }
    micro = 1000000000 / least;
    pthread_t t[256];
    for (int i = 0; i < cores; i++) pthread_create(&t[i], 0, work, 0);
    if (!*part || !strcmp(part, "crowd")) measure("spawn from one task", CROWDS * CROWD, crowds, cores);
    if (!*part || !strcmp(part, "switch")) measure("switch, times cores", 4 * TURNS, switches, cores);
    if (!*part || !strcmp(part, "trip")) measure("round trip of two tasks", TRIPS, trip, cores);
    if (!*part || !strcmp(part, "mixed")) measure("few long and many short", 1000, uneven, cores);
    if (*part && strcmp(part, "late")) return 0;
    for (int i = 0; i < 2 * cores; i++) put(again, 3000 * micro);
    for (int i = 0; i < LATE; i++) {
        usleep(200);
        begun[i] = now();
        put(later, i);
    }
    atomic_store(&over, 1);
    wait_for_all();
    qsort(waited, LATE, 8, by_size);
    printf("%-28sp50 %.1f  p99 %.1f  p99.9 %.1f us\n", "begins beside long ones", waited[LATE / 2] / 1e3, waited[LATE * 99 / 100] / 1e3, waited[LATE * 999 / 1000] / 1e3);
}
