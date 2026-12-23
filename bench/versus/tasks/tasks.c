#include <string.h>
#include <sched.h>
#define main tasks_alone
#include "../../tasks/tasks.c"
#undef main

#define THREADS 8
#define SPINS 20000

static uint64_t mix(uint64_t x, int turns) {
    for (int i = 0; i < turns; i++) {
        x = x * 6364136223846793005u + 1442695040888963407u;
        x ^= x >> 29;
    }
    return x;
}

static uint64_t collatz(uint64_t x) {
    uint64_t steps = 0;
    for (; x != 1; steps++) x = x & 1 ? 3 * x + 1 : x >> 1;
    return steps;
}

typedef uint64_t (*Part)(const uint64_t *, size_t);
static struct {
    _Alignas(64) atomic_uint turn;
    _Alignas(64) atomic_size_t next;
    _Alignas(64) atomic_uint busy;
    _Alignas(64) atomic_ullong sum;
    const uint64_t *items;
    size_t count, grain;
    Part part;
} crew;

static void help(void) {
    uint64_t mine_sum = 0;
    for (size_t at; (at = atomic_fetch_add(&crew.next, crew.grain)) < crew.count;)
        mine_sum += crew.part(crew.items + at, crew.count - at < crew.grain ? crew.count - at : crew.grain);
    atomic_fetch_add(&crew.sum, mine_sum);
}

static void *member(void *_) {
    for (unsigned seen = 0;;) {
        for (int i = 0; atomic_load(&crew.turn) == seen; i++) {
            if (i < SPINS) __builtin_ia32_pause();
            else syscall(SYS_futex, &crew.turn, FUTEX_WAIT_PRIVATE, seen, 0, 0, 0);
        }
        seen++;
        help();
        atomic_fetch_sub(&crew.busy, 1);
    }
    return _;
}

static uint64_t spread(const uint64_t *items, size_t count, size_t grain, Part part) {
    crew.items = items, crew.count = count, crew.grain = grain, crew.part = part;
    atomic_store(&crew.sum, 0);
    atomic_store(&crew.next, 0);
    atomic_store(&crew.busy, THREADS - 1);
    atomic_fetch_add(&crew.turn, 1);
    syscall(SYS_futex, &crew.turn, FUTEX_WAKE_PRIVATE, THREADS, 0, 0, 0);
    help();
    while (atomic_load(&crew.busy)) __builtin_ia32_pause();
    return atomic_load(&crew.sum);
}

static uint64_t small_part(const uint64_t *x, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += mix(x[i], 32);
    return s;
}
static uint64_t big_part(const uint64_t *x, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += mix(x[i], 4);
    return s;
}
static uint64_t uneven_part(const uint64_t *x, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += collatz(x[i]);
    return s;
}

static void line(const char *name, double count, double start, const char *unit) { printf("%s %.3f %s\n", name, (now() - start) / count, unit); }

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static uint64_t shared_count;
static void *locker(void *n) {
    for (size_t i = 0; i < (size_t)n; i++) {
        pthread_mutex_lock(&lock);
        shared_count++;
        pthread_mutex_unlock(&lock);
    }
    return 0;
}

static struct {
    uint64_t items[64];
    _Alignas(64) atomic_size_t head;
    _Alignas(64) atomic_size_t tail;
} ring;

static void wait_while(atomic_size_t *at, size_t is) {
    for (int i = 0; atomic_load_explicit(at, memory_order_acquire) == is; i++) {
        if (i < 2000) __builtin_ia32_pause();
        else sched_yield();
    }
}

static void *feeder(void *n) {
    for (size_t i = 0; i < (size_t)n; i++) {
        if (i >= 64) wait_while(&ring.tail, i - 64);
        ring.items[i & 63] = i;
        atomic_store_explicit(&ring.head, i + 1, memory_order_release);
    }
    return 0;
}

static void *nothing(void *x) { return x; }

int main(int argc, char **argv) {
    const char *what = argc > 1 ? argv[1] : "";
    current = &root;
    double start = now();
    uint64_t total = 0;
    if (!strcmp(what, "thread_start")) {
        for (int i = 0; i < 10000; i++) {
            pthread_t t;
            pthread_create(&t, 0, nothing, 0);
            pthread_join(t, 0);
        }
        line(what, 1e7, start, "us");
    } else if (!strcmp(what, "spawn_and_wait")) {
        for (int i = 0; i < 1000000; i++) join(spawn(number, &total));
        line(what, 1e6, start, "ns");
    } else if (!strcmp(what, "a_thousand_tasks")) {
        for (int r = 0; r < 200; r++) {
            static Task *all[1000];
            for (int i = 0; i < 1000; i++) all[i] = spawn(once, 0);
            for (int i = 0; i < 1000; i++) join(all[i]);
        }
        line(what, 2e5, start, "ns");
    } else if (!strcmp(what, "channel")) {
        Channel c = channel(64);
        both(sender, &c, receiver, &c);
        line(what, ROUNDS, start, "ns");
    } else if (!strcmp(what, "channel_of_threads")) {
        pthread_t t;
        size_t n = 1000000;
        pthread_create(&t, 0, feeder, (void *)n);
        for (size_t i = 0; i < n; i++) {
            wait_while(&ring.head, i);
            total += ring.items[i & 63];
            atomic_store_explicit(&ring.tail, i + 1, memory_order_release);
        }
        pthread_join(t, 0);
        line(what, 1e6, start, "ns");
    } else if (!strcmp(what, "lock_alone")) {
        locker((void *)20000000);
        line(what, 2e7, start, "ns");
    } else if (!strcmp(what, "lock_crowd")) {
        pthread_t t[THREADS];
        for (int i = 0; i < THREADS; i++) pthread_create(&t[i], 0, locker, (void *)500000);
        for (int i = 0; i < THREADS; i++) pthread_join(t[i], 0);
        line(what, 4e6, start, "ns");
    } else {
        pthread_t t;
        for (int i = 1; i < THREADS; i++) pthread_create(&t, 0, member, 0);
        size_t n = !strcmp(what, "spread_small") ? 64 : !strcmp(what, "spread_big") ? 16000000 : 2000000;
        uint64_t *items = malloc(n * 8);
        for (size_t i = 0; i < n; i++) items[i] = i + 1;
        total = spread(items, n, 8, small_part);
        int turns = n == 64 ? 20000 : 5;
        start = now();
        for (int i = 0; i < turns; i++) {
            items[0] = (uint64_t)i + 1;
            total += n == 64 ? spread(items, n, 8, small_part) : n == 16000000 ? spread(items, n, 65536, big_part) : spread(items, n, 1024, uneven_part);
        }
        line(what, n == 64 ? 2e7 : 5e6, start, n == 64 ? "us" : "ms");
    }
    fprintf(stderr, "%lu\n", total + sum + shared_count);
}
