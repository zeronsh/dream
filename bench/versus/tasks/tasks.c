#include <string.h>
#include <sched.h>
#include <sys/single_threaded.h>
#define main tasks_alone
#include "../../tasks/tasks.c"
#undef main

#define THREADS 8
#define SPINS 20000
#define RING_SPINS 256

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
    _Alignas(128) atomic_size_t head;
    size_t seen_tail;
    _Alignas(128) atomic_size_t tail;
    size_t seen_head, taken;
    _Alignas(128) atomic_uint receiver_sleeps;
    _Alignas(128) atomic_uint sender_sleeps;
    _Alignas(128) atomic_uint closed;
} ring;

#ifdef SPINNING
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

static uint64_t eat(size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) {
        wait_while(&ring.head, i);
        total += ring.items[i & 63];
        atomic_store_explicit(&ring.tail, i + 1, memory_order_release);
    }
    return total;
}
#else
static void wake_up(atomic_uint *sleeps) {
    if (atomic_load(sleeps) && atomic_exchange(sleeps, 0)) syscall(SYS_futex, sleeps, FUTEX_WAKE_PRIVATE, 1, 0, 0, 0);
}

static size_t wait_until_other(atomic_size_t *at, size_t is, atomic_uint *sleeps) {
    for (;;) {
        for (int pauses = 1; pauses <= RING_SPINS; pauses *= 2) {
            size_t now = atomic_load_explicit(at, memory_order_acquire);
            if (now != is || atomic_load_explicit(&ring.closed, memory_order_relaxed)) return atomic_load(at);
            for (int i = 0; i < pauses; i++) __builtin_ia32_pause();
        }
        atomic_store(sleeps, 1);
        if (atomic_load(at) == is && !atomic_load(&ring.closed)) syscall(SYS_futex, sleeps, FUTEX_WAIT_PRIVATE, 1, 0, 0, 0);
        atomic_store(sleeps, 0);
    }
}

static int put(uint64_t x) {
    size_t at = atomic_load_explicit(&ring.head, memory_order_relaxed);
    if (atomic_load_explicit(&ring.closed, memory_order_relaxed)) return 0;
    if (at - ring.seen_tail == 64) {
        ring.seen_tail = wait_until_other(&ring.tail, at - 64, &ring.sender_sleeps);
        if (at - ring.seen_tail == 64) return 0;
    }
    ring.items[at & 63] = x;
    atomic_store(&ring.head, at + 1);
    wake_up(&ring.receiver_sleeps);
    return 1;
}

static int take(uint64_t *x) {
    size_t at = ring.taken;
    if (at == ring.seen_head) {
        ring.seen_head = wait_until_other(&ring.head, at, &ring.receiver_sleeps);
        if (at == ring.seen_head) return 0;
    }
    *x = ring.items[at & 63];
    ring.taken = ++at;
    if (at == ring.seen_head || at % 16 == 0) {
        atomic_store(&ring.tail, at);
        wake_up(&ring.sender_sleeps);
    }
    return 1;
}

static void *feeder(void *n) {
    for (size_t i = 0; i < (size_t)n && put(i); i++) {}
    atomic_store(&ring.closed, 1);
    wake_up(&ring.receiver_sleeps);
    return 0;
}

static uint64_t eat(size_t n) {
    uint64_t total = 0;
    for (uint64_t x; take(&x);) total += x;
    return total;
}
#endif

#ifdef ONE_THREAD
typedef Channel Pipe;
#define pipe_of channel
#define put_in send
#define take_out receive
#define close_pipe close_channel
#else
typedef struct { Letter *first, *last; } Line;
typedef struct { uint64_t *items; unsigned cap, head, len; int closed; Line senders, receivers; pthread_mutex_t gate; } Pipe;
static Pipe pipe_of(unsigned cap) { return (Pipe){ .items = malloc(8 * cap), .cap = cap, .gate = PTHREAD_MUTEX_INITIALIZER }; }
static inline void enter(Pipe *p) { if (__builtin_expect(!__libc_single_threaded, 0)) pthread_mutex_lock(&p->gate); }
static inline void leave(Pipe *p) { if (__builtin_expect(!__libc_single_threaded, 0)) pthread_mutex_unlock(&p->gate); }
static __attribute__((noinline)) void wait_in(Pipe *p, Line *line) {
    Letter own = { .asker = current, .home = mine };
    if (line->first) line->last->next = &own;
    else line->first = &own;
    line->last = &own;
    leave(p);
    run_next();
    enter(p);
}
static inline Letter *first_of(Line *line) {
    Letter *l = line->first;
    if (l) line->first = l->next;
    return l;
}
static inline void wake(Letter *l) {
    if (!l) return;
    if (l->home == mine) push(&ready, l->asker);
    else post(l->home, l);
}
static inline int put_in(Pipe *p, uint64_t x) {
    enter(p);
    while (p->len == p->cap && !p->closed) wait_in(p, &p->senders);
    int open = !p->closed;
    if (open) {
        unsigned at = p->head + p->len;
        p->items[at >= p->cap ? at - p->cap : at] = x;
        p->len++;
        wake(first_of(&p->receivers));
    }
    leave(p);
    return open;
}
static inline int take_out(Pipe *p, uint64_t *x) {
    enter(p);
    while (!p->len && !p->closed) wait_in(p, &p->receivers);
    int some = p->len != 0;
    if (some) {
        *x = p->items[p->head];
        if (++p->head == p->cap) p->head = 0;
        p->len--;
        wake(first_of(&p->senders));
    }
    leave(p);
    return some;
}
static void close_pipe(Pipe *p) {
    enter(p);
    p->closed = 1;
    for (Letter *l; (l = first_of(&p->receivers));) wake(l);
    for (Letter *l; (l = first_of(&p->senders));) wake(l);
    leave(p);
}
#endif
static void pipe_in(void *p) { for (uint64_t i = 0; i < ROUNDS; i++) put_in(p, i); close_pipe(p); }
static void pipe_out(void *p) { uint64_t x, all = 0; while (take_out(p, &x)) all += x; sum += all; }

static void *nothing(void *x) { return x; }

int main(int argc, char **argv) {
    const char *what = argc > 1 ? argv[1] : "";
    current = &root;
    mine = &sides[0];
    idle = collect_answers;
#ifdef SPINNING
    if (strcmp(what, "channel_of_threads")) return 0;
#endif
#ifdef ONE_THREAD
    if (strcmp(what, "channel")) return 0;
#endif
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
        Pipe p = pipe_of(64);
        both(pipe_in, &p, pipe_out, &p);
        line(what, ROUNDS, start, "ns");
    } else if (!strcmp(what, "channel_of_threads")) {
        pthread_t t;
        size_t n = 1000000;
        pthread_create(&t, 0, feeder, (void *)n);
        total = eat(n);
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
