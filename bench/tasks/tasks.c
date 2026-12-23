#define _GNU_SOURCE
#include <linux/futex.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define ROUNDS 2000000
#define STACK (64 * 1024)

typedef struct Task { void *sp; struct Task *next; void (*body)(void *); void *arg; struct Task *joiner; int done; } Task;
typedef struct { Task *first, *last; } Queue;

static _Thread_local Queue ready;
static _Thread_local Task *current, *spare, root;
static _Thread_local void (*idle)(void);

void swap(void **from, void *to);
#ifdef __aarch64__
#define SAVED 20
__asm__(".text\nswap:\n sub sp, sp, #176\n stp d8, d9, [sp]\n stp d10, d11, [sp, #16]\n stp d12, d13, [sp, #32]\n stp d14, d15, [sp, #48]\n stp x19, x20, [sp, #64]\n stp x21, x22, [sp, #80]\n stp x23, x24, [sp, #96]\n stp x25, x26, [sp, #112]\n stp x27, x28, [sp, #128]\n str x29, [sp, #144]\n str x30, [sp, #160]\n mov x9, sp\n str x9, [x0]\n mov sp, x1\n ldp d8, d9, [sp]\n ldp d10, d11, [sp, #16]\n ldp d12, d13, [sp, #32]\n ldp d14, d15, [sp, #48]\n ldp x19, x20, [sp, #64]\n ldp x21, x22, [sp, #80]\n ldp x23, x24, [sp, #96]\n ldp x25, x26, [sp, #112]\n ldp x27, x28, [sp, #128]\n ldr x29, [sp, #144]\n ldr x30, [sp, #160]\n add sp, sp, #176\n ret\n");
#else
#define SAVED 6
__asm__(".text\nswap:\n push %rbp\n push %rbx\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp,(%rdi)\n mov %rsi,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbx\n pop %rbp\n ret\n");
#endif

static inline void push(Queue *q, Task *t) { t->next = 0; if (q->last) q->last->next = t; else q->first = t; q->last = t; }
static inline Task *pop(Queue *q) { Task *t = q->first; if (t && !(q->first = t->next)) q->last = 0; return t; }

static inline void run_next(void) {
    Task *me = current, *t;
    while (!(t = pop(&ready))) idle();
    if (t == me) return;
    current = t;
    swap(&me->sp, t->sp);
}
static inline void yield(void) { push(&ready, current); run_next(); }

__attribute__((noreturn)) static void entry(void) {
    Task *t = current;
    t->body(t->arg);
    t->done = 1;
    if (t->joiner) push(&ready, t->joiner);
    run_next();
    __builtin_unreachable();
}
static Task *spawn(void (*body)(void *), void *arg) {
    Task *t = spare;
    if (t) spare = t->next;
    else {
        char *m = mmap(0, STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        t = (Task *)(m + STACK - sizeof(Task) - 64);
    }
    void **sp = (void **)((uintptr_t)t & ~63ul) - 2;
    *sp = (void *)entry;
    t->sp = sp - SAVED;
    t->body = body, t->arg = arg, t->joiner = 0, t->done = 0;
    push(&ready, t);
    return t;
}
static void join(Task *t) {
    if (!t->done) { t->joiner = current; run_next(); }
    t->next = spare, spare = t;
}

typedef struct { uint64_t *items; unsigned cap, head, len; int closed; Queue senders, receivers; } Channel;
static void send(Channel *c, uint64_t x) {
    while (c->len == c->cap) { push(&c->senders, current); run_next(); }
    unsigned at = c->head + c->len;
    c->items[at >= c->cap ? at - c->cap : at] = x;
    c->len++;
    Task *t = pop(&c->receivers);
    if (t) push(&ready, t);
}
static int receive(Channel *c, uint64_t *x) {
    while (!c->len) { if (c->closed) return 0; push(&c->receivers, current); run_next(); }
    *x = c->items[c->head];
    if (++c->head == c->cap) c->head = 0;
    c->len--;
    Task *t = pop(&c->senders);
    if (t) push(&ready, t);
    return 1;
}
static void close_channel(Channel *c) { c->closed = 1; for (Task *t; (t = pop(&c->receivers));) push(&ready, t); }

typedef struct { uint64_t number; uint64_t answer; Task *asker; int given; } Question;

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static void report(const char *name, double count, double start) { printf("%-28s%8.1f ns\n", name, (now() - start) / count); }

static void turns(void *_) { for (int i = 0; i < ROUNDS; i++) yield(); }
static void number(void *x) { *(uint64_t *)x += 1; }
static void once(void *_) { yield(); }
static void sender(void *c) { for (uint64_t i = 0; i < ROUNDS; i++) send(c, i); close_channel(c); }
static uint64_t sum;
static void receiver(void *c) { uint64_t x; while (receive(c, &x)) sum += x; }
static void clerk(void *c) {
    uint64_t x;
    while (receive(c, &x)) { Question *q = (Question *)x; q->answer = q->number + 1; q->given = 1; push(&ready, q->asker); }
}
static uint64_t ask(Channel *c, uint64_t n) {
    Question q = { n, 0, current, 0 };
    send(c, (uint64_t)&q);
    while (!q.given) run_next();
    return q.answer;
}

typedef struct Shared Shared;
typedef struct Letter { uint64_t number, answer; Task *asker; int given; Shared *home; struct Letter *next; } Letter;
struct Shared { _Alignas(64) _Atomic(Letter *) inbox; _Alignas(64) atomic_uint asleep; atomic_int stop; };
static Shared sides[2];
static _Thread_local Shared *mine;
static void post(Shared *to, Letter *l) {
    Letter *old = atomic_load_explicit(&to->inbox, memory_order_relaxed);
    do l->next = old; while (!atomic_compare_exchange_weak(&to->inbox, &old, l));
    if (atomic_load(&to->asleep) && atomic_exchange(&to->asleep, 0)) syscall(SYS_futex, &to->asleep, FUTEX_WAKE_PRIVATE, 1, 0, 0, 0);
}
static Letter *collect(Shared *s) {
    Letter *l = atomic_load_explicit(&s->inbox, memory_order_relaxed);
    if (l) l = atomic_exchange(&s->inbox, 0);
    Letter *first = 0;
    while (l) { Letter *n = l->next; l->next = first; first = l; l = n; }
    return first;
}
static Letter *wait_for(Shared *s) {
    for (;;) {
        Letter *l = collect(s);
        if (l) return l;
        if (atomic_load(&s->stop)) return 0;
        atomic_store(&s->asleep, 1);
        if (!atomic_load(&s->inbox) && !atomic_load(&s->stop)) syscall(SYS_futex, &s->asleep, FUTEX_WAIT_PRIVATE, 1, 0, 0, 0);
        atomic_store(&s->asleep, 0);
    }
}
static void collect_answers(void) { for (Letter *l = wait_for(mine), *n; l; l = n) { n = l->next; l->given = 1; push(&ready, l->asker); } }
static void *answering_thread(void *_) {
    for (Letter *l; (l = wait_for(&sides[1]));) for (Letter *n; l; l = n) { n = l->next; l->answer = l->number + 1; post(l->home, l); }
    return 0;
}
static void ask_far(void *n) {
    for (uint64_t i = 0; i < (uint64_t)n; i++) {
        Letter l = { i, 0, current, 0, mine, 0 };
        post(&sides[1], &l);
        while (!l.given) run_next();
    }
}
static void between_threads(const char *name, int askers) {
    pthread_t t;
    mine = &sides[0];
    idle = collect_answers;
    atomic_store(&sides[1].stop, 0);
    double start = now();
    pthread_create(&t, 0, answering_thread, 0);
    Task *all[64];
    for (int i = 0; i < askers; i++) all[i] = spawn(ask_far, (void *)(uintptr_t)(200000 / askers));
    for (int i = 0; i < askers; i++) join(all[i]);
    atomic_store(&sides[1].stop, 1);
    atomic_store(&sides[1].asleep, 0);
    syscall(SYS_futex, &sides[1].asleep, FUTEX_WAKE_PRIVATE, 1, 0, 0, 0);
    pthread_join(t, 0);
    report(name, 200000, start);
}

static void both(void (*a)(void *), void *x, void (*b)(void *), void *y) { Task *p = spawn(a, x), *q = spawn(b, y); join(p); join(q); }
static Channel channel(unsigned cap) { return (Channel){ .items = malloc(8 * cap), .cap = cap }; }

int main(void) {
    current = &root;
    double start = now();
    both(turns, 0, turns, 0);
    report("switch", 2.0 * ROUNDS, start);
    start = now();
    uint64_t n = 0;
    for (int i = 0; i < ROUNDS; i++) join(spawn(number, &n));
    report("spawn and wait", ROUNDS, start);
    start = now();
    for (int r = 0; r < 200; r++) {
        static Task *all[1000];
        for (int i = 0; i < 1000; i++) all[i] = spawn(once, 0);
        for (int i = 0; i < 1000; i++) join(all[i]);
    }
    report("1000 tasks at once, each", 200000, start);
    for (int cap = 1; cap <= 64; cap += 63) {
        Channel c = channel(cap);
        start = now();
        both(sender, &c, receiver, &c);
        report(cap == 1 ? "channel, 1 place" : "channel, 64 places", ROUNDS, start);
    }
    Channel c = channel(8);
    start = now();
    Task *k = spawn(clerk, &c);
    for (uint64_t i = 0; i < ROUNDS; i++) sum += ask(&c, i);
    close_channel(&c);
    join(k);
    report("question and answer", ROUNDS, start);
    between_threads("answer, other thread, 1", 1);
    between_threads("answer, other thread, 64", 64);
    return sum == 0;
}
