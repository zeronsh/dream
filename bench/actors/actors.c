#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/io_uring.h>
#ifdef __aarch64__
#include <arm_acle.h>
#define _mm_crc32_u64 __crc32cd
#define _mm_crc32_u8 __crc32cb
#else
#include <nmmintrin.h>
#endif
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

#define AWAKE (1ull << 63)
#define PLACE ((1ull << 48) - 1)
#define PAGE 4096u
#define EVENTS 1u
#define STATE 2u
#define BATCH 4u
#define NAMED 16u
#define FULL (8u << 20)

struct ring {
    int fd;
    unsigned mask, cmask, tail, head, sent;
    _Atomic unsigned *stail, *ctail, *chead;
    struct io_uring_sqe *sqes;
    struct io_uring_cqe *cqes;
};

struct head { uint32_t sum, len; uint64_t hash, previous; uint32_t kind, count; };
struct entry { uint64_t hash, last, base; };
struct actor { uint64_t hash, balance, end, base; uint32_t count, since, name_len; char name[]; };

static struct ring ring;
static struct entry *table;
static size_t mask, known;
static uint64_t secret = 0x9d2c5680a3b1f00d, end = PAGE, settled = PAGE;
static char *buffer[2];
static size_t filled[2];
static int filling, writing, file;
static struct iovec part;

static void die(const char *what) { perror(what); exit(1); }

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

static void ring_open(struct ring *r) {
    struct io_uring_params p = {0};
    p.flags = IORING_SETUP_SUBMIT_ALL | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN;
    r->fd = syscall(SYS_io_uring_setup, 256, &p);
    if (r->fd < 0) die("io_uring_setup");
    size_t size = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
    size_t other = p.sq_off.array + p.sq_entries * 4;
    char *q = mmap(0, size > other ? size : other, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, r->fd, 0);
    r->sqes = mmap(0, p.sq_entries * 64, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, r->fd, IORING_OFF_SQES);
    r->stail = (void *)(q + p.sq_off.tail);
    r->ctail = (void *)(q + p.cq_off.tail);
    r->chead = (void *)(q + p.cq_off.head);
    r->mask = *(unsigned *)(q + p.sq_off.ring_mask);
    r->cmask = *(unsigned *)(q + p.cq_off.ring_mask);
    r->cqes = (void *)(q + p.cq_off.cqes);
    unsigned *array = (void *)(q + p.sq_off.array);
    for (unsigned i = 0; i < p.sq_entries; i++) array[i] = i;
    r->tail = r->head = r->sent = 0;
}

static struct io_uring_sqe *ring_next(struct ring *r) {
    struct io_uring_sqe *s = &r->sqes[r->tail++ & r->mask];
    memset(s, 0, sizeof *s);
    return s;
}

static void ring_enter(struct ring *r, unsigned wanted) {
    atomic_store_explicit(r->stail, r->tail, memory_order_release);
    int n = syscall(SYS_io_uring_enter, r->fd, r->tail - r->sent, wanted, IORING_ENTER_GETEVENTS, 0, 8);
    if (n < 0) { if (errno != EINTR) die("io_uring_enter"); return; }
    r->sent += n;
}

static struct io_uring_cqe *ring_done(struct ring *r) {
    if (r->head == atomic_load_explicit(r->ctail, memory_order_acquire)) return 0;
    return &r->cqes[r->head & r->cmask];
}

static void ring_seen(struct ring *r) { atomic_store_explicit(r->chead, ++r->head, memory_order_release); }

static uint32_t crc(uint32_t start, const char *at, size_t len) {
    uint64_t c = ~start;
    for (; len >= 8; at += 8, len -= 8) c = _mm_crc32_u64(c, *(uint64_t *)at);
    for (; len; at++, len--) c = _mm_crc32_u8(c, *at);
    return ~(uint32_t)c;
}

static uint64_t hash_name(const char *name, size_t len) {
    unsigned __int128 m = (unsigned __int128)(secret ^ len) * 0x9e3779b97f4a7c15ull;
    uint64_t h = (uint64_t)m ^ (uint64_t)(m >> 64);
    while (len) {
        uint64_t part = 0;
        size_t n = len < 8 ? len : 8;
        memcpy(&part, name, n);
        m = (unsigned __int128)(h ^ part) * 0xa0761d6478bd642full;
        h = (uint64_t)m ^ (uint64_t)(m >> 64);
        name += n;
        len -= n;
    }
    return h;
}

static struct entry *find(uint64_t hash) {
    size_t i = hash & mask;
    while (table[i].last && table[i].hash != hash) i = (i + 1) & mask;
    return &table[i];
}

static size_t whole(size_t len) { return sizeof(struct head) + ((len + 7) & ~7ull); }

static uint32_t sum_of(uint64_t place, struct head *h) {
    return crc((secret ^ place * 0x9e3779b97f4a7c15ull) >> 32, (char *)h + 4, sizeof *h - 4 + h->len);
}

static char *room_for(size_t len, uint64_t *place) {
    size_t *at = &filled[filling];
    if (!*at) { *at = sizeof(struct head); end += sizeof(struct head); }
    char *record = buffer[filling] + *at;
    *place = end;
    *at += whole(len);
    end += whole(len);
    memset(record + whole(len) - 8, 0, 8);
    return record;
}

static void seal(char *record, uint64_t place, struct actor *a, unsigned kind, unsigned count, unsigned len) {
    struct head *h = (void *)record;
    *h = (struct head){0, len, a->hash, a->end, kind, count};
    h->sum = sum_of(place, h);
}

static void picture(struct actor *a) {
    uint64_t place;
    char *r = room_for(4 + a->name_len + 8, &place), *at = r + sizeof(struct head);
    memcpy(at, &a->name_len, 4);
    memcpy(at + 4, a->name, a->name_len);
    memcpy(at + 4 + a->name_len, &a->balance, 8);
    seal(r, place, a, STATE | NAMED, 0, 4 + a->name_len + 8);
    a->end = a->base = place;
    a->count = a->since = 0;
}

static void deposit(struct actor *a, uint64_t amount) {
    uint64_t place;
    unsigned prefix = a->end ? 0 : 4 + a->name_len, len = prefix + 9;
    char *r = room_for(len, &place), *at = r + sizeof(struct head);
    if (prefix) { memcpy(at, &a->name_len, 4); memcpy(at + 4, a->name, a->name_len); }
    at[prefix] = 0;
    memcpy(at + prefix + 1, &amount, 8);
    seal(r, place, a, EVENTS | (prefix ? NAMED : 0), 1, len);
    if (!a->end) a->base = place;
    a->end = place;
    a->count++;
    a->since += len;
    a->balance += amount;
    if (a->since >= 1024 + 8 || a->count >= 256) picture(a);
}

static void wake(struct entry *e, struct actor *a) {
    uint64_t places[512];
    char pages[512][512];
    int n = 0;
    uint64_t place = e->last & PLACE;
    for (;; n++) {
        if (pread(file, pages[n], 512, place) < (int)sizeof(struct head)) die("read");
        struct head *h = (void *)pages[n];
        if (h->hash != a->hash || h->sum != sum_of(place, h)) { fprintf(stderr, "damaged\n"); exit(1); }
        places[n] = place;
        if ((h->kind & 7) == STATE || !h->previous) break;
        place = h->previous;
    }
    a->base = places[n];
    a->end = places[0];
    for (; n >= 0; n--) {
        struct head *h = (void *)pages[n];
        char *at = pages[n] + sizeof *h;
        if (h->kind & NAMED) at += 4 + *(uint32_t *)at;
        if ((h->kind & 7) == STATE) memcpy(&a->balance, at, 8);
        else for (unsigned i = 0; i < h->count; i++, at += 9) { uint64_t by; memcpy(&by, at + 1, 8); a->balance += by; a->count++; }
    }
}

static struct actor *of(const char *name, size_t len) {
    uint64_t hash = hash_name(name, len);
    struct entry *e = find(hash);
    if (e->last & AWAKE) {
        struct actor *a = (void *)(e->last & PLACE);
        if (a->name_len != len || memcmp(a->name, name, len)) { fprintf(stderr, "taken\n"); exit(1); }
        return a;
    }
    struct actor *a = calloc(1, sizeof *a + len);
    a->hash = hash;
    a->name_len = len;
    memcpy(a->name, name, len);
    if (e->last) wake(e, a); else { known++; e->hash = hash; }
    e->last = (uint64_t)a | AWAKE;
    return a;
}

static void submit(void) {
    int b = filling;
    struct head *h = (void *)buffer[b];
    *h = (struct head){0, 0, 0, filled[b], BATCH, crc(0, buffer[b] + sizeof *h, filled[b] - sizeof *h)};
    h->sum = sum_of(settled, h);
    part = (struct iovec){buffer[b], filled[b]};
    struct io_uring_sqe *s = ring_next(&ring);
    s->opcode = IORING_OP_WRITEV;
    s->fd = file;
    s->addr = (uintptr_t)&part;
    s->len = 1;
    s->off = settled;
    s->rw_flags = RWF_DSYNC;
    writing = 1;
    filling = !filling;
}

static void finish(int wait) {
    ring_enter(&ring, wait);
    struct io_uring_cqe *c = ring_done(&ring);
    if (!c) return;
    if (c->res != (int)part.iov_len) die("write");
    ring_seen(&ring);
    settled += part.iov_len;
    filled[!filling] = 0;
    writing = 0;
}

static int by_size(const void *a, const void *b) {
    uint32_t x = *(uint32_t *)a, y = *(uint32_t *)b;
    return x < y ? -1 : x > y;
}

static size_t resident(void) {
    FILE *f = fopen("/proc/self/statm", "r");
    size_t all, here;
    if (fscanf(f, "%zu %zu", &all, &here) != 2) die("statm");
    fclose(f);
    return here * 4096;
}

int main(int n, char **v) {
    if (n < 5) return 2;
    size_t actors = atol(v[2]), clients = atol(v[3]), count = atol(v[4]);
    char **names = malloc(actors * sizeof *names);
    size_t *lens = malloc(actors * sizeof *lens);
    for (size_t i = 0; i < actors; i++) {
        char name[32];
        lens[i] = snprintf(name, 32, "account %zu", i);
        names[i] = memcpy(malloc(lens[i]), name, lens[i]);
    }
    size_t room = 1024;
    while (room < actors * 2) room *= 2;
    mask = room - 1;
    table = calloc(room, sizeof *table);
    ring_open(&ring);
    file = open("actors.log", O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    size_t size = (count + actors * 3) * 64 + (32u << 20);
    char *zero = calloc(1, 1 << 20);
    for (size_t at = 0; at < size; at += 1 << 20) if (pwrite(file, zero, 1 << 20, at) != 1 << 20) die("fill");
    if (fsync(file)) die("sync");
    for (int i = 0; i < 2; i++) buffer[i] = malloc(FULL * 2);
    uint64_t start, sum = 0;
    if (!strcmp(v[1], "fast")) {
        for (size_t i = 0; i < actors; i++) deposit(of(names[i], lens[i]), 1);
        start = now();
        for (size_t i = 0, k = 0; i < count; i++) {
            struct actor *a = of(names[k], lens[k]);
            deposit(a, 1);
            sum += a->balance;
            if (++k == actors) k = 0;
            if (filled[filling] >= FULL) { if (writing) finish(1); submit(); finish(0); }
        }
        printf("write %.1f ns\n", (double)(now() - start) / count);
        while (writing) finish(1);
        start = now();
        for (size_t i = 0, k = 0; i < count; i++) {
            sum += of(names[k], lens[k])->balance;
            if (++k == actors) k = 0;
        }
        printf("read %.1f ns\n", (double)(now() - start) / count);
        if (!sum) puts("nothing was read");
        return 0;
    }
    if (!strcmp(v[1], "commits")) {
        uint32_t *took = malloc((count + clients) * 4), *owners[2] = {malloc(clients * 4), malloc(clients * 4)};
        uint64_t *since = malloc(clients * 8);
        size_t len[2] = {0, 0}, asked = 0, done = 0;
        start = now();
        for (size_t i = 0; i < clients; i++, asked++) {
            since[i] = now();
            size_t k = asked * 7919 % actors;
            deposit(of(names[k], lens[k]), 1);
            owners[filling][len[filling]++] = i;
        }
        while (done < count) {
            int b = filling;
            submit();
            while (writing) finish(1);
            for (size_t j = 0; j < len[b]; j++) {
                unsigned i = owners[b][j];
                uint64_t t = now();
                took[done++] = t - since[i];
                if (asked >= count) continue;
                since[i] = t;
                size_t k = asked++ * 7919 % actors;
                deposit(of(names[k], lens[k]), 1);
                owners[filling][len[filling]++] = i;
            }
            len[b] = 0;
        }
        uint64_t elapsed = now() - start;
        qsort(took, done, 4, by_size);
        printf("%.0f /s  p50 %.1f us  p99 %.1f us\n", done * 1e9 / elapsed, took[done / 2] / 1e3, took[done * 99 / 100] / 1e3);
        return 0;
    }
    size_t empty = resident();
    for (size_t i = 0; i < actors; i++) {
        deposit(of(names[i], lens[i]), 1);
        if (filled[filling] >= FULL / 8) { submit(); while (writing) finish(1); }
    }
    submit();
    while (writing) finish(1);
    printf("awake %.1f bytes\n", (double)(resident() - empty) / actors);
    for (size_t i = 0; i <= mask; i++) {
        if (!table[i].last) continue;
        struct actor *a = (void *)(table[i].last & PLACE);
        table[i].last = a->end;
        table[i].base = a->base;
        free(a);
    }
    start = now();
    for (size_t i = 0; i < actors; i++) sum += of(names[i], lens[i])->balance;
    printf("wake %.1f ns\n", (double)(now() - start) / actors);
    return sum == actors ? 0 : 1;
}
