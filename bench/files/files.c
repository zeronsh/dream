#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/io_uring.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

#define BLOCK 4096u
#define LARGE (1u << 20)
#define RECORD 128u

struct ring {
    int fd;
    unsigned mask, cmask, tail, head, sent;
    _Atomic unsigned *stail, *ctail, *chead;
    struct io_uring_sqe *sqes;
    struct io_uring_cqe *cqes;
};

static void die(const char *what) { perror(what); exit(1); }

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

static void ring_open(struct ring *r) {
    struct io_uring_params p = {0};
    p.flags = IORING_SETUP_CQSIZE | IORING_SETUP_SUBMIT_ALL | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN;
    p.cq_entries = 4096;
    r->fd = syscall(SYS_io_uring_setup, 1024, &p);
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

static void ring_wait(struct ring *r) {
    atomic_store_explicit(r->stail, r->tail, memory_order_release);
    int n = syscall(SYS_io_uring_enter, r->fd, r->tail - r->sent, 1, IORING_ENTER_GETEVENTS, 0, 8);
    if (n < 0) { if (errno != EINTR) die("io_uring_enter"); return; }
    r->sent += n;
}

static struct io_uring_cqe *ring_done(struct ring *r) {
    if (r->head == atomic_load_explicit(r->ctail, memory_order_acquire)) return 0;
    return &r->cqes[r->head & r->cmask];
}

static void ring_seen(struct ring *r) { atomic_store_explicit(r->chead, ++r->head, memory_order_release); }

static uint64_t state = 88172645463325252ull;
static uint64_t next_random(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static int by_size(const void *a, const void *b) {
    uint64_t x = *(uint64_t *)a, y = *(uint64_t *)b;
    return x < y ? -1 : x > y;
}

static void report(uint64_t *took, size_t n, uint64_t elapsed) {
    qsort(took, n, 8, by_size);
    printf("%.0f /s  p50 %.1f us  p99 %.1f us\n", n * 1e9 / elapsed, took[n / 2] / 1e3, took[n * 99 / 100] / 1e3);
}

static char *pages_for(size_t bytes) {
    size_t whole = (bytes + (2u << 20) - 1) & ~(size_t)((2u << 20) - 1);
    char *at = aligned_alloc(2u << 20, whole);
    madvise(at, whole, MADV_HUGEPAGE);
    return at;
}

static void ask_read(struct ring *r, int fd, char *at, uint64_t place, unsigned size, uint64_t owner) {
    struct io_uring_sqe *s = ring_next(r);
    s->opcode = IORING_OP_READ;
    s->fd = fd;
    s->addr = (uintptr_t)at;
    s->len = size;
    s->off = place;
    s->user_data = owner;
}

static void reads(const char *path, unsigned depth, size_t count) {
    int fd = open(path, O_RDONLY | O_DIRECT | O_CLOEXEC);
    if (fd < 0) die("open");
    uint64_t blocks = lseek(fd, 0, SEEK_END) / BLOCK;
    char *pages = pages_for(depth * BLOCK);
    uint64_t *took = malloc(count * 8), *since = malloc(depth * 8);
    struct ring r;
    ring_open(&r);
    uint64_t start = now();
    size_t asked = 0, done = 0;
    for (; asked < depth; asked++) {
        since[asked] = now();
        ask_read(&r, fd, pages + asked * BLOCK, next_random() % blocks * BLOCK, BLOCK, asked);
    }
    while (done < count) {
        ring_wait(&r);
        struct io_uring_cqe *c;
        while ((c = ring_done(&r))) {
            uint64_t i = c->user_data;
            if (c->res != (int)BLOCK) die("read");
            ring_seen(&r);
            uint64_t t = now();
            took[done++] = t - since[i];
            if (asked == count) continue;
            asked++;
            since[i] = t;
            ask_read(&r, fd, pages + i * BLOCK, next_random() % blocks * BLOCK, BLOCK, i);
        }
    }
    report(took, count, now() - start);
}

static void commits(const char *path, unsigned clients, size_t count) {
    int fd = open(path, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    if (fd < 0) die("open");
    char *batch[2] = {malloc(clients * RECORD), malloc(clients * RECORD)};
    unsigned *owners[2] = {malloc(clients * 4), malloc(clients * 4)};
    unsigned len[2] = {0, 0}, filling = 0;
    uint64_t *took = malloc((count + clients) * 8), *since = malloc(clients * 8), place = 0;
    char record[RECORD];
    memset(record, 'r', RECORD);
    struct ring r;
    ring_open(&r);
    uint64_t start = now();
    size_t asked = 0, done = 0;
    for (unsigned i = 0; i < clients; i++, asked++) {
        since[i] = now();
        memcpy(batch[0] + len[0] * RECORD, record, RECORD);
        owners[0][len[0]++] = i;
    }
    while (done < count) {
        unsigned b = filling;
        struct iovec part = {batch[b], len[b] * RECORD};
        struct io_uring_sqe *s = ring_next(&r);
        s->opcode = IORING_OP_WRITEV;
        s->flags = IOSQE_IO_LINK;
        s->fd = fd;
        s->addr = (uintptr_t)&part;
        s->len = 1;
        s->off = place;
        s = ring_next(&r);
        s->opcode = IORING_OP_FSYNC;
        s->fd = fd;
        s->fsync_flags = IORING_FSYNC_DATASYNC;
        s->user_data = 1;
        filling = !filling;
        int left = 2;
        while (left) {
            ring_wait(&r);
            struct io_uring_cqe *c;
            while ((c = ring_done(&r))) {
                if (c->res < 0 || (!c->user_data && c->res != (int)part.iov_len)) die("write");
                left--;
                ring_seen(&r);
            }
        }
        place += part.iov_len;
        for (unsigned k = 0; k < len[b]; k++) {
            unsigned i = owners[b][k];
            uint64_t t = now();
            took[done++] = t - since[i];
            if (asked >= count) continue;
            asked++;
            since[i] = t;
            memcpy(batch[filling] + len[filling] * RECORD, record, RECORD);
            owners[filling][len[filling]++] = i;
        }
        len[b] = 0;
    }
    report(took, done, now() - start);
}

static void stream(const char *path, int writing, unsigned depth, uint64_t size) {
    int fd = open(path, (writing ? O_WRONLY | O_CREAT | O_TRUNC : O_RDONLY) | O_DIRECT | O_CLOEXEC, 0666);
    if (fd < 0) die("open");
    char *blocks = pages_for((size_t)depth * LARGE);
    for (size_t i = 0; i < (size_t)depth * LARGE; i += 8) *(uint64_t *)(blocks + i) = next_random();
    if (writing && fallocate(fd, 0, 0, size)) die("fallocate");
    struct ring r;
    ring_open(&r);
    uint64_t start = now(), asked = 0, done = 0;
    for (unsigned i = 0; i < depth; i++, asked += LARGE) {
        ask_read(&r, fd, blocks + (size_t)i * LARGE, asked, LARGE, i);
        if (writing) r.sqes[(r.tail - 1) & r.mask].opcode = IORING_OP_WRITE;
    }
    while (done < size) {
        ring_wait(&r);
        struct io_uring_cqe *c;
        while ((c = ring_done(&r))) {
            uint64_t i = c->user_data;
            if (c->res != (int)LARGE) die("stream");
            ring_seen(&r);
            done += LARGE;
            if (asked == size) continue;
            ask_read(&r, fd, blocks + i * LARGE, asked, LARGE, i);
            if (writing) r.sqes[(r.tail - 1) & r.mask].opcode = IORING_OP_WRITE;
            asked += LARGE;
        }
    }
    if (writing && fdatasync(fd)) die("fdatasync");
    printf("%.0f MB/s\n", size * 1e3 / (now() - start));
}

static void serve(const char *path, unsigned depth, int port) {
    int door = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0), on = 1;
    setsockopt(door, SOL_SOCKET, SO_REUSEADDR, &on, 4);
    struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (bind(door, (void *)&at, sizeof at) || listen(door, 8)) die("listen");
    int peer = accept(door, 0, 0);
    setsockopt(peer, IPPROTO_TCP, TCP_NODELAY, &on, 4);
    int fd = open(path, O_RDONLY | O_DIRECT | O_CLOEXEC);
    uint64_t blocks = lseek(fd, 0, SEEK_END) / BLOCK, served = 0;
    char *pages = pages_for(depth * BLOCK), text[64];
    struct ring r;
    ring_open(&r);
    for (unsigned i = 0; i < depth; i++) ask_read(&r, fd, pages + i * BLOCK, next_random() % blocks * BLOCK, BLOCK, i);
    struct io_uring_sqe *s = ring_next(&r);
    s->opcode = IORING_OP_RECV; s->fd = peer; s->addr = (uintptr_t)text; s->len = 64; s->user_data = 1000;
    uint64_t start = now();
    for (;;) {
        ring_wait(&r);
        struct io_uring_cqe *c;
        while ((c = ring_done(&r))) {
            uint64_t i = c->user_data;
            int n = c->res;
            ring_seen(&r);
            if (i < depth) {
                served++;
                ask_read(&r, fd, pages + i * BLOCK, next_random() % blocks * BLOCK, BLOCK, i);
                continue;
            }
            if (n <= 0) { printf("beside %.0f reads/s\n", served * 1e9 / (now() - start)); exit(0); }
            s = ring_next(&r);
            s->opcode = i == 1000 ? IORING_OP_SEND : IORING_OP_RECV;
            s->fd = peer; s->addr = (uintptr_t)text; s->len = i == 1000 ? n : 64; s->user_data = i == 1000 ? 1001 : 1000;
        }
    }
}

static void ping(int port, size_t count) {
    int fd, on = 1;
    struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    for (;;) {
        fd = socket(AF_INET, SOCK_STREAM, 0);
        if (!connect(fd, (void *)&at, sizeof at)) break;
        close(fd);
        usleep(10000);
    }
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, 4);
    char text[64] = "ping";
    uint64_t *took = malloc(count * 8), start = now();
    for (size_t i = 0; i < count; i++) {
        uint64_t t = now();
        if (write(fd, text, 64) != 64 || recv(fd, text, 64, MSG_WAITALL) != 64) die("ping");
        took[i] = now() - t;
    }
    report(took, count, now() - start);
}

int main(int n, char **a) {
    if (n < 5) return 2;
    unsigned depth = atoi(a[3]);
    size_t count = atol(a[4]);
    if (!strcmp(a[1], "reads")) reads(a[2], depth, count);
    else if (!strcmp(a[1], "commits")) commits(a[2], depth, count);
    else if (!strcmp(a[1], "write")) stream(a[2], 1, depth, count * LARGE);
    else if (!strcmp(a[1], "read")) stream(a[2], 0, depth, count * LARGE);
    else if (!strcmp(a[1], "serve")) serve(a[2], depth, count);
    else ping(depth, count);
}
