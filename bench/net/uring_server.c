#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <linux/io_uring.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

enum { ENTRIES = 4096, BUFFERS = 4096, SIZE = 2048 };
typedef struct { int fd; char in[2048]; char out[8192]; } Connection;
static Connection *connections[65536];
static struct io_uring_sqe *sqes;
static struct io_uring_cqe *cqes;
static unsigned *sq_tail, *sq_head, sq_mask, *cq_head, *cq_tail, cq_mask, tail, submitted;
static int ring, multishot, linked, echo;
static char *buffers;
static const char reply[] = "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 13\r\nDate: Tue, 22 Dec 2026 00:00:00 GMT\r\n\r\nHello, World!";

static void enter(unsigned wait) {
    __atomic_store_n(sq_tail, tail, __ATOMIC_RELEASE);
    syscall(SYS_io_uring_enter, ring, tail - submitted, wait, IORING_ENTER_GETEVENTS, 0, 0);
    submitted = tail;
}
static struct io_uring_sqe *next(int op, int fd, uint64_t data) {
    if (tail - __atomic_load_n(sq_head, __ATOMIC_ACQUIRE) == ENTRIES) enter(0);
    struct io_uring_sqe *s = &sqes[tail++ & sq_mask];
    memset(s, 0, sizeof *s);
    s->opcode = op; s->fd = fd; s->user_data = data;
    return s;
}
static void receive(int fd) {
    struct io_uring_sqe *s = next(IORING_OP_RECV, fd, 1ull << 32 | fd);
    if (multishot) { s->ioprio = IORING_RECV_MULTISHOT; s->flags = IOSQE_BUFFER_SELECT; s->buf_group = 1; }
    else { s->addr = (uint64_t)connections[fd]->in; s->len = 2048; s->ioprio = IORING_RECVSEND_POLL_FIRST; }
}
static void give(int id, int count) {
    struct io_uring_sqe *s = next(IORING_OP_PROVIDE_BUFFERS, count, 3ull << 32);
    s->flags = IOSQE_CQE_SKIP_SUCCESS; s->addr = (uint64_t)(buffers + id * SIZE); s->len = SIZE; s->off = id; s->buf_group = 1;
}
static void answer(int fd, const char *in, int n) {
    Connection *c = connections[fd];
    struct io_uring_sqe *s = next(IORING_OP_SEND, fd, 2ull << 32 | fd);
    int filled = 0;
    if (echo) memcpy(c->out, in, filled = n);
    else for (const char *p = in; (p = memmem(p, in + n - p, "\r\n\r\n", 4)); p += 4) { memcpy(c->out + filled, reply, sizeof reply - 1); filled += sizeof reply - 1; }
    s->addr = (uint64_t)c->out; s->len = filled; s->msg_flags = MSG_NOSIGNAL | (linked ? MSG_WAITALL : 0);
    if (linked) { s->flags = IOSQE_IO_LINK | IOSQE_CQE_SKIP_SUCCESS; receive(fd); }
}

int main(int argc, char **argv) {
    int port = argc > 1 ? atoi(argv[1]) : 8080, one = 1;
    multishot = argc > 2 && !strcmp(argv[2], "multi");
    linked = argc > 2 && !strcmp(argv[2], "linked");
    echo = argc > 3 && !strcmp(argv[3], "echo");
    int listener = socket(AF_INET, SOCK_STREAM, 0);
    setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (bind(listener, (struct sockaddr *)&a, sizeof a) || listen(listener, 4096)) { perror("listen"); return 1; }
    struct io_uring_params p = {.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_CQSIZE, .cq_entries = 16384};
    ring = syscall(SYS_io_uring_setup, ENTRIES, &p);
    if (ring < 0) { perror("setup"); return 1; }
    char *m = mmap(0, p.sq_off.array + ENTRIES * 4 > p.cq_off.cqes + p.cq_entries * sizeof *cqes ? p.sq_off.array + ENTRIES * 4 : p.cq_off.cqes + p.cq_entries * sizeof *cqes, 3, MAP_SHARED | MAP_POPULATE, ring, IORING_OFF_SQ_RING);
    sqes = mmap(0, ENTRIES * sizeof *sqes, 3, MAP_SHARED | MAP_POPULATE, ring, IORING_OFF_SQES);
    sq_tail = (unsigned *)(m + p.sq_off.tail); sq_head = (unsigned *)(m + p.sq_off.head); sq_mask = *(unsigned *)(m + p.sq_off.ring_mask);
    cq_tail = (unsigned *)(m + p.cq_off.tail); cq_head = (unsigned *)(m + p.cq_off.head); cq_mask = *(unsigned *)(m + p.cq_off.ring_mask);
    cqes = (void *)(m + p.cq_off.cqes);
    unsigned *array = (unsigned *)(m + p.sq_off.array);
    for (unsigned i = 0; i < ENTRIES; i++) array[i] = i;
    if (multishot) {
        buffers = mmap(0, BUFFERS * SIZE, 3, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
        give(0, BUFFERS);
    }
    next(IORING_OP_ACCEPT, listener, 0)->ioprio = IORING_ACCEPT_MULTISHOT;
    for (;;) {
        enter(1);
        unsigned head = *cq_head, end = __atomic_load_n(cq_tail, __ATOMIC_ACQUIRE);
        for (; head != end; head++) {
            struct io_uring_cqe *c = &cqes[head & cq_mask];
            int kind = c->user_data >> 32, fd = (int)c->user_data;
            if (kind == 0) {
                fd = c->res;
                setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
                connections[fd] = malloc(sizeof(Connection));
                receive(fd);
            } else if (kind == 1) {
                if (c->res <= 0) {
                    if (c->res == -ENOBUFS) { receive(fd); continue; }
                    close(fd);
                    continue;
                }
                int id = c->flags >> IORING_CQE_BUFFER_SHIFT;
                answer(fd, multishot ? buffers + id * SIZE : connections[fd]->in, c->res);
                if (multishot) give(id, 1);
                if (multishot && !(c->flags & IORING_CQE_F_MORE)) receive(fd);
            } else if (kind == 2 && !multishot && !linked) receive(fd);
        }
        __atomic_store_n(cq_head, head, __ATOMIC_RELEASE);
    }
}
