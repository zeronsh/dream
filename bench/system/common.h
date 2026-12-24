#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef __FreeBSD__
#include <sys/cpuset.h>
#include <sys/umtx.h>
#define CLOCK_MONOTONIC_COARSE CLOCK_MONOTONIC_FAST
#define MADV_HUGEPAGE MADV_NORMAL
#define MAP_POPULATE MAP_PREFAULT_READ
#define FUTEX_WAIT_PRIVATE UMTX_OP_WAIT_UINT_PRIVATE
#define FUTEX_WAKE_PRIVATE UMTX_OP_WAKE_PRIVATE
#else
#include <linux/futex.h>
#endif

#define LINE "a line of text of forty bytes, no more.\n"
#define IS(name) (!strcmp(what, name))
#define TIMES for (size_t i = 0; i < reps; i++)

extern char **environ;

static void need(int ok, const char *what) {
    if (!ok) {
        perror(what);
        exit(1);
    }
}

static int open_socket(int kind) {
    int fd = socket(AF_INET, kind | SOCK_CLOEXEC, 0);
    need(fd >= 0, "socket");
    int on = 1;
    if (kind == SOCK_STREAM) setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, 4);
    return fd;
}

static struct sockaddr_in at_local(int fd, int waiting) {
    struct sockaddr_in at = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t len = sizeof at;
    need(!bind(fd, (void *)&at, len), "bind");
    if (waiting) need(!listen(fd, 4096), "listen");
    getsockname(fd, (void *)&at, &len);
    return at;
}

static void send_all(int fd, const char *at, size_t len) {
    while (len) {
        ssize_t n = send(fd, at, len, MSG_NOSIGNAL);
        need(n > 0, "send");
        at += n, len -= n;
    }
}

static void receive_all(int fd, char *at, size_t len) {
    while (len) {
        ssize_t n = recv(fd, at, len, 0);
        need(n > 0, "recv");
        at += n, len -= n;
    }
}

static uint64_t network(const char *what, size_t reps) {
    uint64_t sum = 0;
    static char bytes[65536];
    memset(bytes, 7, sizeof bytes);
    if (IS("udp_echo")) {
        int near = open_socket(SOCK_DGRAM), far = open_socket(SOCK_DGRAM);
        at_local(near, 0);
        struct sockaddr_in to = at_local(far, 0), from;
        TIMES {
            socklen_t len = sizeof from;
            sendto(near, bytes, 64, 0, (void *)&to, sizeof to);
            recvfrom(far, bytes, 64, 0, (void *)&from, &len);
            sendto(far, bytes, 64, 0, (void *)&from, len);
            len = sizeof from;
            sum += recvfrom(near, bytes, 64, 0, (void *)&from, &len);
        }
        return sum;
    }
    int listener = open_socket(SOCK_STREAM);
    struct sockaddr_in at = at_local(listener, 1);
    if (IS("tcp_accept")) {
        TIMES {
            int near = open_socket(SOCK_STREAM);
            need(!connect(near, (void *)&at, sizeof at), "connect");
            int far = accept4(listener, 0, 0, SOCK_CLOEXEC);
            close(near);
            close(far);
        }
        return 0;
    }
    int near = open_socket(SOCK_STREAM);
    need(!connect(near, (void *)&at, sizeof at), "connect");
    int far = accept4(listener, 0, 0, SOCK_CLOEXEC);
    if (IS("tcp_echo")) TIMES {
        send_all(near, bytes, 64);
        receive_all(far, bytes, 64);
        send_all(far, bytes, 64);
        receive_all(near, bytes, 64);
        sum += bytes[0];
    }
    if (IS("tcp_bulk")) TIMES {
        send_all(near, bytes, 65536);
        receive_all(far, bytes, 65536);
        sum += bytes[0];
    }
    return sum;
}

static struct {
    _Alignas(64) uint32_t round;
    _Alignas(64) uint32_t left;
    _Alignas(64) uint32_t sleeping;
    uint64_t from[64], to[64];
    uint64_t more;
    size_t workers;
} team;

static void futex(uint32_t *at, int op, uint32_t value) {
#ifdef __FreeBSD__
    _umtx_op(at, op, value, 0, 0);
#else
    syscall(SYS_futex, at, op, value, 0, 0, 0);
#endif
}

static void share(size_t k) {
    for (size_t i = 64 * k / team.workers; i < 64 * (k + 1) / team.workers; i++) team.to[i] = team.from[i] + team.more;
}

static void *worker(void *k) {
    uint32_t seen = 0;
    for (;;) {
        for (int spins = 0; __atomic_load_n(&team.round, __ATOMIC_ACQUIRE) == seen; spins++) {
            if (spins > 2000) {
                __atomic_add_fetch(&team.sleeping, 1, __ATOMIC_SEQ_CST);
                futex(&team.round, FUTEX_WAIT_PRIVATE, seen);
                __atomic_sub_fetch(&team.sleeping, 1, __ATOMIC_SEQ_CST);
                spins = 0;
            }
        }
        seen++;
        share((size_t)k);
        if (!__atomic_sub_fetch(&team.left, 1, __ATOMIC_ACQ_REL)) futex(&team.left, FUTEX_WAKE_PRIVATE, 1);
    }
    return 0;
}

static uint64_t parallel(size_t reps) {
    cpu_set_t set;
    sched_getaffinity(0, sizeof set, &set);
    team.workers = CPU_COUNT(&set);
    uint64_t sum = 0;
    for (size_t i = 0; i < 64; i++) team.from[i] = i;
    for (size_t k = 1; k < team.workers; k++) {
        pthread_t thread;
        pthread_create(&thread, 0, worker, (void *)k);
    }
    TIMES {
        team.more = i;
        __atomic_store_n(&team.left, team.workers - 1, __ATOMIC_RELAXED);
        __atomic_add_fetch(&team.round, 1, __ATOMIC_SEQ_CST);
        if (__atomic_load_n(&team.sleeping, __ATOMIC_SEQ_CST)) futex(&team.round, FUTEX_WAKE_PRIVATE, 256);
        share(0);
        uint32_t n;
        for (int spins = 0; (n = __atomic_load_n(&team.left, __ATOMIC_ACQUIRE)); spins++)
            if (spins > 2000) futex(&team.left, FUTEX_WAIT_PRIVATE, n);
        sum += team.to[63];
    }
    return sum;
}

static int finished(pid_t child) {
    int status = 0;
    while (waitpid(child, &status, 0) < 0 && errno == EINTR) {}
    return WEXITSTATUS(status);
}

static uint64_t captured(char *const *command, int *code) {
    int in[2], out[2], err[2];
    need(!pipe2(in, O_CLOEXEC) && !pipe2(out, O_CLOEXEC) && !pipe2(err, O_CLOEXEC), "pipe");
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    posix_spawn_file_actions_adddup2(&actions, in[0], 0);
    posix_spawn_file_actions_adddup2(&actions, out[1], 1);
    posix_spawn_file_actions_adddup2(&actions, err[1], 2);
    pid_t child;
    need(!posix_spawn(&child, command[0], &actions, 0, command, environ), "posix_spawn");
    posix_spawn_file_actions_destroy(&actions);
    close(in[0]), close(in[1]), close(out[1]), close(err[1]);
    struct pollfd both[2] = {{.fd = out[0], .events = POLLIN}, {.fd = err[0], .events = POLLIN}};
    uint64_t sum = 0;
    char bytes[4096];
    for (int open = 2; open;) {
        poll(both, 2, -1);
        for (int k = 0; k < 2; k++) {
            if (!both[k].revents) continue;
            ssize_t n = read(both[k].fd, bytes, sizeof bytes);
            if (n > 0) sum += n;
            else close(both[k].fd), both[k].fd = -1, open--;
        }
    }
    *code = finished(child);
    return sum;
}

static uint64_t children(const char *what, size_t reps) {
    char *const nothing[] = {"/usr/bin/true", 0}, *const hello[] = {"/bin/echo", "hello", 0};
    uint64_t sum = 0;
    int code;
    if (IS("run_true")) TIMES captured(nothing, &code), sum += code;
    if (IS("capture_echo")) TIMES sum += captured(hello, &code);
    if (IS("start_true")) TIMES {
        pid_t child;
        need(!posix_spawn(&child, nothing[0], 0, 0, nothing, environ), "posix_spawn");
        sum += finished(child) == 0;
    }
    return sum;
}
