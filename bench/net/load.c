#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

typedef struct { int fd; int waiting; size_t missing; uint64_t sent_at; } Connection;
typedef struct { int index, connections; uint64_t done, bytes, histogram[4096]; } Worker;

static struct sockaddr_in address;
static char *batch;
static size_t batch_len, response_len;
static int pipeline, first_cpu;
static volatile int stop, counting;

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

static void die(const char *what) { perror(what); exit(1); }

static int open_connection(void) {
    int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
    if (fd < 0) die("socket");
    if (connect(fd, (struct sockaddr *)&address, sizeof address)) die("connect");
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    fcntl(fd, F_SETFL, O_NONBLOCK);
    return fd;
}

static void send_batch(Connection *c) {
    if (send(c->fd, batch, batch_len, MSG_NOSIGNAL) != (ssize_t)batch_len) die("send");
    c->missing = response_len * pipeline;
    c->sent_at = now();
}

static int bucket(uint64_t ns) {
    if (ns < 64) return ns;
    int log = 63 - __builtin_clzll(ns);
    int b = (log - 5) * 32 + ((ns >> (log - 5)) & 31) + 32;
    return b < 4095 ? b : 4095;
}
static uint64_t bucket_value(int b) {
    if (b < 64) return b;
    int log = (b - 32) / 32 + 5;
    return (1ull << log) + ((uint64_t)((b - 32) % 32) << (log - 5));
}

static void *work(void *arg) {
    Worker *w = arg;
    if (first_cpu >= 0) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(first_cpu + w->index, &set);
        sched_setaffinity(0, sizeof set, &set);
    }
    static __thread char buffer[1 << 18];
    int ep = epoll_create1(0);
    Connection *all = calloc(w->connections, sizeof *all);
    for (int i = 0; i < w->connections; i++) {
        all[i].fd = open_connection();
        struct epoll_event e = {.events = EPOLLIN, .data.ptr = &all[i]};
        epoll_ctl(ep, EPOLL_CTL_ADD, all[i].fd, &e);
    }
    for (int i = 0; i < w->connections; i++) send_batch(&all[i]);
    struct epoll_event events[256];
    while (!stop) {
        int n = epoll_wait(ep, events, 256, 100);
        for (int i = 0; i < n; i++) {
            Connection *c = events[i].data.ptr;
            ssize_t got = recv(c->fd, buffer, sizeof buffer, 0);
            if (got <= 0) {
                if (got < 0 && errno == EAGAIN) continue;
                die("the server closed a connection");
            }
            if ((size_t)got > c->missing) { fprintf(stderr, "unexpected bytes\n"); exit(1); }
            c->missing -= got;
            if (c->missing) continue;
            if (counting) {
                w->done += pipeline;
                w->histogram[bucket(now() - c->sent_at)]++;
            }
            send_batch(c);
        }
    }
    return 0;
}

static size_t measure_response(const char *request, size_t len, int echo) {
    if (echo) return len;
    int fd = open_connection();
    if (send(fd, request, len, 0) != (ssize_t)len) die("send");
    char buffer[65536];
    size_t have = 0;
    for (;;) {
        fcntl(fd, F_SETFL, 0);
        ssize_t n = recv(fd, buffer + have, sizeof buffer - 1 - have, 0);
        if (n <= 0) die("first response");
        have += n;
        buffer[have] = 0;
        char *end = strstr(buffer, "\r\n\r\n"), *length = strcasestr(buffer, "content-length:");
        if (!end || !length) continue;
        size_t total = end + 4 - buffer + strtoul(length + 15, 0, 10);
        if (have >= total) { close(fd); return total; }
    }
}

static double cpu_seconds(int pid) {
    char path[64], text[1024];
    snprintf(path, sizeof path, "/proc/%d/schedstat", pid);
    FILE *f = fopen(path, "r");
    if (!f) return 0;
    double total = 0;
    fclose(f);
    snprintf(path, sizeof path, "ls /proc/%d/task", pid);
    FILE *list = popen(path, "r");
    while (fgets(text, sizeof text, list)) {
        int task = atoi(text);
        char at[96];
        snprintf(at, sizeof at, "/proc/%d/task/%d/schedstat", pid, task);
        FILE *g = fopen(at, "r");
        unsigned long long ran = 0;
        if (g) { if (fscanf(g, "%llu", &ran) != 1) ran = 0; fclose(g); }
        total += ran / 1e9;
    }
    pclose(list);
    return total;
}

int main(int argc, char **argv) {
    int port = 8080, connections = 64, threads = 2, pid = 0, echo = 0;
    double seconds = 3;
    const char *path = "/plaintext";
    pipeline = 1;
    first_cpu = -1;
    for (int o; (o = getopt(argc, argv, "p:c:t:d:P:s:C:u:e:")) != -1;) {
        if (o == 'p') port = atoi(optarg);
        if (o == 'c') connections = atoi(optarg);
        if (o == 't') threads = atoi(optarg);
        if (o == 'd') seconds = atof(optarg);
        if (o == 'P') pipeline = atoi(optarg);
        if (o == 's') pid = atoi(optarg);
        if (o == 'C') first_cpu = atoi(optarg);
        if (o == 'u') path = optarg;
        if (o == 'e') echo = atoi(optarg);
    }
    address.sin_family = AF_INET;
    address.sin_port = htons(port);
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    char request[65536];
    size_t len;
    if (echo) { memset(request, 'x', echo); len = echo; }
    else len = snprintf(request, sizeof request, "GET %s HTTP/1.1\r\nHost: localhost:%d\r\nUser-Agent: load\r\nAccept: text/plain,text/html;q=0.9,*/*;q=0.8\r\n\r\n", path, port);
    batch = malloc(len * pipeline);
    for (int i = 0; i < pipeline; i++) memcpy(batch + i * len, request, len);
    batch_len = len * pipeline;
    response_len = measure_response(request, len, echo);
    pthread_t ids[64];
    Worker *workers = calloc(threads, sizeof *workers);
    for (int i = 0; i < threads; i++) {
        workers[i].index = i;
        workers[i].connections = connections / threads + (i < connections % threads);
        pthread_create(&ids[i], 0, work, &workers[i]);
    }
    usleep(500000);
    double cpu = pid ? cpu_seconds(pid) : 0;
    uint64_t start = now();
    counting = 1;
    usleep(seconds * 1e6);
    counting = 0;
    double wall = (now() - start) / 1e9;
    cpu = pid ? cpu_seconds(pid) - cpu : 0;
    stop = 1;
    uint64_t done = 0, histogram[4096] = {0}, samples = 0;
    for (int i = 0; i < threads; i++) {
        pthread_join(ids[i], 0);
        done += workers[i].done;
        for (int k = 0; k < 4096; k++) { histogram[k] += workers[i].histogram[k]; samples += workers[i].histogram[k]; }
    }
    uint64_t p50 = 0, p99 = 0, seen = 0;
    for (int k = 0; k < 4096; k++) {
        seen += histogram[k];
        if (!p50 && seen * 2 >= samples) p50 = bucket_value(k);
        if (!p99 && seen * 100 >= samples * 99) p99 = bucket_value(k);
    }
    printf("%8.0f req/s", done / wall);
    if (pid) printf("  %8.0f req/cpu-s  %4.0f%% cpu", done / cpu, 100 * cpu / wall);
    printf("  p50 %6.0f us  p99 %6.0f us\n", p50 / 1e3, p99 / 1e3);
}
