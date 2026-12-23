#define _GNU_SOURCE
#include <arpa/inet.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

enum { SENDERS = 2, MOST = 1 << 21 };
typedef struct { int fd, is_heavy, busy; uint64_t next, due, state; double gap; } Conn;
typedef struct { Conn *all; int count; uint64_t start, end; uint32_t *light, *heavy; int lights, heavies; } Part;
static uint32_t light_rounds, heavy_rounds;

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

__attribute__((noinline)) static uint64_t compute(uint32_t rounds) {
    uint64_t x = rounds | 1;
    for (uint32_t i = 0; i < rounds; i++) x = (x ^ x >> 29) * 6364136223846793005ull + 1442695040888963407ull;
    return x;
}

static uint64_t gap(Conn *c) {
    c->state = c->state * 6364136223846793005ull + 1442695040888963407ull;
    return (uint64_t)(c->gap * 2 * ((c->state >> 32) / 4294967296.0)) + 1;
}

static void *drive(void *at) {
    Part *p = at;
    int ep = epoll_create1(0);
    for (int i = 0; i < p->count; i++) {
        struct epoll_event e = {.events = EPOLLIN, .data.ptr = &p->all[i]};
        epoll_ctl(ep, EPOLL_CTL_ADD, p->all[i].fd, &e);
        p->all[i].next = p->start + gap(&p->all[i]);
    }
    struct epoll_event got[256];
    for (;;) {
        uint64_t t = now();
        if (t > p->end) break;
        for (int i = 0; i < p->count; i++) {
            Conn *c = &p->all[i];
            if (c->busy || c->next > t) continue;
            uint32_t block[2] = {c->is_heavy ? heavy_rounds : light_rounds, i};
            c->due = c->next;
            c->next += gap(c);
            c->busy = 1;
            if (write(c->fd, block, 8) != 8) abort();
        }
        int n = epoll_wait(ep, got, 256, 0);
        t = now();
        for (int i = 0; i < n; i++) {
            Conn *c = got[i].data.ptr;
            uint32_t block[2];
            if (read(c->fd, block, 8) != 8) abort();
            c->busy = 0;
            uint32_t took = t - c->due;
            if (c->is_heavy) { if (p->heavies < MOST) p->heavy[p->heavies++] = took; }
            else if (p->lights < MOST) p->light[p->lights++] = took;
        }
    }
    return 0;
}

static int by_size(const void *a, const void *b) {
    uint32_t x = *(uint32_t *)a, y = *(uint32_t *)b;
    return (x > y) - (x < y);
}

static double spent(int pid) {
    char path[64], text[1024];
    snprintf(path, sizeof path, "/proc/%d/stat", pid);
    FILE *f = fopen(path, "r");
    size_t n = fread(text, 1, sizeof text - 1, f);
    fclose(f);
    text[n] = 0;
    unsigned long u, s;
    sscanf(strrchr(text, ')') + 2, "%*c %*d %*d %*d %*d %*d %*u %*u %*u %*u %*u %lu %lu", &u, &s);
    return (double)(u + s) / sysconf(_SC_CLK_TCK);
}

static void show(const char *name, Part *p, int heavy) {
    uint32_t *all = malloc(4ul * MOST * SENDERS);
    int n = 0;
    for (int i = 0; i < SENDERS; i++) {
        int k = heavy ? p[i].heavies : p[i].lights;
        memcpy(all + n, heavy ? p[i].heavy : p[i].light, 4ul * k);
        n += k;
    }
    if (!n) return;
    qsort(all, n, 4, by_size);
    printf("%s %7d  p50 %7.1f  p99 %7.1f  p99.9 %7.1f us\n", name, n, all[n / 2] / 1e3, all[(long)n * 99 / 100] / 1e3, all[(long)n * 999 / 1000] / 1e3);
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "load PID SECONDS LIGHTS LIGHT_RATE HEAVIES HEAVY_RATE HEAVY_MICROS [ROUNDS_OF_A_MICRO]\n"); return 1; }
    int pid = atoi(argv[1]), lights = atoi(argv[3]), heavies = atoi(argv[5]), count = lights + heavies, one = 1;
    double seconds = atof(argv[2]);
    uint64_t least = -1, seed = 1;
    for (int i = 0; i < 20; i++) {
        uint64_t t = now();
        if (!compute(1000000)) abort();
        t = now() - t;
        if (t < least) least = t;
    }
    uint64_t micro = argc > 8 ? strtoull(argv[8], 0, 10) : 1000000000ull / least;
    printf("%lu rounds in a microsecond\n", 1000000000ul / least);
    light_rounds = 5 * micro;
    heavy_rounds = atoi(argv[7]) * micro;
    Conn *all = calloc(count, sizeof *all);
    Part parts[SENDERS] = {0};
    int per = (count + SENDERS - 1) / SENDERS;
    for (int left = heavies, i = 0; i < count; i++) {
        struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(4710), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        if (connect(fd, (void *)&a, sizeof a)) { perror("connect"); return 1; }
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        seed = seed * 6364136223846793005ull + 1442695040888963407ull;
        int is_heavy = (seed >> 33) % (count - i) < (uint64_t)left;
        left -= is_heavy;
        all[i] = (Conn){.fd = fd, .is_heavy = is_heavy, .state = i * 7919 + 1, .gap = 1e9 / atof(argv[is_heavy ? 6 : 4])};
    }
    usleep(200000);
    double before = spent(pid);
    sleep(2);
    printf("idle, %d connections: %.2f %% of one processor\n", count, (spent(pid) - before) / 2 * 100);
    before = spent(pid);
    uint64_t start = now() + 1000000;
    pthread_t t[SENDERS];
    for (int i = 0; i < SENDERS; i++) {
        int from = i * per, to = from + per < count ? from + per : count;
        parts[i] = (Part){.all = all + from, .count = to - from, .start = start, .end = start + seconds * 1e9, .light = malloc(4ul * MOST), .heavy = malloc(4ul * MOST)};
        pthread_create(&t[i], 0, drive, &parts[i]);
    }
    for (int i = 0; i < SENDERS; i++) pthread_join(t[i], 0);
    show("short", parts, 0);
    show("long ", parts, 1);
    printf("processors busy: %.2f\n", (spent(pid) - before) / seconds);
}
