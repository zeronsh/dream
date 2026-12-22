#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

typedef struct { int fd; unsigned have; char buffer[16384]; } Connection;
static int port = 8080, echo = 0;

static char date_header[64];
static time_t date_at;

static size_t respond(char *out, int found) {
    struct timespec t;
    clock_gettime(CLOCK_REALTIME_COARSE, &t);
    if (t.tv_sec != date_at) {
        date_at = t.tv_sec;
        struct tm tm;
        gmtime_r(&t.tv_sec, &tm);
        strftime(date_header, sizeof date_header, "Date: %a, %d %b %Y %H:%M:%S GMT\r\n", &tm);
    }
    const char *body = found ? "Hello, World!" : "not found";
    return sprintf(out, "HTTP/1.1 %s\r\nContent-Type: text/plain\r\nContent-Length: %zu\r\n%s\r\n%s", found ? "200 OK" : "404 Not Found", strlen(body), date_header, body);
}

static int parse(const char *at, size_t len, int *found) {
    const char *end = memmem(at, len, "\r\n\r\n", 4);
    if (!end) return 0;
    const char *space = memchr(at, ' ', end - at);
    if (!space) return -1;
    const char *second = memchr(space + 1, ' ', end - space - 1);
    if (!second) return -1;
    *found = second - space - 1 == 10 && !memcmp(space + 1, "/plaintext", 10);
    const char *line = memchr(second, '\n', end + 2 - second);
    while (line && line + 1 < end) {
        const char *next = memchr(line + 1, '\n', end + 2 - line - 1);
        const char *colon = memchr(line + 1, ':', next ? next - line - 1 : end - line - 1);
        if (!colon) return -1;
        line = next;
    }
    return end + 4 - at;
}

static void serve(int ep, Connection *c) {
    static __thread char out[1 << 17];
    for (;;) {
        ssize_t n = recv(c->fd, c->buffer + c->have, sizeof c->buffer - c->have, 0);
        if (n < 0 && errno == EAGAIN) return;
        if (n <= 0) { close(c->fd); free(c); return; }
        if (echo) {
            if (send(c->fd, c->buffer, n, MSG_NOSIGNAL) != n) { close(c->fd); free(c); return; }
            if ((size_t)n < sizeof c->buffer) return;
            continue;
        }
        size_t space = sizeof c->buffer - c->have, at = 0, filled = 0;
        c->have += n;
        while (at < c->have) {
            int found, used = parse(c->buffer + at, c->have - at, &found);
            if (used < 0) { close(c->fd); free(c); return; }
            if (!used) break;
            filled += respond(out + filled, found);
            at += used;
        }
        memmove(c->buffer, c->buffer + at, c->have - at);
        c->have -= at;
        if (filled && send(c->fd, out, filled, MSG_NOSIGNAL) != (ssize_t)filled) { close(c->fd); free(c); return; }
        if ((size_t)n < space) return;
    }
}

static void *run(void *unused) {
    int listener = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0), one = 1;
    setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    setsockopt(listener, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (bind(listener, (struct sockaddr *)&a, sizeof a) || listen(listener, 4096)) { perror("listen"); exit(1); }
    int ep = epoll_create1(0);
    struct epoll_event e = {.events = EPOLLIN, .data.ptr = 0};
    epoll_ctl(ep, EPOLL_CTL_ADD, listener, &e);
    struct epoll_event events[256];
    for (;;) {
        int n = epoll_wait(ep, events, 256, -1);
        for (int i = 0; i < n; i++) {
            if (events[i].data.ptr) { serve(ep, events[i].data.ptr); continue; }
            int fd;
            while ((fd = accept4(listener, 0, 0, SOCK_NONBLOCK)) >= 0) {
                setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
                Connection *c = malloc(sizeof *c);
                c->fd = fd;
                c->have = 0;
                struct epoll_event w = {.events = EPOLLIN | EPOLLRDHUP | EPOLLET, .data.ptr = c};
                epoll_ctl(ep, EPOLL_CTL_ADD, fd, &w);
            }
        }
    }
    return unused;
}

int main(int argc, char **argv) {
    int threads = 1;
    if (argc > 1) port = atoi(argv[1]);
    if (argc > 2) threads = atoi(argv[2]);
    if (argc > 3) echo = !strcmp(argv[3], "echo");
    pthread_t id;
    for (int i = 1; i < threads; i++) pthread_create(&id, 0, run, 0);
    run(0);
}
