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

typedef struct { int fd; size_t have; char block[8192]; } Connection;
static int port;

static size_t answer(char *out, const char *head, size_t len) {
    char date[64], body[128];
    time_t now = time(NULL);
    struct tm tm;
    strftime(date, sizeof date, "%a, %d %b %Y %H:%M:%S GMT", gmtime_r(&now, &tm));
    unsigned long id;
    char after;
    if (len < 5 || memcmp(head, "GET ", 4)) return sprintf(out, "HTTP/1.1 405 Method Not Allowed\r\ndate: %s\r\ncontent-length: 0\r\n\r\n", date);
    if (sscanf(head + 4, "/users/%lu%c", &id, &after) != 2 || after != ' ') return sprintf(out, "HTTP/1.1 404 Not Found\r\ndate: %s\r\ncontent-length: 0\r\n\r\n", date);
    int size = sprintf(body, "{\"id\":%lu,\"name\":\"user %lu\",\"tags\":[\"new\",\"paid\"]}", id, id);
    return sprintf(out, "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ndate: %s\r\ncontent-length: %d\r\n\r\n%s", date, size, body);
}

static int serve(Connection *c) {
    ssize_t n = recv(c->fd, c->block + c->have, sizeof c->block - 1 - c->have, 0);
    if (n <= 0) return n < 0 && errno == EAGAIN;
    c->have += n;
    c->block[c->have] = 0;
    char out[16384];
    size_t made = 0;
    char *at = c->block, *end;
    while ((end = strstr(at, "\r\n\r\n"))) {
        if (made + 512 > sizeof out) {
            if (send(c->fd, out, made, MSG_NOSIGNAL) != made) return 0;
            made = 0;
        }
        made += answer(out + made, at, end - at);
        at = end + 4;
    }
    c->have -= at - c->block;
    memmove(c->block, at, c->have);
    return c->have < sizeof c->block - 1 && (!made || send(c->fd, out, made, MSG_NOSIGNAL) == made);
}

static void *run(void *none) {
    int one = 1, listener = socket(AF_INET, SOCK_STREAM, 0), poll = epoll_create1(0);
    struct sockaddr_in at = {AF_INET, htons(port), {htonl(INADDR_LOOPBACK)}};
    setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    setsockopt(listener, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one);
    if (bind(listener, (void *)&at, sizeof at) || listen(listener, 1024)) perror("listen"), exit(1);
    epoll_ctl(poll, EPOLL_CTL_ADD, listener, &(struct epoll_event){EPOLLIN, {.ptr = NULL}});
    struct epoll_event events[256];
    for (;;) {
        int count = epoll_wait(poll, events, 256, -1);
        for (int i = 0; i < count; i++) {
            Connection *c = events[i].data.ptr;
            if (!c) {
                c = malloc(sizeof *c);
                *c = (Connection){.fd = accept4(listener, NULL, NULL, SOCK_NONBLOCK)};
                setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
                epoll_ctl(poll, EPOLL_CTL_ADD, c->fd, &(struct epoll_event){EPOLLIN, {.ptr = c}});
            } else if (!serve(c)) {
                close(c->fd);
                free(c);
            }
        }
    }
    return none;
}

int main(int argc, char **argv) {
    port = atoi(argv[1]);
    int cores = atoi(argv[2]);
    pthread_t threads[64];
    for (int i = 1; i < cores; i++) pthread_create(&threads[i], NULL, run, NULL);
    run(NULL);
}
