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
#include <unistd.h>

typedef struct { int fd, got; uint8_t block[8]; } Conn;

__attribute__((noinline)) static uint64_t compute(uint32_t rounds) {
    uint64_t x = rounds | 1;
    for (uint32_t i = 0; i < rounds; i++) x = (x ^ x >> 29) * 6364136223846793005ull + 1442695040888963407ull;
    return x;
}

static void *serve(void *at) {
    int ep = (int)(intptr_t)at;
    struct epoll_event all[64];
    for (;;) {
        int n = epoll_wait(ep, all, 64, -1);
        for (int i = 0; i < n; i++) {
            Conn *c = all[i].data.ptr;
            ssize_t r = read(c->fd, c->block + c->got, 8 - c->got);
            if (r <= 0) { close(c->fd); free(c); continue; }
            if ((c->got += r) < 8) continue;
            c->got = 0;
            uint32_t rounds;
            memcpy(&rounds, c->block, 4);
            if (!compute(rounds) || write(c->fd, c->block, 8) != 8) abort();
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    int cores = argc > 1 ? atoi(argv[1]) : 4, one = 1, ep[64];
    for (int i = 0; i < cores; i++) {
        pthread_t t;
        ep[i] = epoll_create1(0);
        pthread_create(&t, 0, serve, (void *)(intptr_t)ep[i]);
    }
    int l = socket(AF_INET, SOCK_STREAM, 0);
    setsockopt(l, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(4710), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (bind(l, (void *)&a, sizeof a) || listen(l, 4096)) { perror("listen"); return 1; }
    for (int next = 0;; next++) {
        Conn *c = calloc(1, sizeof *c);
        c->fd = accept4(l, 0, 0, SOCK_NONBLOCK);
        setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        struct epoll_event e = {.events = EPOLLIN, .data.ptr = c};
        epoll_ctl(ep[next % cores], EPOLL_CTL_ADD, c->fd, &e);
    }
}
