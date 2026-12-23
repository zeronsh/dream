#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/tcp.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

enum { BUCKETS = 4096 };
typedef struct { int fd, connecting, greets; const char *end; size_t missing, unsent; uint64_t sent_at; SSL *tls; uint32_t watched; } Connection;
typedef struct { int index, connections; uint64_t done, histogram[BUCKETS]; } Worker;

static struct sockaddr_in address;
static char *batch;
static char *greeting;
static size_t batch_len, response_len, greeting_len, welcome_len;
static int pipeline = 1, first_cpu = -1, one_shot, resumes;
static volatile int stop, counting;
static SSL_CTX *tls;
static __thread SSL_SESSION *session;

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}

static void die(const char *what) { perror(what); exit(1); }

static int keep_session(SSL *ssl, SSL_SESSION *given) {
    (void)ssl;
    if (session) SSL_SESSION_free(session);
    session = given;
    return 1;
}

static void open_connection(Connection *c, int waits) {
    int one = 1;
    c->fd = socket(AF_INET, SOCK_STREAM | (waits ? 0 : SOCK_NONBLOCK), 0);
    if (c->fd < 0) die("socket");
    setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    if (one_shot) {
        struct linger hard = {1, 0};
        setsockopt(c->fd, SOL_SOCKET, SO_LINGER, &hard, sizeof hard);
    }
    if (connect(c->fd, (struct sockaddr *)&address, sizeof address) && errno != EINPROGRESS) die("connect");
    c->connecting = !waits;
    c->watched = 0;
    if (tls) {
        c->tls = SSL_new(tls);
        SSL_set_fd(c->tls, c->fd);
        SSL_set_tlsext_host_name(c->tls, "localhost");
        if (resumes && session) SSL_set_session(c->tls, session);
        SSL_set_connect_state(c->tls);
    }
}

static ssize_t take(Connection *c, char *into, size_t most) {
    if (!tls) return recv(c->fd, into, most, 0);
    ERR_clear_error();
    int n = SSL_read(c->tls, into, most);
    if (n > 0) return n;
    int why = SSL_get_error(c->tls, n);
    if (why == SSL_ERROR_WANT_READ || why == SSL_ERROR_WANT_WRITE) { errno = EAGAIN; return -1; }
    return 0;
}

static ssize_t give(Connection *c, const char *from, size_t len) {
    if (!tls) return send(c->fd, from, len, MSG_NOSIGNAL);
    ERR_clear_error();
    int n = SSL_write(c->tls, from, len);
    if (n > 0) return n;
    int why = SSL_get_error(c->tls, n);
    if (why == SSL_ERROR_WANT_READ || why == SSL_ERROR_WANT_WRITE) { errno = EAGAIN; return -1; }
    return 0;
}

static void watch(int ep, Connection *c, uint32_t wanted) {
    if (c->watched == wanted) return;
    struct epoll_event e = {.events = wanted, .data.ptr = c};
    if (epoll_ctl(ep, c->watched ? EPOLL_CTL_MOD : EPOLL_CTL_ADD, c->fd, &e)) die("epoll_ctl");
    c->watched = wanted;
}

static void push(int ep, Connection *c) {
    while (c->unsent) {
        ssize_t n = give(c, c->end - c->unsent, c->unsent);
        if (n <= 0) {
            if (n == 0 || errno != EAGAIN) die("send");
            watch(ep, c, EPOLLIN | EPOLLOUT);
            return;
        }
        c->unsent -= n;
    }
    watch(ep, c, EPOLLIN);
}

static void begin(int ep, Connection *c) {
    c->greets = greeting_len && !c->greets && !c->end;
    c->unsent = c->greets ? greeting_len : batch_len;
    c->missing = c->greets ? welcome_len : response_len * pipeline;
    c->end = (c->greets ? greeting : batch) + c->unsent;
    push(ep, c);
}

static int bucket(uint64_t ns) {
    if (ns < 64) return ns;
    int log = 63 - __builtin_clzll(ns);
    int b = (log - 5) * 32 + ((ns >> (log - 5)) & 31) + 32;
    return b < BUCKETS - 1 ? b : BUCKETS - 1;
}
static uint64_t value_of(int b) {
    if (b < 64) return b;
    int log = (b - 32) / 32 + 5;
    return (1ull << log) + ((uint64_t)((b - 32) % 32) << (log - 5));
}

static void end(Connection *c) {
    if (c->tls) { SSL_set_shutdown(c->tls, SSL_SENT_SHUTDOWN | SSL_RECEIVED_SHUTDOWN); SSL_free(c->tls); c->tls = 0; }
    close(c->fd);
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
        open_connection(&all[i], 0);
        all[i].sent_at = now();
        watch(ep, &all[i], EPOLLIN | EPOLLOUT);
    }
    struct epoll_event events[256];
    while (!stop) {
        int n = epoll_wait(ep, events, 256, 100);
        for (int i = 0; i < n; i++) {
            Connection *c = events[i].data.ptr;
            if (c->connecting) {
                if (events[i].events & (EPOLLERR | EPOLLHUP)) die("connect");
                c->connecting = 0;
                if (!one_shot) c->sent_at = now();
                begin(ep, c);
                continue;
            }
            if (c->unsent) push(ep, c);
            if (!(events[i].events & (EPOLLIN | EPOLLHUP | EPOLLERR))) continue;
            for (;;) {
                ssize_t got = take(c, buffer, sizeof buffer);
                if (got <= 0) {
                    if (got < 0 && errno == EAGAIN) break;
                    fprintf(stderr, "the server closed a connection\n");
                    exit(1);
                }
                if ((size_t)got > c->missing) { fprintf(stderr, "unexpected bytes\n"); exit(1); }
                c->missing -= got;
                if (!c->missing) {
                    uint64_t at = now();
                    if (counting && !c->greets) { w->done += pipeline; w->histogram[bucket(at - c->sent_at)]++; }
                    c->sent_at = at;
                    if (one_shot) {
                        end(c);
                        open_connection(c, 0);
                        watch(ep, c, EPOLLIN | EPOLLOUT);
                        break;
                    }
                    begin(ep, c);
                }
                if (!tls && (size_t)got < sizeof buffer) break;
            }
        }
    }
    return 0;
}

static size_t measure_response(const char *request, size_t len, int upgrades) {
    Connection c = {0};
    open_connection(&c, 1);
    for (size_t at = 0; at < len;) {
        ssize_t n = give(&c, request + at, len - at);
        if (n <= 0) die("send");
        at += n;
    }
    size_t most = 1 << 26, have = 0;
    char *buffer = malloc(most);
    for (;;) {
        ssize_t n = take(&c, buffer + have, most - 1 - have);
        if (n <= 0) { fprintf(stderr, "the first response did not come\n"); exit(1); }
        have += n;
        buffer[have] = 0;
        char *head = strstr(buffer, "\r\n\r\n"), *length = strcasestr(buffer, "content-length:");
        if (head && upgrades && !strncmp(buffer + 9, "101", 3)) { end(&c); return head + 4 - buffer; }
        if (!head || !length || length > head) continue;
        if (strncmp(buffer + 9, "200", 3)) { fprintf(stderr, "%.80s\n", buffer); exit(1); }
        size_t total = head + 4 - buffer + strtoul(length + 15, 0, 10);
        if (have >= total) { end(&c); free(buffer); return total; }
    }
}

int main(int argc, char **argv) {
    int port = 8080, connections = 64, threads = 2, body = 0, echo = 0, socket_text = -1, secure = 0;
    double seconds = 3, warm = 0.3, after = 0;
    const char *path = "/plaintext";
    for (int o; (o = getopt(argc, argv, "p:c:t:d:P:C:u:e:b:w:a:W:s1r")) != -1;) {
        if (o == 'p') port = atoi(optarg);
        if (o == 'c') connections = atoi(optarg);
        if (o == 't') threads = atoi(optarg);
        if (o == 'd') seconds = atof(optarg);
        if (o == 'w') warm = atof(optarg);
        if (o == 'a') after = atof(optarg);
        if (o == 'P') pipeline = atoi(optarg);
        if (o == 'C') first_cpu = atoi(optarg);
        if (o == 'u') path = optarg;
        if (o == 'e') echo = atoi(optarg);
        if (o == 'W') socket_text = atoi(optarg);
        if (o == 'b') body = atoi(optarg);
        if (o == 's') secure = 1;
        if (o == '1') one_shot = 1;
        if (o == 'r') resumes = 1;
    }
    signal(SIGPIPE, SIG_IGN);
    if (threads > connections) threads = connections;
    if (secure) {
        tls = SSL_CTX_new(TLS_client_method());
        SSL_CTX_set_min_proto_version(tls, TLS1_3_VERSION);
        SSL_CTX_set_mode(tls, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
        SSL_CTX_set_session_cache_mode(tls, SSL_SESS_CACHE_CLIENT | SSL_SESS_CACHE_NO_INTERNAL);
        SSL_CTX_sess_set_new_cb(tls, keep_session);
    }
    address.sin_family = AF_INET;
    address.sin_port = htons(port);
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    char *request = malloc(4096 + body + echo + (socket_text > 0 ? socket_text : 0));
    size_t len;
    if (echo) { memset(request, 'x', echo); len = response_len = echo; }
    else if (socket_text >= 0) {
        greeting = malloc(1024);
        greeting_len = sprintf(greeting, "GET %s HTTP/1.1\r\nHost: localhost:%d\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n", path, port);
        welcome_len = measure_response(greeting, greeting_len, 1);
        unsigned char *to = (unsigned char *)request, mask[4] = {0x37, 0xfa, 0x21, 0x3d};
        *to++ = 0x82;
        if (socket_text < 126) *to++ = 0x80 | socket_text;
        else if (socket_text < 65536) { *to++ = 0xfe; *to++ = socket_text >> 8; *to++ = socket_text; }
        else { *to++ = 0xff; for (int i = 7; i >= 0; i--) *to++ = (uint64_t)socket_text >> 8 * i; }
        response_len = to - (unsigned char *)request + socket_text;
        memcpy(to, mask, 4);
        to += 4;
        for (int i = 0; i < socket_text; i++) to[i] = 'x' ^ mask[i & 3];
        len = response_len + 4;
    }
    else {
        len = sprintf(request, "%s %s HTTP/1.1\r\nHost: localhost:%d\r\nUser-Agent: load\r\nAccept: text/plain,text/html;q=0.9,*/*;q=0.8\r\n", body ? "POST" : "GET", path, port);
        if (body) len += sprintf(request + len, "Content-Type: application/octet-stream\r\nContent-Length: %d\r\n", body);
        len += sprintf(request + len, "\r\n");
        memset(request + len, 'x', body);
        len += body;
        response_len = measure_response(request, len, 0);
    }
    batch = malloc(len * pipeline);
    for (int i = 0; i < pipeline; i++) memcpy(batch + i * len, request, len);
    batch_len = len * pipeline;
    pthread_t ids[64];
    Worker *workers = calloc(threads, sizeof *workers);
    for (int i = 0; i < threads; i++) {
        workers[i].index = i;
        workers[i].connections = connections / threads + (i < connections % threads);
        pthread_create(&ids[i], 0, work, &workers[i]);
    }
    usleep(warm * 1e6);
    uint64_t start = now();
    counting = 1;
    usleep(seconds * 1e6);
    counting = 0;
    double wall = (now() - start) / 1e9;
    usleep(20000);
    uint64_t done = 0, histogram[BUCKETS] = {0}, samples = 0;
    for (int i = 0; i < threads; i++) {
        done += workers[i].done;
        for (int k = 0; k < BUCKETS; k++) { histogram[k] += workers[i].histogram[k]; samples += workers[i].histogram[k]; }
    }
    uint64_t marks[3] = {0}, seen = 0;
    const double shares[3] = {0.5, 0.99, 0.999};
    for (int k = 0; k < BUCKETS; k++) {
        seen += histogram[k];
        for (int m = 0; m < 3; m++) if (!marks[m] && seen >= shares[m] * samples && seen) marks[m] = value_of(k);
    }
    printf("{\"rate\": %.0f, \"p50\": %.1f, \"p99\": %.1f, \"p999\": %.1f, \"done\": %lu, \"seconds\": %.3f, \"answer\": %zu}\n",
        done / wall, marks[0] / 1e3, marks[1] / 1e3, marks[2] / 1e3, done, wall, response_len);
    fflush(stdout);
    if (after > 0) {
        usleep(100000);
        uint64_t before = done, later = 0;
        start = now();
        counting = 1;
        usleep(after * 1e6);
        counting = 0;
        wall = (now() - start) / 1e9;
        usleep(20000);
        for (int i = 0; i < threads; i++) later += workers[i].done;
        printf("%.0f\n", (later - before) / wall);
        fflush(stdout);
        usleep(100000);
    }
    exit(0);
}
