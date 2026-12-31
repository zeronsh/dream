#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
size_t own_text(uint64_t x);
static int first_call(size_t limit, size_t left) {
    pid_t c = fork();
    if (!c) {
        struct rlimit most = {limit, limit};
        alarm(20);
        if (limit && setrlimit(RLIMIT_AS, &most)) _exit(3);
        int taken = 0;
        if (left) {
            void *kept = mmap(0, left, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (kept == MAP_FAILED) _exit(4);
            for (size_t part = (size_t)1 << 40; part >= 4096; part /= 2)
                while (mmap(0, part, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) != MAP_FAILED) taken++;
            munmap(kept, left);
        }
        _exit(own_text(9) != 88 || (left && !taken));
    }
    int s = 1;
    if (c < 0 || waitpid(c, &s, 0) != c) abort();
    return s;
}
int main(int n, char **given) {
    (void)given;
    if (n > 1) return first_call(0, 0) != 0;
    static const size_t limits[] = {1000000, 1192960, 4000000, 4194304, 5000000, 100001, 300007};
    static const size_t lefts[] = {0, 1 << 20, 3 << 20, 9 << 20, 20 << 20, 70 << 20};
    uint64_t x = 88172645463325252u;
    int wrong = 0;
    for (int i = 0; i < 200; i++) {
        x ^= x << 13, x ^= x >> 7, x ^= x << 17;
        size_t limit = i < 7 ? limits[i] : 100000 + x % 60000000;
        for (int k = 0; k < 6; k++) {
            int s = first_call(limit << 10, lefts[k] ? lefts[k] + (x >> 20) % 200 * 4096 + (1 << 20) : 0);
            if (s) wrong++, fprintf(stderr, "%zu KB, %zu bytes left: %d\n", limit, lefts[k], s);
        }
    }
    for (int i = 0; i < 7; i++)
        for (size_t size = limits[i] * 32 & ~(size_t)131071; size >= (size_t)3 << 20; size /= 2)
            for (int page = -24; page < 104; page++) {
                size_t left = size + page * 4096;
                int s = first_call(limits[i] << 10, left);
                if (s) wrong++, fprintf(stderr, "%zu KB, %zu bytes left, near %zu: %d\n", limits[i], left, size, s);
            }
    int s = first_call((size_t)2000000 << 10, 65536);
    printf("%d %d", wrong, WIFSIGNALED(s) && WTERMSIG(s) != SIGALRM);
}
