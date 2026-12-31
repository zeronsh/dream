#define _GNU_SOURCE
#include "ready.h"
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
enum { MOST = 60 };
static void *taken[MOST * 64];
static size_t sizes[MOST * 64];
static int count;
static void take_the_rest(void) {
    for (size_t part = (size_t)1 << 40; part >= 4096; part /= 2)
        while (count < MOST * 64) {
            void *p = mmap(0, part, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) break;
            taken[count] = p, sizes[count++] = part;
        }
}
static void give_back(void) {
    while (count) count--, munmap(taken[count], sizes[count]);
}
static size_t free_now(void) {
    int before = count;
    size_t all = 0;
    take_the_rest();
    while (count > before) count--, all += sizes[count], munmap(taken[count], sizes[count]);
    return all;
}
static void *asks(void *wanted) {
    size_t left = (size_t)wanted;
    void *kept = left ? mmap(0, left, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) : 0;
    if (kept == MAP_FAILED) _exit(4);
    take_the_rest();
    if (left) munmap(kept, left);
    int first = ready_ready();
    size_t left_then = first ? 0 : free_now();
    for (int i = 0; i < 20 && !first; i++) first = ready_ready();
    if (first) {
        take_the_rest();
        if (!ready_ready() || half(84) != 42) _exit(5);
        give_back();
    } else {
        if (free_now() != left_then) _exit(6);
        give_back();
        if (!ready_ready() || !ready_ready()) _exit(8);
    }
    if (half(84) != 42 || text_of(9) != 88) _exit(9);
    return (void *)(size_t)first;
}
static int in_a_child(size_t left, int on_a_thread) {
    pid_t c = fork();
    if (!c) {
        struct rlimit most = {(size_t)4 << 30, (size_t)4 << 30};
        alarm(20);
        if (setrlimit(RLIMIT_AS, &most)) _exit(3);
        void *first = 0;
        pthread_t t;
        if (!on_a_thread) first = asks((void *)left);
        else if (pthread_create(&t, 0, asks, (void *)left) || pthread_join(t, &first)) _exit(2);
        _exit(first ? 100 : 101);
    }
    int s = 1;
    if (c < 0 || waitpid(c, &s, 0) != c) abort();
    return WIFEXITED(s) ? WEXITSTATUS(s) : -WTERMSIG(s);
}
static size_t mapped(void) {
    size_t pages = 0;
    FILE *f = fopen("/proc/self/statm", "r");
    if (!f || fscanf(f, "%zu", &pages) != 1) abort();
    fclose(f);
    return pages;
}
static void *once(void *x) {
    if (!ready_ready() || half(8) != 4) abort();
    return x;
}
int main(int n, char **given) {
    if (n > 1) {
        struct timespec a, b;
        volatile int all = 0;
        ready_ready();
        clock_gettime(CLOCK_MONOTONIC, &a);
        for (int i = 0; i < 100000000; i++) all += ready_ready();
        clock_gettime(CLOCK_MONOTONIC, &b);
        printf("%s %.2f ns\n", given[1], ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec) / 1e8);
        return 0;
    }
    int yes = 0, no = 0, wrong = 0;
    for (int on_a_thread = 0; on_a_thread < 2; on_a_thread++)
        for (int i = 0; i < 300; i++) {
            size_t left = i < 100 ? (size_t)i * 4096 : i < 200 ? ((size_t)1 << 20) + (size_t)(i - 130) * 4096 : (size_t)(i - 200) << 20;
            int s = in_a_child(left, on_a_thread);
            if (s == 100) yes++;
            else if (s == 101) no++;
            else wrong++, fprintf(stderr, "%zu bytes left, %d: %d\n", left, on_a_thread, s);
        }
    pthread_t t;
    size_t before = 0;
    for (int i = 0; i < 400; i++) {
        if (pthread_create(&t, 0, once, 0) || pthread_join(t, 0)) abort();
        if (i == 20) before = mapped();
    }
    printf("%d %d %d %d", wrong, yes > 100, no > 100, mapped() > before + 64);
}
