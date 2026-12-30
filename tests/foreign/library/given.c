#define _GNU_SOURCE
#include "given.h"
#include "no_report.h"
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#ifdef _WIN32
#define posix_memalign(at, to, bytes) ((*(at) = _aligned_malloc(bytes, to)) ? 0 : 1)
#define free _aligned_free
#endif

static atomic_size_t held, given, limit = SIZE_MAX;
static char heard[1 << 20], warned[4096], panicked[4096];
static size_t heard_len, warned_len;

static uint8_t *give(size_t bytes) {
    assert(bytes % 4096 == 0);
    if (atomic_load(&held) + bytes > atomic_load(&limit)) return NULL;
    void *at;
    if (posix_memalign(&at, 4096, bytes) != 0) return NULL;
    memset(at, 0xa5, bytes);
    atomic_fetch_add(&held, bytes);
    atomic_fetch_add(&given, 1);
    return at;
}

static void take_back(uint8_t *at, size_t bytes) {
    atomic_fetch_sub(&held, bytes);
    free(at);
}

static uint8_t *give_near(size_t bytes) {
    static _Alignas(4096) uint8_t room[1 << 25];
    size_t now = atomic_fetch_add(&held, bytes) + bytes;
    return now > sizeof room ? NULL : room + sizeof room - now;
}

static void keep(uint8_t *at, size_t bytes) { memset(at, 0xa5, bytes); }

static void hear(int32_t stream, const uint8_t *text, size_t len) {
    if (stream == 1) {
        assert(heard_len + len < sizeof heard);
        memcpy(heard + heard_len, text, len);
        heard_len += len;
    } else {
        assert(stream == 2 && warned_len + len < sizeof warned);
        memcpy(warned + warned_len, text, len);
        warned_len += len;
    }
}

static void note(const char *text) { strncpy(panicked, text, sizeof panicked - 1); }

static void *apart(void *unused) {
    (void)unused;
    for (int i = 0; i < 100; i++) {
        Notes *n = notes_new();
        assert(notes_add(n, "of a thread", 11, 500) == 0);
        assert(notes_bytes(n) > 500 * 12);
        notes_free(n);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "near")) {
        held = 4096;
        notes_memory(give_near, keep);
        Notes *n = notes_new();
        assert(notes_add(n, "a line", 6, 20000) == 0);
        notes_free(n);
        return 0;
    }
    if (argc > 1) {
        LEAVES_NO_REPORT();
        Notes *early = notes_new();
        notes_memory(give, take_back);
        notes_free(early);
        return 0;
    }
    notes_memory(give, take_back);
    Notes *n = notes_new();
    assert(given > 0 && held > 0);
    assert(notes_add(n, "a line", 6, 3) == 0);
    notes_on_output(hear);
    notes_print(n);
    assert(heard_len == 30 && memcmp(heard, "0: a line\n1: a line\n2: a line\n", 30) == 0);
    notes_on_panic(note);
    assert(notes_warn(n) == -1);
    assert(warned_len == 8 && memcmp(warned, "careful\n", 8) == 0);
    assert(heard_len == 37 && memcmp(heard + 30, "before ", 7) == 0);
    assert(strstr(panicked, "panic: index out of bounds at given.dream:"));

    assert(notes_add(n, "x", 1, 200000) == 0);
    size_t before = held;
    limit = before + (1 << 20);
    Notes *other = notes_new();
    assert(notes_add(other, "too much", 8, 10000000) == -1);
    assert(strstr(panicked, "panic: out of memory"));
    assert(notes_add(other, "too much", 8, 1) == -1);
    notes_free(other);
    assert(held <= before + (1 << 20));
    limit = SIZE_MAX;
    assert(notes_add(n, "goes on", 7, 1) == 0);
    notes_free(n);

    size_t kept = 0;
    for (int round = 0; round < 8; round++) {
        if (round == 2) kept = held;
        pthread_t all[4];
        for (int i = 0; i < 4; i++) pthread_create(&all[i], NULL, apart, NULL);
        for (int i = 0; i < 4; i++) pthread_join(all[i], NULL);
    }
    assert(held == kept);
    notes_on_output(NULL);
    n = notes_new();
    assert(notes_add(n, "ok", 2, 1) == 0);
    notes_print(n);
    int own = dup(1);
    close(1);
    notes_print(n);
    dup2(own, 1);
    notes_print(n);
    notes_free(n);
}
