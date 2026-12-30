#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "carried.h"
#include "no_report.h"

static pthread_t host;
static char told[4096];
static int times, elsewhere, inner;
static Desk *other;

static void nap(void) { usleep(500); }
static void hear(const char *text) {
    times++;
    elsewhere += !pthread_equal(pthread_self(), host);
    snprintf(told, sizeof told, "%s", text);
}
static void counts(const char *text) {
    if (!strncmp(text, "panic: item 0 at ", 17)) __atomic_fetch_add(&times, 1, __ATOMIC_SEQ_CST);
}
static void calls_back_and_panics(void) {
    int64_t n;
    inner = desk_plain(other, 9, &n);
}
static void tell_and_panic(const char *text) {
    int64_t n;
    if (++times < 4) assert(desk_plain(other, 9, &n) == -1);
    snprintf(told, sizeof told, "%s", text);
}

static char heard[200];
static void hears_and_panics(int32_t stream, const uint8_t *text, size_t len) {
    int64_t n;
    assert(stream == 1 && len < sizeof heard);
    memcpy(heard, text, len);
    assert(desk_plain(other, 9, &n) == -1);
}

enum { FINE, BROKEN };
struct Case {
    int way;
    const char *said;
    int lock;
};

static const struct Case items[] = {
    {1, "item 0", FINE}, {2, "item 7", FINE}, {3, "item 0", FINE}, {4, "item 2", FINE}, {5, "item 5", FINE},
    {6, "item 3", FINE}, {7, "item 4", FINE}, {8, "item 3 2", FINE}, {9, "item 5 1", FINE}, {10, "not made", FINE},
    {11, "released", FINE}, {13, "item 1", BROKEN}, {14, "item", BROKEN}, {15, "item 2", FINE},
};
static const struct Case workers[] = {
    {1, "the caller", FINE}, {2, "the last", FINE}, {3, "the caller", FINE}, {4, "the holder", BROKEN}, {5, "the giver", FINE},
};
static const struct Case scopes[] = {
    {1, "thread 1", FINE}, {2, "thread 0", FINE}, {3, "thread 1", FINE}, {4, "the body", FINE}, {5, "thread 0", FINE},
    {6, "the holder", BROKEN}, {7, "a reader", FINE}, {8, "the giver", FINE}, {9, "the giver", FINE},
    {10, "threads wait for each other's locks in a ring: none of them can go on", BROKEN}, {11, "not made", FINE},
    {12, "thread 0", FINE}, {13, "item 3", FINE},
};

static void went_on(Desk *d, const char *where, const struct Case *c, int answer) {
    char wanted[200];
    int64_t n;
    snprintf(wanted, sizeof wanted, "panic: %s at ", c->said);
    if (answer != -1 || times != 1 || elsewhere || strncmp(told, wanted, strlen(wanted))) {
        fprintf(stderr, "%s %d: %d, told %d times, %d elsewhere: %s\n", where, c->way, answer, times, elsewhere, told);
        exit(1);
    }
    times = 0;
    answer = desk_add(d, &n);
    if (c->lock == FINE ? answer || times : answer != -1 || !strstr(told, "code that held this lock to change what it guards panicked")) {
        fprintf(stderr, "%s %d: the lock afterwards: %d, %s\n", where, c->way, answer, told);
        exit(1);
    }
    assert(desk_read(d, &n) == (c->lock == FINE ? 0 : -1));
    assert(!desk_once(d, &n) && (n == 5 || n == 2));
    desk_free(d);
    times = 0;
}

#define EACH(list) for (const struct Case *c = list; c < list + sizeof list / sizeof *list; c++)

static void *adds(void *d) {
    int64_t n;
    for (int i = 0; i < 20000; i++) assert(!desk_add(d, &n));
    return 0;
}
static void *panics(void *d) {
    int64_t n;
    for (int i = 0; i < 30; i++) assert(desk_items(d, 3, nap, nap, &n) == -1);
    return 0;
}
static void from_threads(void *(*run)(void *), Desk *d) {
    pthread_t all[4];
    for (int i = 0; i < 4; i++) pthread_create(&all[i], 0, run, d);
    for (int i = 0; i < 4; i++) pthread_join(all[i], 0);
}

static pthread_t asleep[6];
static void *waits(void *way) {
    int64_t n = 5;
    int answer = way == waits ? desk_once(other, &n) : way ? desk_add(other, &n) : desk_read(other, &n);
    assert(way == waits ? !answer && n == 5 : answer == -1);
    return 0;
}
static void begin(int makes) {
    for (int i = 0; i < 6; i++) pthread_create(&asleep[i], 0, waits, makes ? (void *)waits : i % 2 ? asleep : 0);
    for (int i = 0; i < 60; i++) nap();
}
static void begin_at_a_lock(void) { begin(0); }
static void begin_at_a_once(void) { begin(1); }
static void hears_of_a_broken_lock(const char *text) {
    if (strstr(text, "code that held this lock to change what it guards panicked")) __atomic_fetch_add(&times, 1, __ATOMIC_SEQ_CST);
}
static void wakes_all_who_sleep(void) {
    int64_t n;
    other = desk_new();
    times = 0;
    desk_on_panic(hears_of_a_broken_lock);
    assert(desk_hold(other, begin_at_a_lock, &n) == -1);
    for (int i = 0; i < 6; i++) pthread_join(asleep[i], 0);
    assert(times == 6);
    assert(desk_make(other, begin_at_a_once, &n) == -1);
    for (int i = 0; i < 6; i++) pthread_join(asleep[i], 0);
    assert(desk_ended(other) == 1 && times == 6);
    desk_free(other);
}

enum { ASKERS = 10, ROUNDS = 150 };
static Desk *asked;
static void *asks(void *arg) {
    int kind = (int)((size_t)arg % 5), answer = 0;
    int64_t n = 0;
    while (!answer) {
        switch (kind) {
        case 0: answer = desk_add(asked, &n); break;
        case 1: answer = desk_read(asked, &n); break;
        case 2: answer = desk_when(asked, -7, &n); break;
        case 3: answer = desk_within(asked, -7, &n); break;
        case 4: answer = desk_add(asked, &n); if (!answer) answer = desk_when(asked, n, &n); break;
        }
    }
    assert(answer == -1);
    assert(desk_add(asked, &n) == -1 && desk_read(asked, &n) == -1);
    assert(desk_when(asked, 1, &n) == -1 && desk_within(asked, 1, &n) == -1);
    Desk *own = desk_new();
    assert(!desk_add_to_other(own, &n) && n == 1 && !desk_under_another(own, &n) && n == 2 && !desk_read(own, &n) && n == 1);
    desk_free(own);
    return 0;
}
static void waits_a_little(void) {
    static unsigned turn;
    usleep(turn++ % 7 * 100);
}
static void breaks_while_others_ask(void) {
    int64_t n;
    pthread_t all[ASKERS];
    times = 0;
    desk_on_panic(hears_of_a_broken_lock);
    for (int round = 0; round < ROUNDS; round++) {
        asked = desk_new();
        for (size_t i = 0; i < ASKERS; i++) pthread_create(&all[i], 0, asks, (void *)i);
        waits_a_little();
        int answer;
        do answer = desk_hold(asked, waits_a_little, &n); while (!answer);
        assert(answer == -1 && desk_under_another(asked, &n) == -1 && desk_add_to_other(asked, &n) == -1);
        for (int i = 0; i < ASKERS; i++) pthread_join(all[i], 0);
        desk_free(asked);
    }
    assert(times == ROUNDS * (5 * ASKERS + 2));
}

int main(int count, char **args) {
    int64_t n;
    host = pthread_self();
#ifndef _WIN32
    alarm(getenv("LIMIT") ? atoi(getenv("LIMIT")) : 200);
#endif
    if (count > 2) {
        int way = atoi(args[2]);
        LEAVES_NO_REPORT();
        if (*args[1] == 'r') desk_refused(desk_new(), way); else desk_tasks(desk_new(), way, &n);
        puts("not refused");
        return 0;
    }
    int most = atoi(args[1]);
    desk_on_panic(hear);
    other = desk_new();
    for (int turn = 0; turn < 3; turn++) {
        EACH(items) {
            Desk *d = desk_new();
            went_on(d, "items", c, desk_items(d, c->way, nap, nap, &n));
        }
        EACH(workers) {
            Desk *d = desk_new();
            struct Case one = *c;
            if (most == 1 && c->way == 1) one.said = "the caller";
            int answer = desk_workers(d, c->way, nap, &n);
            if (c->way <= 2) assert(desk_ended(d) == (uint32_t)(most - 1));
            went_on(d, "workers", &one, answer);
        }
        EACH(scopes) {
            Desk *d = desk_new();
            int answer = desk_threads(d, c->way, nap, &n);
            uint32_t ended = desk_ended(d), wanted = c->way == 1 || c->way == 5 || c->way == 11 ? 2 : c->way == 2 ? 1 : c->way == 3 ? 2 : c->way == 4 ? 3 : 0;
            if (ended != wanted) {
                fprintf(stderr, "threads %d: %u ended\n", c->way, ended);
                return 1;
            }
            went_on(d, "threads", c, answer);
        }
        Desk *d = desk_new();
        inner = 0;
        assert(!desk_items(d, 12, nap, calls_back_and_panics, &n) && n == 8 && inner == -1 && times == 1);
        times = elsewhere = 0;
        from_threads(adds, d);
        assert(!desk_read(d, &n) && n == 80000);
        desk_on_panic(counts);
        from_threads(panics, d);
        assert(times == 120);
        desk_on_panic(tell_and_panic);
        times = 0;
        assert(desk_items(d, 3, nap, nap, &n) == -1 && times == 4 && !strncmp(told, "panic: item 0 at ", 17));
        desk_on_panic(hear);
        desk_on_output(hears_and_panics);
        times = elsewhere = 0;
        assert(desk_says(d, &n) == -1 && times == 2 && !strcmp(heard, "half a line"));
        assert(!strncmp(told, "panic: after half a line at ", 28));
        desk_on_output(NULL);
        times = elsewhere = 0;
        desk_free(d);
    }
    desk_free(other);
    for (int turn = 0; turn < 10; turn++) wakes_all_who_sleep();
    breaks_while_others_ask();
    puts("ok");
}
