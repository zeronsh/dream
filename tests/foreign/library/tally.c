#include "tally.h"
#include "no_report.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static Tally *shared;
static int calls;
static int is(const char *text, size_t len, const char *wanted) { return len == strlen(wanted) && !memcmp(text, wanted, len); }
static void counts(void) { calls++; }
static void uses_it_again(void) { tally_count(shared); }
static void changes_it_again(void) { tally_forget(shared); }
static void looks_again(void) { calls += (int)tally_count(shared) + (int)tally_longest(shared); }

static void looks_at_nothing(void) { tally_count(0); }

static void *looks(void *arg) {
    size_t *sum = arg;
    for (int i = 0; i < 20000; i++) *sum += tally_longest(shared) + tally_count(shared);
    return 0;
}
static void *lives(void *arg) {
    (void)arg;
    for (int i = 0; i < 2000; i++) {
        Tally *t = tally_new();
        char word[16];
        uint64_t n;
        for (int k = 0; k < 20; k++) assert(!tally_add(t, word, (size_t)snprintf(word, 16, "%d", k), &n) && n == 1);
        assert(tally_end(t) == 20);
    }
    return 0;
}

static void works(void) {
    Tally *t = tally_new(), *u = 0;
    uint64_t n = 0;
    size_t len = 9;
    for (int i = 0; i < 200000; i++) {
        char word[16];
        int size = snprintf(word, 16, "word%d", i % 1000);
        assert(!tally_add(t, word, (size_t)size, &n) && n == (uint64_t)(i / 1000 + 1));
    }
    assert(tally_count(t) == 1000 && tally_longest(t) == 7);
    n = 5;
    assert(tally_add(t, "", 0, &n) == TallyError_Empty && tally_add(t, NULL, 0, &n) == TallyError_Empty && n == 5);
    char *long_word = calloc(1, 2000);
    assert(tally_add(t, long_word, 2000, &n) == TallyError_TooLong);
    free(long_word);
    const char *word = tally_word(t, 7, &len);
    assert(is(word, len, "word7") && tally_word(t, 1000, &len) && len == 0);
    for (int i = 0; i < 2000; i++) word = tally_joined(t, ", ", 2, &len);
    assert(len == 8888 && !memcmp(word, "word0, word1, ", 14));
    const uint32_t *all;
    assert(!tally_counts(t, &all, &len) && len == 1000 && all[999] == 200);
    const uint64_t *squares = tally_squares(t, &len);
    assert(len == 1000 && squares[3] == 40000);
    assert(!tally_of("a b a", 5, &u) && tally_count(u) == 2);
    tally_take_over(u, t);
    assert(tally_count(u) == 1002);
    Tally *none = 0;
    assert(tally_of("a  b", 4, &none) == TallyError_Empty && !none);
    tally_forget(u);
    assert(tally_counts(u, &all, &len) == TallyError_Empty);
    tally_during(u, counts);
    shared = t;
    assert(tally_while_seen(t, looks_again) == 1000 && calls == 1008);
    tally_free(t);
    tally_free(NULL);
    assert(tally_end(u) == 1);

    Chain *c = chain_new();
    for (int i = 0; i < 1000; i++) chain_add(c, i);
    assert(chain_sum(c) == 499500);
    chain_free(c);

    double xs[3] = {1, 2, 3.5};
    double_all(xs, 3);
    assert(sum_of(xs, 3) == 13 && sum_of(NULL, 0) == 0);
    int32_t h = 0;
    assert(!half(8, &h) && h == 4 && half(3, &h) == Refusal_ODD && half(-3, &h) == Refusal_NEGATIVE && h == 4);
    assert(!no_negative(3) && no_negative(-3) == Refusal_NEGATIVE);
}

static void works_in_threads(void) {
    pthread_t all[8];
    size_t sums[4] = {0};
    assert(!tally_of("one two three", 13, &shared));
    for (int i = 0; i < 8; i++) pthread_create(&all[i], 0, i < 4 ? looks : lives, i < 4 ? &sums[i] : 0);
    for (int i = 0; i < 8; i++) pthread_join(all[i], 0);
    for (int i = 0; i < 4; i++) assert(sums[i] == 160000);
    tally_free(shared);
}

static char told[512];
static int times;
static void tell(const char *text) {
    times++;
    snprintf(told, sizeof told, "%s", text);
}
static Tally *full(int count) {
    Tally *t = tally_new();
    uint64_t n;
    char word[16];
    for (int i = 0; i < count; i++) assert(!tally_add(t, word, (size_t)snprintf(word, 16, "word%d", i), &n));
    return t;
}
static void panics_inside(void) {
    uint64_t n;
    assert(tally_risky(shared, 3, &n) == -1);
    tally_free(shared);
}
static int was_told(const char *text) { return !strncmp(told, text, strlen(text)) && strstr(told, ".dream:"); }

static void *survives(void *arg) {
    int rounds = arg ? *(int *)arg : 200;
    uint64_t n = 5;
    size_t len = 6;
    for (int i = 0; i < rounds; i++) {
        Tally *t = full(20), *other = full(5), *made = 0;
        assert(!tally_risky(t, 2, &n) && n == 1);
        assert(tally_seen_at(t, 99, &len) == -1 && !tally_seen_at(t, 0, &len) && len == 5);
        assert(tally_risky(t, 99, &n) == -1 && n == 1);
        assert(tally_risky(t, 2, &n) == -1 && tally_add(t, "a", 1, &n) == -1);
        assert(!tally_risky(other, 2, &n) && tally_count(other) == 6);
        tally_free(t);
        assert(tally_add(t, "a", 1, &n) == -1);
        assert(tally_made_of(0, &made) == -1 && !made);
        assert(!tally_made_of(4, &made) && !tally_last(made, 0, &len) && len == 2);
        assert(tally_last(other, 77, &len) == -1 && tally_last(other, 0, &len) == -1 && len == 2);
        assert(tally_add(0, "a", 1, &n) == -1 && tally_of("\xff", 1, &made) == -1);
    }
    return 0;
}
static void survives_and_tells(void) {
    uint64_t n;
    size_t len;
    tally_on_panic(tell);
    Tally *t = full(9);
    assert(tally_risky(t, 3, &n) == -1 && was_told("panic: nobody likes word3 at ") && times == 1);
    assert(tally_risky(t, 3, &n) == -1 && was_told("panic: `t` of `tally_risky` was given up when a call with it panicked"));
    tally_free(t);
    t = full(9);
    assert(tally_seen_at(t, 9, &len) == -1 && was_told("panic: index out of bounds at "));
    shared = full(9);
    assert(!tally_asks(t, panics_inside, &len) && len == 10 && was_told("panic: nobody likes word3 at "));
    tally_free(t);
    Board *b = board_new();
    shared = full(9);
    assert(!board_during(b, panics_inside, &len) && len == 3 && !board_add(b, 0, &n) && n == 2);
    assert(!board_first(b, 4, &n) && n == 25 && !board_first(b, 0, &n) && !board_seen(b, 2, &n) && n == 3);
    board_free(b);
    b = board_new();
    assert(board_seen(b, 9, &n) == -1 && was_told("panic: index out of bounds at ") && !board_seen(b, 2, &n) && n == 3);
    assert(board_first(b, 0, &n) == -1 && was_told("panic: division by zero at ") && !board_first(b, 4, &n) && n == 25);
    assert(board_add(b, 9, &n) == -1 && was_told("panic: index out of bounds at "));
    assert(board_add(b, 0, &n) == -1 && was_told("panic: code that held this lock to change what it guards panicked at "));
    assert(board_seen(b, 0, &n) == -1 && n == 25);
    board_free(b);
    survives(0);
    pthread_t all[6];
    for (int i = 0; i < 6; i++) pthread_create(&all[i], 0, survives, 0);
    for (int i = 0; i < 6; i++) pthread_join(all[i], 0);
}

static void misused(int how) {
    size_t len;
    uint64_t n;
    Tally *t = shared = tally_new();
    switch (how) {
    case 1: tally_free(t); tally_forget(t); break;
    case 2: tally_free(t); tally_free(t); break;
    case 3: tally_free(t); for (int i = 0; i < 1000; i++) tally_free(tally_new()); tally_count(t); break;
    case 4: tally_count(NULL); break;
    case 5: tally_word((Tally *)chain_new(), 0, &len); break;
    case 6: tally_during(t, uses_it_again); break;
    case 7: tally_during(t, changes_it_again); break;
    case 8: tally_while_seen(t, changes_it_again); break;
    case 9: tally_take_over(t, t); break;
    case 10: tally_joined(t, "a\xff", 2, &len); break;
    case 11: shared = full(3); tally_asks(t, looks_at_nothing, &len); break;
    case 12: tally_together(full(5), 0, &len); break;
    case 13: t = full(5); tally_risky(t, 3, &n); tally_count(t); break;
    }
    puts("not refused");
}

int main(int count, char **words) {
    if (count > 1) return LEAVES_NO_REPORT(), misused(atoi(words[1])), 0;
    works();
    works_in_threads();
    survives_and_tells();
    puts("ok");
}
