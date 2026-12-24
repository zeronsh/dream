#include "quill.h"
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double rounded(const double *given, size_t count, uint8_t *user) {
    assert(count == 1);
    ++*(int *)user;
    return floor(given[0] + 0.5);
}

static char heard[256];
static void hear(int32_t stream, const uint8_t *text, size_t len) {
    if (stream == 1) strncat(heard, (const char *)text, len);
}

static char *contents(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    assert(f);
    static char text[1 << 16];
    *len = fread(text, 1, sizeof text, f);
    fclose(f);
    return text;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    quill_on_output(hear);
    Quill *q = quill_new();
    int rounds = 0;
    quill_define(q, "round", 5, 1, (HostCall){rounded, (uint8_t *)&rounds});
    size_t len;
    char *source = contents(argv[1], &len);
    assert(quill_load(q, source, len) == 0);

    double answer;
    assert(quill_call(q, "fib", 3, (double[]){20}, 1, &answer) == 0 && answer == 6765);
    assert(quill_call(q, "area", 4, (double[]){2.5, 1.7}, 2, &answer) == 0 && answer == 4.3 && rounds == 1);
    assert(quill_call(q, "greet", 5, (double[]){2}, 1, &answer) == 0 && strcmp(heard, "hello hello  2\n") == 0);
    const char *text;
    assert(quill_show(q, "greeting + 1", 12, &text, &len) == 0 && len == 6 && memcmp(text, "hello1", 6) == 0);
    assert(quill_show(q, "1 +", 3, &text, &len) == QuillError_Syntax);
    text = quill_problem(q, &len);
    assert(len == 31 && memcmp(text, "line 1: the text ends too early", len) == 0);
    quill_limit(q, 1000000);
    assert(quill_load(q, "while true {}", 13) == QuillError_Limit);
    quill_limit(q, UINT64_MAX);

    assert(quill_load(q, "fn one() { 1 }", 14) == 0);
    double begun = now();
    for (int i = 0; i < 1000000; i++) quill_call(q, "one", 3, NULL, 0, &answer);
    double call = (now() - begun) / 1e6;
    begun = now();
    quill_call(q, "fib", 3, (double[]){27}, 1, &answer);
    fprintf(stderr, "C: a call %.0f ns, fib(27) %.0f ms\n", call, (now() - begun) / 1e6);
    quill_free(q);
    puts("ok");
}
