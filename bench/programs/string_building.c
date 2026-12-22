#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    char *at;
    size_t len, cap;
} String;

static void reserve(String *s, size_t extra) {
    if (s->cap - s->len >= extra) return;
    s->cap = s->cap * 2 > s->len + extra ? s->cap * 2 : s->len + extra;
    s->at = realloc(s->at, s->cap);
}

static void push_str(String *s, const char *text) {
    size_t n = strlen(text);
    reserve(s, n);
    memcpy(s->at + s->len, text, n);
    s->len += n;
}

static void push_format(String *s, const char *format, ...) {
    reserve(s, 256);
    va_list args;
    va_start(args, format);
    s->len += vsnprintf(s->at + s->len, 256, format, args);
    va_end(args);
}

static String page(size_t rows, uint64_t seed) {
    uint64_t state = seed;
    String out = {0};
    push_str(&out, "<table>\n");
    for (size_t i = 0; i < rows; i++) {
        state = state * 6364136223846793005u + 1442695040888963407u;
        const char *kind = (state >> 40 & 1) == 0 ? "even" : "odd";
        push_format(&out, "<tr class=\"%s\"><td>%zu</td><td>%lu</td><td>", kind, i, state >> 33);
        for (int k = 0; k < 4; k++) {
            if (k > 0) push_str(&out, ",");
            push_format(&out, "%02lx", state >> (k * 8) & 255);
        }
        push_str(&out, "</td></tr>\n");
    }
    push_str(&out, "</table>\n");
    return out;
}

int main(int argc, char **argv) {
    size_t rows = argc > 1 ? strtoul(argv[1], 0, 10) : 200000, length = 0, commas = 0;
    uint64_t h = 0;
    for (uint64_t seed = 1; seed <= 10; seed++) {
        String text = page(rows, seed);
        length += text.len;
        for (size_t i = 0; i < text.len; i++) {
            if (text.at[i] == ',') commas++;
            h = h * 31 + (uint8_t)text.at[i];
        }
        free(text.at);
    }
    printf("%zu %zu %lu\n", length, commas, h);
}
