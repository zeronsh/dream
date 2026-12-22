#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char *data; size_t len, cap; } Text;
static const char PAIRS[201] =
    "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";
static inline char *room(Text *t, size_t most) {
    if (__builtin_expect(t->cap - t->len < most, 0)) {
        t->cap = t->cap * 2 + most;
        t->data = realloc(t->data, t->cap);
    }
    return t->data + t->len;
}
static inline char *number(char *p, uint32_t v) {
    char tmp[10];
    int at = 10;
    while (v >= 100) { at -= 2; memcpy(tmp + at, PAIRS + v % 100 * 2, 2); v /= 100; }
    if (v >= 10) { at -= 2; memcpy(tmp + at, PAIRS + v * 2, 2); } else tmp[--at] = '0' + v;
    int len = 10 - at;
    memcpy(p, tmp + at, len);
    return p + len;
}
static inline char *quoted(char *p, const char *s, size_t len) {
    *p++ = '"';
    for (size_t i = 0; i < len; i++) {
        unsigned char c = s[i];
        if (c == '"' || c == '\\') *p++ = '\\';
        *p++ = c;
    }
    *p++ = '"';
    return p;
}
int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 2000000;
    static const char *const names[4] = { "plain name", "with \"quotes\" in it", "back\\slash", "x" };
    uint64_t sum = 0;
    for (int round = 0; round < 4; round++) {
        Text t = {0};
        uint64_t s = 31 + round;
        for (size_t i = 0; i < n; i++) {
            s = s * 6364136223846793005ull + 1442695040888963407ull;
            const char *name = names[s >> 62];
            size_t len = strlen(name);
            char *p = room(&t, 64 + 2 * len), *start = p;
            memcpy(p, "{\"id\":", 6); p += 6;
            p = number(p, i);
            memcpy(p, ",\"n\":", 5); p += 5;
            p = number(p, s >> 40);
            memcpy(p, ",\"name\":", 8); p += 8;
            p = quoted(p, name, len);
            *p++ = '}'; *p++ = '\n';
            t.len += p - start;
        }
        for (size_t i = 0; i < t.len; i += 4097) sum = sum * 31 + (unsigned char)t.data[i];
        sum += t.len;
        free(t.data);
    }
    printf("%lu\n", sum);
}
