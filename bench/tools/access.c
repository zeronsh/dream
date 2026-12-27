#define _GNU_SOURCE
#define VALUE struct { uint64_t count, failed, bytes, millis; uint32_t slowest; }
#include "table.h"

static int by_bytes(const void *a, const void *b) {
    const Slot *x = a, *y = b;
    if (x->value.bytes != y->value.bytes) return x->value.bytes < y->value.bytes ? 1 : -1;
    return strcmp(x->key, y->key);
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    if (!f) return perror(argv[1]), 1;
    Table pages = {0};
    char *line = NULL;
    size_t room = 0, seen = 0, broken = 0, n = 0;
    while (getline(&line, &room, f) > 0) {
        char *what = strstr(line, "] \""), *path = what ? strchr(what + 3, ' ') : NULL, *end = path ? strchr(++path, ' ') : NULL;
        char *rest = end ? strstr(end, "\" ") : NULL, *seconds = rest ? strrchr(rest, ' ') : NULL;
        uint32_t status, whole, part;
        uint64_t bytes;
        if (!seconds || sscanf(rest + 2, "%u %lu ", &status, &bytes) != 2 || sscanf(seconds, " %u.%u", &whole, &part) != 2) {
            broken++;
            continue;
        }
        seen++;
        size_t len = end - path;
        uint64_t hash = hash_of(path, len);
        Slot *s = find(&pages, path, len, hash);
        if (!s) s = add(&pages, strndup(path, len), len, hash);
        uint32_t millis = whole * 1000 + part;
        s->value.count++;
        s->value.failed += status >= 400;
        s->value.bytes += bytes;
        s->value.millis += millis;
        if (millis > s->value.slowest) s->value.slowest = millis;
    }
    fclose(f);
    for (size_t i = 0; i < pages.room; i++)
        if (pages.slots[i].key) pages.slots[n++] = pages.slots[i];
    qsort(pages.slots, n, sizeof(Slot), by_bytes);
    printf("%zu requests, %zu broken lines, %zu paths\n", seen, broken, n);
    for (size_t i = 0; i < n && i < 20; i++) {
        Slot *s = &pages.slots[i];
        printf("%7lu %6lu %12lu %8.1f %5u %s\n", s->value.count, s->value.failed, s->value.bytes, (double)s->value.millis / s->value.count, s->value.slowest, s->key);
    }
}
