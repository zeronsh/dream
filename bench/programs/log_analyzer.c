#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t count, total_ms;
    uint32_t max_ms;
    uint64_t slow;
} Stats;

typedef struct {
    const char *path;
    size_t len;
    uint64_t hash;
    Stats stats;
} PathStats;

typedef struct {
    PathStats *slots;
    size_t mask, len;
} Paths;

static void add(Stats *s, uint32_t ms) {
    s->count++;
    s->total_ms += ms;
    if (ms > s->max_ms) s->max_ms = ms;
    if (ms >= 900) s->slow++;
}

static uint64_t hash_bytes(const char *p, size_t n) {
    uint64_t h = n * 0x9e3779b97f4a7c15u, w;
    while (n >= 8) {
        memcpy(&w, p, 8);
        h = (h ^ w) * 0x2d358dccaa6c78a5u;
        h ^= h >> 32;
        p += 8;
        n -= 8;
    }
    w = 0;
    for (size_t i = 0; i < n; i++) w |= (uint64_t)(uint8_t)p[i] << (8 * i);
    h = (h ^ w) * 0x8bb84b93962eacc9u;
    return h ^ h >> 32;
}

static void grow(Paths *c) {
    size_t size = c->slots ? (c->mask + 1) * 2 : 16;
    PathStats *next = calloc(size, sizeof(PathStats));
    for (size_t i = 0; c->slots && i <= c->mask; i++) {
        if (!c->slots[i].path) continue;
        size_t at = c->slots[i].hash & (size - 1);
        while (next[at].path) at = (at + 1) & (size - 1);
        next[at] = c->slots[i];
    }
    free(c->slots);
    c->slots = next;
    c->mask = size - 1;
}

static Stats *entry(Paths *c, const char *path, size_t len) {
    if (!c->slots || c->len * 4 >= (c->mask + 1) * 3) grow(c);
    uint64_t hash = hash_bytes(path, len);
    size_t at = hash & c->mask;
    while (c->slots[at].path) {
        PathStats *p = &c->slots[at];
        if (p->hash == hash && p->len == len && !memcmp(p->path, path, len)) return &p->stats;
        at = (at + 1) & c->mask;
    }
    c->slots[at] = (PathStats){path, len, hash, {0}};
    c->len++;
    return &c->slots[at].stats;
}

static int by_path(const void *l, const void *r) {
    const PathStats *a = l, *b = r;
    int order = memcmp(a->path, b->path, a->len < b->len ? a->len : b->len);
    return order ? order : (a->len > b->len) - (a->len < b->len);
}

static bool parse_u32(const char *p, const char *end, uint32_t *out) {
    if (p == end) return false;
    uint64_t n = 0;
    for (; p < end; p++) {
        if (*p < '0' || *p > '9') return false;
        n = n * 10 + (*p - '0');
        if (n > UINT32_MAX) return false;
    }
    *out = n;
    return true;
}

static bool parse(const char *line, const char *end, const char **path, size_t *len, uint32_t *ms) {
    const char *a = memchr(line, ' ', end - line);
    if (!a) return false;
    const char *b = memchr(a + 1, ' ', end - a - 1);
    if (!b) return false;
    *path = a + 1;
    *len = b - a - 1;
    return parse_u32(b + 1, end, ms);
}

static uint64_t roll(uint64_t *state, uint64_t sides) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (*state >> 33) % sides;
}

static void print_stats(const Stats *s) {
    printf("{\"count\":%lu,\"total_ms\":%lu,\"max_ms\":%u,\"slow\":%lu}", s->count, s->total_ms, s->max_ms, s->slow);
}

int main(int argc, char **argv) {
    static const char *const methods[] = {"GET", "POST", "PUT", "DELETE"};
    static const char *const parts[] = {"users", "orders", "cart", "search", "login", "items", "static", "health"};
    size_t lines = argc > 1 ? strtoul(argv[1], 0, 10) : 1500000, len = 0;
    char *text = malloc(lines * 32 + 1);
    uint64_t state = 7;
    for (size_t i = 0; i < lines; i++) {
        const char *method = methods[roll(&state, 4)], *first = parts[roll(&state, 8)], *second = parts[roll(&state, 8)];
        if (roll(&state, 100) == 0)
            len += sprintf(text + len, "%s /%s/%s broken\n", method, first, second);
        else
            len += sprintf(text + len, "%s /%s/%s %lu\n", method, first, second, roll(&state, 1000));
    }
    Stats all = {0};
    Paths paths = {0};
    uint64_t skipped = 0;
    const char *end = text + len;
    for (const char *line = text;;) {
        const char *stop = memchr(line, '\n', end - line);
        if (!stop) stop = end;
        const char *path;
        size_t path_len;
        uint32_t ms;
        if (parse(line, stop, &path, &path_len, &ms)) {
            add(&all, ms);
            add(entry(&paths, path, path_len), ms);
        } else if (stop > line) {
            skipped++;
        }
        if (stop == end) break;
        line = stop + 1;
    }
    PathStats *sorted = malloc(paths.len * sizeof(PathStats));
    size_t n = 0;
    for (size_t i = 0; i <= paths.mask; i++)
        if (paths.slots[i].path) sorted[n++] = paths.slots[i];
    qsort(sorted, n, sizeof(PathStats), by_path);
    printf("{\"skipped\":%lu,\"all\":", skipped);
    print_stats(&all);
    printf(",\"paths\":[");
    for (size_t i = 0; i < n; i++) {
        printf("%s{\"path\":\"%.*s\",\"stats\":", i ? "," : "", (int)sorted[i].len, sorted[i].path);
        print_stats(&sorted[i].stats);
        printf("}");
    }
    printf("]}\n");
    free(sorted);
    free(paths.slots);
    free(text);
}
