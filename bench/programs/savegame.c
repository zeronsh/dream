#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { HEROES = 2500, EVENTS = 300 };
static const char *const SOUNDS[16] = {"ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl"};
static const char *const QUESTS[5] = {"wolves", "the-lost-ring", "harvest", "old-mine", "lighthouse"};

typedef struct {
    uint32_t which, stage;
    bool is_done;
} quest;
typedef struct {
    uint32_t kind, count;
} item;
typedef struct {
    char *name;
    uint32_t level;
    float at[3];
    uint32_t health, most;
    int64_t gold;
    item *items;
    quest *quests;
    uint32_t item_count, item_room, quest_count, quest_room;
} hero;
typedef struct {
    hero *all;
    size_t count, room;
} heroes;
typedef struct {
    char *at;
    size_t len, room;
} text;

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 24;
}
static float place(uint64_t *dice) { return (float)((int32_t)(next(dice) & 0xffff) - 32768) * 0.125f; }

static void add_item(hero *h, item i) {
    if (h->item_count == h->item_room) h->items = realloc(h->items, (h->item_room = h->item_room ? h->item_room * 2 : 4) * sizeof i);
    h->items[h->item_count++] = i;
}
static void add_quest(hero *h, quest q) {
    if (h->quest_count == h->quest_room) h->quests = realloc(h->quests, (h->quest_room = h->quest_room ? h->quest_room * 2 : 4) * sizeof q);
    h->quests[h->quest_count++] = q;
}

static hero made(uint64_t *dice) {
    uint64_t r = next(dice);
    char name[32] = "";
    for (uint64_t k = 0; k < 2 + r % 3; k++) strcat(name, SOUNDS[r >> (4 + k * 4) & 15]);
    hero h = {.name = strdup(name), .level = 1 + (uint32_t)(r >> 20) % 60};
    for (int k = 0; k < 3; k++) h.at[k] = place(dice);
    h.health = 100;
    h.most = 100 + (uint32_t)(r >> 28) % 400;
    h.gold = (int64_t)((r >> 8) % 200000) - 1000;
    for (uint64_t k = 0, n = next(dice) % 12; k < n; k++) {
        uint64_t i = next(dice);
        add_item(&h, (item){i % 500, 1 + (i >> 12 & 63)});
    }
    for (uint64_t k = 0, n = next(dice) % 4; k < n; k++) {
        uint64_t q = next(dice);
        add_quest(&h, (quest){q % 5, q >> 8 & 15, (q >> 13 & 3) == 0});
    }
    return h;
}

static void put(text *t, const char *from, size_t n) {
    if (t->len + n > t->room) t->at = realloc(t->at, t->room = (t->len + n) * 2);
    memcpy(t->at + t->len, from, n);
    t->len += n;
}
#define PUT(t, s) put(t, s, sizeof(s) - 1)
static void put_str(text *t, const char *s) { put(t, s, strlen(s)); }
static void put_number(text *t, uint64_t n) {
    char digits[20];
    size_t at = sizeof digits;
    do digits[--at] = (char)('0' + n % 10);
    while (n /= 10);
    put(t, digits + at, sizeof digits - at);
}
static void put_place(text *t, float v) {
    char into[64];
    put(t, into, (size_t)snprintf(into, sizeof into, " %.3f", (double)v));
}

static void write_heroes(const heroes *all, text *to) {
    PUT(to, "heroes = ");
    put_number(to, all->count);
    PUT(to, "\n");
    for (size_t id = 0; id < all->count; id++) {
        const hero *h = &all->all[id];
        PUT(to, "\n[hero ");
        put_number(to, id);
        PUT(to, "]\nname = ");
        put_str(to, h->name);
        PUT(to, "\nlevel = ");
        put_number(to, h->level);
        PUT(to, "\nat =");
        for (int k = 0; k < 3; k++) put_place(to, h->at[k]);
        PUT(to, "\nhealth = ");
        put_number(to, h->health);
        PUT(to, "/");
        put_number(to, h->most);
        PUT(to, "\ngold = ");
        if (h->gold < 0) PUT(to, "-");
        put_number(to, h->gold < 0 ? -(uint64_t)h->gold : (uint64_t)h->gold);
        PUT(to, "\nitems =");
        for (uint32_t k = 0; k < h->item_count; k++) {
            PUT(to, " ");
            put_number(to, h->items[k].kind);
            PUT(to, ":");
            put_number(to, h->items[k].count);
        }
        PUT(to, "\n");
        for (uint32_t k = 0; k < h->quest_count; k++) {
            PUT(to, "quest = ");
            put_str(to, QUESTS[h->quests[k].which]);
            PUT(to, " ");
            put_number(to, h->quests[k].stage);
            if (h->quests[k].is_done) PUT(to, " done\n");
            else PUT(to, " open\n");
        }
    }
}

static bool is(const char *p, const char *end, const char *word) {
    size_t n = strlen(word);
    return (size_t)(end - p) == n && !memcmp(p, word, n);
}
static bool number(const char *p, const char *end, uint32_t *out) {
    uint64_t n = 0;
    if (p == end) return false;
    for (; p < end; p++) {
        if (*p < '0' || *p > '9') return false;
        n = n * 10 + (uint64_t)(*p - '0');
        if (n > UINT32_MAX) return false;
    }
    *out = (uint32_t)n;
    return true;
}
static void trim(const char **p, const char **end) {
    while (*p < *end && isspace((unsigned char)**p)) ++*p;
    while (*p < *end && isspace((unsigned char)(*end)[-1])) --*end;
}

static void give_back(heroes *all) {
    for (size_t k = 0; k < all->count; k++) {
        free(all->all[k].name);
        free(all->all[k].items);
        free(all->all[k].quests);
    }
    free(all->all);
    *all = (heroes){0};
}

static bool read_line(heroes *all, const char *p, const char *end) {
    uint32_t n;
    if (p == end) return true;
    if (end - p >= 6 && !memcmp(p, "[hero ", 6)) {
        if (end[-1] != ']' || !number(p + 6, end - 1, &n) || n != all->count) return false;
        if (all->count == all->room) all->all = realloc(all->all, (all->room = all->room ? all->room * 2 : 4) * sizeof(hero));
        all->all[all->count++] = (hero){0};
        return true;
    }
    const char *stop = memchr(p, '=', end - p);
    if (!stop) return false;
    const char *v = stop + 1;
    trim(&p, &stop);
    trim(&v, &end);
    if (is(p, stop, "heroes")) {
        if (!number(v, end, &n)) return false;
        if (n > all->room && n < 1u << 24) all->all = realloc(all->all, (all->room = n) * sizeof(hero));
        return true;
    }
    if (!all->count) return false;
    hero *h = &all->all[all->count - 1];
    if (is(p, stop, "name")) {
        free(h->name);
        h->name = strndup(v, end - v);
        return true;
    }
    if (is(p, stop, "level")) return number(v, end, &h->level);
    if (is(p, stop, "gold")) {
        char *after;
        errno = 0;
        h->gold = strtoll(v, &after, 10);
        return after == end && v < end && !errno;
    }
    if (is(p, stop, "at")) {
        for (int k = 0; k < 3; k++) {
            char *after;
            h->at[k] = strtof(v, &after);
            if (after == v || (k < 2 ? *after != ' ' : after != end)) return false;
            v = after + 1;
        }
        return true;
    }
    if (is(p, stop, "health")) {
        const char *slash = memchr(v, '/', end - v);
        return slash && number(v, slash, &h->health) && number(slash + 1, end, &h->most);
    }
    if (is(p, stop, "items")) {
        while (v < end) {
            const char *word = v;
            while (v < end && *v != ' ') v++;
            const char *colon = memchr(word, ':', v - word);
            item i;
            if (!colon || !number(word, colon, &i.kind) || !number(colon + 1, v, &i.count)) return false;
            add_item(h, i);
            while (v < end && *v == ' ') v++;
        }
        return true;
    }
    if (is(p, stop, "quest")) {
        const char *a = memchr(v, ' ', end - v), *b = a ? memchr(a + 1, ' ', end - a - 1) : NULL;
        if (!b) return false;
        quest q = {0};
        while (q.which < 5 && !is(v, a, QUESTS[q.which])) q.which++;
        if (q.which == 5 || !number(a + 1, b, &q.stage)) return false;
        q.is_done = is(b + 1, end, "done");
        add_quest(h, q);
        return true;
    }
    return false;
}

static bool read_heroes(const char *p, const char *end, heroes *all, size_t *line) {
    *all = (heroes){0};
    for (*line = 0; p < end; ++*line) {
        const char *stop = memchr(p, '\n', end - p);
        if (!stop) stop = end;
        if (!read_line(all, p, stop)) return false;
        p = stop + 1;
    }
    return true;
}

static bool same(const heroes *a, const heroes *b) {
    if (a->count != b->count) return false;
    for (size_t k = 0; k < a->count; k++) {
        const hero *x = &a->all[k], *y = &b->all[k];
        if (strcmp(x->name, y->name) || x->level != y->level || x->health != y->health || x->most != y->most || x->gold != y->gold) return false;
        if (x->at[0] != y->at[0] || x->at[1] != y->at[1] || x->at[2] != y->at[2]) return false;
        if (x->item_count != y->item_count || x->quest_count != y->quest_count) return false;
        if (x->item_count && memcmp(x->items, y->items, x->item_count * sizeof(item))) return false;
        for (uint32_t q = 0; q < x->quest_count; q++)
            if (x->quests[q].which != y->quests[q].which || x->quests[q].stage != y->quests[q].stage || x->quests[q].is_done != y->quests[q].is_done) return false;
    }
    return true;
}

static void live(heroes *all, uint64_t *dice) {
    for (int e = 0; e < EVENTS; e++) {
        uint64_t r = next(dice);
        hero *h = &all->all[r % HEROES];
        switch (r >> 12 & 7) {
        case 0: case 1: case 2:
            for (int k = 0; k < 3; k++) h->at[k] = place(dice);
            break;
        case 3: h->health = (uint32_t)(r >> 16) % (h->most + 1); break;
        case 4: h->gold += (int64_t)(r >> 16 & 1023) - 400; break;
        case 5: h->level++; break;
        case 6:
            if (h->item_count > 12) h->item_count = 0;
            add_item(h, (item){(uint32_t)(r >> 16) % 500, 1});
            break;
        default:
            for (uint32_t k = 0; k < h->quest_count; k++) h->quests[k].is_done = ++h->quests[k].stage > 12;
        }
    }
}

static uint64_t mixed(uint64_t sum, uint64_t value) { return ((sum ^ value) * 0x9e3779b97f4a7c15u) ^ sum >> 29; }
static uint64_t hashed(const char *bytes, size_t len) {
    uint64_t sum = len;
    for (size_t at = 0; at < len; at += 8) {
        uint64_t part = 0;
        if (len - at >= 8) memcpy(&part, bytes + at, 8);
        else memcpy(&part, bytes + at, len - at);
        sum = mixed(sum, part);
    }
    return sum;
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 40;
    uint64_t dice = 17;
    heroes all = {malloc(HEROES * sizeof(hero)), HEROES, HEROES};
    for (size_t k = 0; k < HEROES; k++) all.all[k] = made(&dice);
    FILE *opened = tmpfile();
    int file = fileno(opened);
    text t = {0}, again = {0};
    uint64_t sum = 0, letters = 0, spent = 0, worst = 0, counted = 0;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        live(&all, &dice);
        t.len = 0;
        write_heroes(&all, &t);
        for (size_t at = 0; at < t.len;) {
            ssize_t n = pwrite(file, t.at + at, t.len - at, (off_t)at);
            if (n < 0) abort();
            at += (size_t)n;
        }
        if (ftruncate(file, (off_t)t.len)) abort();
        off_t size = lseek(file, 0, SEEK_END);
        if ((size_t)size + 1 > again.room) again.at = realloc(again.at, again.room = (size_t)size * 2);
        for (again.len = 0; again.len < (size_t)size;) {
            ssize_t n = pread(file, again.at + again.len, (size_t)size - again.len, (off_t)again.len);
            if (n <= 0) abort();
            again.len += (size_t)n;
        }
        again.at[again.len] = 0;
        heroes back;
        size_t line;
        if (!read_heroes(again.at, again.at + again.len, &back, &line) || !same(&back, &all)) abort();
        give_back(&back);
        letters += t.len;
        sum = mixed(sum, hashed(again.at, again.len));
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    size_t refused = 0;
    for (int k = 0; k < 64; k++) {
        size_t at = next(&dice) % again.len, line;
        char was = again.at[at];
        again.at[at] = '=';
        heroes back;
        if (!read_heroes(again.at, again.at + again.len, &back, &line)) {
            refused++;
            sum = mixed(sum, line);
        }
        give_back(&back);
        again.at[at] = was;
    }
    fclose(opened);
    printf("%" PRIu64 " letters %zu refused %016" PRIx64 "\n", letters, refused, sum);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
