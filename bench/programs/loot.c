#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { OWNERS = 600, EVENTS = 6000, SHOWN = 40, PILES = 4096, THINGS = 12, MADES = 8, OFS = 6 };

static const char *const MADE_OF[MADES] = {"wooden", "rusty", "iron", "steel", "silver", "golden", "dragonbone", "glass"};
static const char *const NAMES[THINGS] = {"sword", "axe", "bow", "shield", "helmet", "ring", "potion", "arrow", "lantern", "rope", "key", "spellbook"};
static const char *const OF[OFS] = {"", " of haste", " of the bear", " of frost", " of embers", " of the moon"};
static const char *const RARITIES[4] = {"common", "fine", "rare", "fabled"};

static uint64_t next(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return *state >> 24;
}

typedef struct {
    char *at;
    size_t len, room;
} text;

static void put(text *t, const char *from, size_t n) {
    if (t->len + n > t->room) {
        t->room = (t->len + n) * 2;
        t->at = realloc(t->at, t->room);
    }
    memcpy(t->at + t->len, from, n);
    t->len += n;
}
static void put_str(text *t, const char *s) { put(t, s, strlen(s)); }
static void put_number(text *t, uint64_t n) {
    char digits[20];
    size_t at = sizeof digits;
    do digits[--at] = '0' + n % 10;
    while (n /= 10);
    put(t, digits + at, sizeof digits - at);
}

typedef struct {
    const char *name;
    size_t len;
    uint32_t rarity, weight, value, most;
} kind;

typedef struct {
    kind *all;
    size_t count;
    uint32_t *slots;
    size_t mask;
} kinds;

static uint64_t hash_bytes(const char *p, size_t n) {
    uint64_t h = 0xcbf29ce484222325u;
    for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)p[i]) * 0x100000001b3u;
    return h ^ h >> 32;
}

static bool find_name(const kinds *k, const char *name, size_t len, uint32_t *id) {
    for (size_t at = hash_bytes(name, len) & k->mask; k->slots[at]; at = (at + 1) & k->mask) {
        const kind *it = &k->all[k->slots[at] - 1];
        if (it->len == len && !memcmp(it->name, name, len)) {
            *id = k->slots[at] - 1;
            return true;
        }
    }
    return false;
}

static bool read_number(const char **p, const char *end, uint32_t *out) {
    uint64_t n = 0;
    const char *from = *p;
    while (*p < end && **p >= '0' && **p <= '9' && n <= UINT32_MAX) n = n * 10 + (*(*p)++ - '0');
    *out = n;
    return *p > from && n <= UINT32_MAX;
}

static kinds read_kinds(const char *p, const char *end) {
    kinds k = {.all = malloc(1024 * sizeof(kind)), .slots = calloc(2048, sizeof(uint32_t)), .mask = 2047};
    while (p < end) {
        kind it = {.name = p};
        const char *semi = memchr(p, ';', end - p);
        it.len = semi - p;
        p = semi + 1;
        semi = memchr(p, ';', end - p);
        while (strlen(RARITIES[it.rarity]) != (size_t)(semi - p) || memcmp(RARITIES[it.rarity], p, semi - p)) it.rarity++;
        p = semi + 1;
        if (!read_number(&p, end, &it.weight) || !read_number((p++, &p), end, &it.value) || !read_number((p++, &p), end, &it.most)) abort();
        p++;
        size_t at = hash_bytes(it.name, it.len) & k.mask;
        while (k.slots[at]) at = (at + 1) & k.mask;
        k.all[k.count++] = it;
        k.slots[at] = k.count;
    }
    return k;
}

typedef struct {
    uint32_t key, count;
} pair;
typedef struct {
    pair *slots;
    uint32_t mask, used, weight;
    uint64_t gold;
} owner;

static uint32_t home(const owner *o, uint32_t key) { return key * 0x9e3779b9u >> 7 & o->mask; }

static pair *look(const owner *o, uint32_t id) {
    if (!o->slots) return NULL;
    for (uint32_t at = home(o, id + 1); o->slots[at].key; at = (at + 1) & o->mask)
        if (o->slots[at].key == id + 1) return &o->slots[at];
    return NULL;
}
static pair *enter(owner *o, uint32_t id) {
    pair *p = look(o, id);
    if (p) return p;
    if (!o->slots || (o->used + 1) * 4 > (o->mask + 1) * 3) {
        owner grown = *o;
        grown.mask = o->slots ? o->mask * 2 + 1 : 7;
        grown.slots = calloc(grown.mask + 1, sizeof(pair));
        for (uint32_t k = 0; o->slots && k <= o->mask; k++)
            if (o->slots[k].key) {
                uint32_t at = home(&grown, o->slots[k].key);
                while (grown.slots[at].key) at = (at + 1) & grown.mask;
                grown.slots[at] = o->slots[k];
            }
        free(o->slots);
        *o = grown;
    }
    uint32_t at = home(o, id + 1);
    while (o->slots[at].key) at = (at + 1) & o->mask;
    o->used++;
    o->slots[at] = (pair){id + 1, 0};
    return &o->slots[at];
}

static uint64_t picked_up(owner *o, const kinds *ks, const text *pile) {
    uint64_t left = 0;
    const char *p = pile->at, *end = p + pile->len;
    while (p < end) {
        const char *stop = p;
        while (stop < end && !(stop[0] == ',' && stop + 1 < end && stop[1] == ' ')) stop++;
        uint32_t count, id;
        if (read_number(&p, stop, &count) && p < stop && *p == ' ' && find_name(ks, p + 1, stop - p - 1, &id)) {
            const kind *k = &ks->all[id];
            pair *held = enter(o, id);
            uint32_t room = k->most > held->count ? k->most - held->count : 0, taken = count < room ? count : room;
            held->count += taken;
            o->weight += taken * k->weight;
            left += count - taken;
        }
        p = stop + 2;
    }
    return left;
}

static void sold(owner *o, const kinds *ks, uint32_t limit) {
    if (!o->slots) return;
    pair *old = o->slots;
    o->slots = calloc(o->mask + 1, sizeof(pair));
    o->used = 0;
    for (uint32_t k = 0; k <= o->mask; k++) {
        if (!old[k].key) continue;
        const kind *it = &ks->all[old[k].key - 1];
        if (!old[k].count || it->value < limit) {
            o->gold += (uint64_t)old[k].count * it->value;
            o->weight -= old[k].count * it->weight;
        } else {
            enter(o, old[k].key - 1)->count = old[k].count;
        }
    }
    free(old);
}

static bool forged(owner *o, const kinds *ks, uint32_t a, uint32_t b, uint32_t made) {
    pair *x = look(o, a), *y = look(o, b);
    if (!x || !y || a == b || !x->count || !y->count) return false;
    x->count--;
    y->count--;
    o->weight -= ks->all[a].weight + ks->all[b].weight;
    enter(o, made)->count++;
    o->weight += ks->all[made].weight;
    return true;
}

static const kinds *ordered_by;
static int by_rarity(const void *l, const void *r) {
    const kind *a = &ordered_by->all[((const pair *)l)->key - 1], *b = &ordered_by->all[((const pair *)r)->key - 1];
    if (a->rarity != b->rarity) return a->rarity > b->rarity ? -1 : 1;
    int order = memcmp(a->name, b->name, a->len < b->len ? a->len : b->len);
    return order ? order : (int)a->len - (int)b->len;
}

static void shown(const owner *o, const kinds *ks, text *page) {
    pair rows[1024];
    size_t n = 0;
    for (uint32_t k = 0; o->slots && k <= o->mask; k++)
        if (o->slots[k].count) rows[n++] = o->slots[k];
    ordered_by = ks;
    qsort(rows, n, sizeof *rows, by_rarity);
    put_number(page, o->gold);
    put_str(page, " gold, ");
    put_number(page, o->weight);
    put_str(page, " stones\n");
    for (size_t k = 0; k < n; k++) {
        const kind *it = &ks->all[rows[k].key - 1];
        put_number(page, rows[k].count);
        put_str(page, " x ");
        put(page, it->name, it->len);
        put_str(page, " [");
        put_str(page, RARITIES[it->rarity]);
        put_str(page, "] ");
        put_number(page, it->value * rows[k].count);
        put_str(page, "\n");
    }
}

static void name_of(size_t k, text *to) {
    size_t of = k % OFS;
    k /= OFS;
    put_str(to, MADE_OF[k / THINGS % MADES]);
    put_str(to, " ");
    put_str(to, NAMES[k % THINGS]);
    put_str(to, OF[of]);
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
    size_t frames = argc > 1 ? strtoul(argv[1], NULL, 10) : 60;
    uint64_t dice = 5;
    text described = {0};
    for (size_t k = 0; k < MADES * THINGS * OFS; k++) {
        static const uint32_t SOME[8] = {0, 0, 0, 0, 1, 1, 2, 3};
        uint64_t r = next(&dice);
        name_of(k, &described);
        uint32_t rarity = SOME[r & 7];
        size_t thing = k / OFS % THINGS;
        uint32_t numbers[3] = {1 + (r >> 16) % 40, (rarity + 1) * (5 + (r >> 24) % 200), thing == 6 || thing == 7 ? 99 : 1 + (r >> 8 & 3)};
        put_str(&described, ";");
        put_str(&described, RARITIES[rarity]);
        for (int j = 0; j < 3; j++) {
            put_str(&described, ";");
            put_number(&described, numbers[j]);
        }
        put_str(&described, "\n");
    }
    kinds ks = read_kinds(described.at, described.at + described.len);
    text *piles = calloc(PILES, sizeof *piles);
    for (size_t p = 0; p < PILES; p++)
        for (uint64_t k = 0, n = 1 + next(&dice) % 4; k < n; k++) {
            if (k) put_str(&piles[p], ", ");
            put_number(&piles[p], 1 + next(&dice) % 5);
            put_str(&piles[p], " ");
            name_of(next(&dice) % ks.count, &piles[p]);
        }
    owner *owners = calloc(OWNERS, sizeof *owners);
    text page = {0};
    uint64_t sum = 0, left = 0, made = 0, letters = 0, spent = 0, worst = 0, counted = 0;
    for (size_t f = 0; f < frames; f++) {
        uint64_t start = now();
        for (int e = 0; e < EVENTS; e++) {
            uint64_t r = next(&dice);
            owner *o = &owners[r % OWNERS];
            uint32_t what = r >> 12 & 31;
            if (what == 0) sold(o, &ks, r >> 20 & 255);
            else if (what <= 8) made += forged(o, &ks, (r >> 17) % ks.count, (r >> 21) % ks.count, (r >> 25) % ks.count);
            else left += picked_up(o, &ks, &piles[(r >> 17) % PILES]);
        }
        page.len = 0;
        for (size_t k = 0; k < SHOWN; k++) shown(&owners[(f * SHOWN + k) % OWNERS], &ks, &page);
        letters += page.len;
        sum = mixed(sum, hashed(page.at, page.len));
        uint64_t nanos = now() - start;
        if (f > 0 || frames == 1) {
            spent += nanos;
            worst = nanos > worst ? nanos : worst;
            counted++;
        }
    }
    uint64_t gold = 0;
    for (size_t k = 0; k < OWNERS; k++) gold += owners[k].gold;
    printf("%" PRIu64 " letters %016" PRIx64 ", %" PRIu64 " left, %" PRIu64 " made, %" PRIu64 " gold\n", letters, sum, left, made, gold);
    if (argc > 2) fprintf(stderr, "frames %zu mean %" PRIu64 " worst %" PRIu64 "\n", frames, spent / (counted ? counted : 1), worst);
}
