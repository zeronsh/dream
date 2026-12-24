#define _GNU_SOURCE
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
enum { BOXES = 64 };

static _Atomic(uintptr_t) boxes[BOXES];
static size_t threads;

static void die(const char *what) {
    fprintf(stderr, "wrong: %s\n", what);
    _exit(1);
}

static inline u64 next(u64 *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static inline uintptr_t make(size_t wanted) {
    size_t size = (wanted + 7) & ~(size_t)7;
    if (size < 16) size = 16;
    uintptr_t p = (uintptr_t)malloc(size);
    *(u64 *)p = size;
    *(u64 *)(p + size - 8) = ~(u64)size;
    return p;
}

static inline size_t end(uintptr_t p) {
    size_t size = *(u64 *)p;
    if (size < 16 || size > 1 << 24 || *(u64 *)(p + size - 8) != ~(u64)size) die("content");
    free((void *)p);
    return size;
}

static uintptr_t *new_row(size_t count, u64 *s, size_t (*size)(u64)) {
    uintptr_t *row = malloc(count * sizeof *row);
    for (size_t i = 0; i < count; i++) row[i] = make(size(next(s)));
    return row;
}

static void end_row(uintptr_t *row, size_t count) {
    for (size_t i = 0; i < count; i++)
        if (row[i]) end(row[i]);
    free(row);
}

static inline u64 seed(size_t me) { return 88172645463325252ull + me * 7919; }

static size_t larson_size(u64 r) { return 16 + (r >> 24) % 496; }
static size_t small_size(u64 r) {
    unsigned k = r >> 20 & 127;
    r >>= 28;
    if (k < 96) return 16 + r % 48;
    if (k < 122) return 64 + r % 192;
    return 256 + r % 744;
}
static size_t server_size(u64 r) {
    size_t size = 16 + (r >> 40) % (16ull << (r >> 20) % 10);
    return size;
}
static size_t power_size(u64 r) { return 16ull << __builtin_ctzll((r >> 30) | 64); }
static size_t mstress_size(u64 r) {
    if ((r >> 20) % 1000 == 0) return 20000 + (r >> 32) % 100000;
    return 16 * (1 + (r >> 32) % (1ull << (r >> 27) % 7));
}

static u64 larson(size_t me) {
    enum { ROW = 1000 };
    u64 s = seed(me), sum = 0;
    uintptr_t *row = new_row(ROW, &s, larson_size);
    for (size_t round = 0; round < 160 / threads; round++) {
        for (int i = 0; i < 25000; i++) {
            u64 r = next(&s);
            uintptr_t *at = &row[r % ROW];
            sum += end(*at);
            *at = make(larson_size(r));
        }
        row = (uintptr_t *)atomic_exchange(&boxes[next(&s) % 16], (uintptr_t)row);
        if (!row) row = new_row(ROW, &s, larson_size);
    }
    end_row(row, ROW);
    return sum;
}

static void larson_over(void) {
    for (int i = 0; i < BOXES; i++)
        if (boxes[i]) end_row((uintptr_t *)boxes[i], 1000);
}

static u64 end_chain(uintptr_t p) {
    u64 sum = 0;
    while (p) {
        uintptr_t after = *(uintptr_t *)(p + 8);
        sum += end(p);
        p = after;
    }
    return sum;
}

static u64 xmalloc(size_t me) {
    u64 s = seed(me), sum = 0;
    for (size_t round = 0; round < 80000 / threads; round++) {
        uintptr_t first = 0;
        for (int i = 0; i < 100; i++) {
            uintptr_t p = make(32 + (next(&s) >> 20) % 224);
            *(uintptr_t *)(p + 8) = first;
            first = p;
        }
        sum += end_chain(atomic_exchange(&boxes[next(&s) % BOXES], first));
    }
    return sum;
}

static void xmalloc_over(void) {
    for (int i = 0; i < BOXES; i++) end_chain(boxes[i]);
}

static u64 cache(size_t me, int given) {
    if (given) end(atomic_exchange(&boxes[me], 0));
    u64 sum = 0;
    for (size_t round = 0; round < 16000 / threads; round++) {
        uintptr_t p = make(16);
        volatile u64 *at = (u64 *)p;
        for (int i = 0; i < 4000; i++) *at += 1;
        if (*at != 4016) die("count");
        sum += *at;
        *at = 16;
        end(p);
    }
    return sum;
}

static void cache_scratch_begin(void) {
    for (size_t i = 0; i < threads; i++) boxes[i] = make(16);
}
static u64 cache_scratch(size_t me) { return cache(me, 1); }
static u64 cache_thrash(size_t me) { return cache(me, 0); }

static u64 smart(size_t me, int gives) {
    enum { ROW = 2000 };
    u64 s = seed(me), sum = 0;
    uintptr_t *row = calloc(ROW, sizeof *row);
    for (size_t round = 0; round < 4000 / threads; round++) {
        for (int i = 0; i < ROW; i++)
            if (!row[i]) row[i] = make(small_size(next(&s)));
        if (gives) {
            row = (uintptr_t *)atomic_exchange(&boxes[next(&s) % 16], (uintptr_t)row);
            if (!row) row = calloc(ROW, sizeof *row);
        }
        switch (round % 3) {
        case 0:
            for (int i = 0; i < ROW; i++)
                if (i % 8 && row[i]) sum += end(row[i]), row[i] = 0;
            break;
        case 1:
            for (int i = ROW; i-- > 0;)
                if (i % 8 != 1 && row[i]) sum += end(row[i]), row[i] = 0;
            break;
        default:
            for (int k = 0; k < 2; k++)
                for (int i = k; i < ROW; i += 2)
                    if (i % 8 != 2 && row[i]) sum += end(row[i]), row[i] = 0;
        }
    }
    end_row(row, ROW);
    return sum;
}

static u64 sh6(size_t me) { return smart(me, 0); }
static u64 sh8(size_t me) { return smart(me, 1); }
static void sh8_over(void) {
    for (int i = 0; i < BOXES; i++)
        if (boxes[i]) end_row((uintptr_t *)boxes[i], 2000);
}

static u64 mstress(size_t me) {
    enum { ROW = 4000 };
    u64 s = seed(me), sum = 0;
    uintptr_t *kept = calloc(ROW, sizeof *kept);
    size_t count = 0;
    for (size_t i = 0; i < 400000 / threads; i++) {
        u64 r = next(&s);
        if (r % 8 < 5 && count < ROW) {
            kept[count++] = make(mstress_size(r));
        } else if (r % 8 == 5 && count) {
            size_t k = (r >> 8) % count;
            uintptr_t got = atomic_exchange(&boxes[(r >> 32) % BOXES], kept[k]);
            if (got) kept[k] = got; else kept[k] = kept[--count];
        } else if (count) {
            size_t k = (r >> 8) % count;
            sum += end(kept[k]);
            kept[k] = kept[--count];
        }
    }
    end_row(kept, count);
    return sum;
}

static void blocks_over(void) {
    for (int i = 0; i < BOXES; i++)
        if (boxes[i]) end(atomic_exchange(&boxes[i], 0));
}

static u64 rptest(size_t me) {
    enum { ROW = 4000 };
    u64 s = seed(me), sum = 0;
    uintptr_t *row = calloc(ROW, sizeof *row);
    for (size_t round = 0; round < 24000 / threads; round++) {
        u64 r = next(&s);
        size_t from = r % ROW, step = 1 + (r >> 20) % 7;
        for (int i = 0; i < 100; i++) {
            size_t k = (from + i * step) % ROW;
            if (row[k]) sum += end(row[k]);
            row[k] = make(server_size(next(&s)));
        }
        if (round % 50 == 49) {
            row = (uintptr_t *)atomic_exchange(&boxes[next(&s) % 16], (uintptr_t)row);
            if (!row) row = calloc(ROW, sizeof *row);
        }
    }
    end_row(row, ROW);
    return sum;
}

static void rptest_over(void) {
    for (int i = 0; i < BOXES; i++)
        if (boxes[i]) end_row((uintptr_t *)boxes[i], 4000);
}

static u64 alloc_test(size_t me) {
    enum { ROW = 32768 };
    u64 s = seed(me), sum = 0;
    uintptr_t *row = calloc(ROW, sizeof *row);
    for (size_t i = 0; i < 8000000 / threads; i++) {
        u64 r = next(&s);
        uintptr_t *at = &row[r % ROW];
        if (*at) {
            sum += end(*at);
            *at = 0;
        } else {
            *at = make(power_size(r));
        }
    }
    end_row(row, ROW);
    return sum;
}

static u64 glibc_simple(size_t me) {
    static const size_t sizes[4] = {16, 64, 256, 1024}, counts[4] = {25, 100, 400, 1600};
    uintptr_t row[1600];
    u64 sum = 0;
    for (size_t round = 0; round < 1000 / threads; round++)
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++) {
                for (size_t i = 0; i < counts[b]; i++) row[i] = make(sizes[a]);
                for (size_t i = 0; i < counts[b]; i++) sum += end(row[i]);
            }
    return sum + me * 0;
}

static u64 fragmentation(size_t me) {
    enum { ROW = 1 << 20 };
    u64 s = seed(me), sum = 0;
    uintptr_t *row = calloc(ROW, sizeof *row);
    size_t count = 0, live = 0;
    for (size_t round = 0; round < 48; round++) {
        size_t least = 64 + round * 977 % 4000;
        if (round % 8 == 7) least = 40000;
        for (;;) {
            size_t size = least + (next(&s) >> 20) % (least / 4);
            if (live + size > (40u << 20) / threads) break;
            row[count] = make(size);
            live += *(u64 *)row[count++];
        }
        size_t kept = 0;
        for (size_t i = 0; i < count; i++) {
            if (next(&s) >> 61) {
                size_t size = end(row[i]);
                live -= size;
                sum += size;
            } else {
                row[kept++] = row[i];
            }
        }
        count = kept;
    }
    end_row(row, count);
    return sum;
}

static u64 nothing(size_t me) { return end(make(100 + me)); }

typedef struct { u64 *at; size_t len, room; } List;

static inline void push(List *l, u64 x) {
    if (l->len == l->room) {
        l->room = l->room ? l->room * 2 : 4;
        l->at = realloc(l->at, l->room * 8);
    }
    l->at[l->len++] = x;
}

static u64 lists(size_t me) {
    u64 s = seed(me), sum = 0;
    for (size_t round = 0; round < 200 / threads; round++) {
        List some[8] = {0};
        size_t count = 1 + next(&s) % 20000;
        for (size_t i = 0; i < count; i++)
            for (int k = 0; k < 8; k++) push(&some[k], i ^ k);
        for (int k = 0; k < 8; k++) {
            for (size_t i = 0; i < some[k].len; i++) sum += some[k].at[i];
            free(some[k].at);
        }
        for (int i = 0; i < 2000; i++) {
            List l = {0};
            size_t few = 1 + next(&s) % 40;
            for (size_t k = 0; k < few; k++) push(&l, k);
            sum += l.at[few / 2];
            free(l.at);
        }
    }
    return sum;
}

typedef struct { char *at; size_t len, room; } Text;

static inline void add(Text *t, const char *piece, size_t len) {
    if (t->len + len > t->room) {
        size_t room = t->room * 2;
        if (room < t->len + len) room = t->len + len;
        if (room < 16) room = 16;
        t->at = realloc(t->at, t->room = room);
    }
    memcpy(t->at + t->len, piece, len);
    t->len += len;
}

static u64 texts(size_t me) {
    enum { ROW = 1000 };
    static const char piece[] = "abcdefghijklmnopqrstuvwxyz";
    u64 s = seed(me), sum = 0;
    Text *row = calloc(ROW, sizeof *row);
    for (size_t i = 0; i < 800000 / threads; i++) {
        u64 r = next(&s);
        Text t = {0};
        size_t pieces = (r >> 40) % 2000 == 0 ? 8000 : 1 + (r >> 20) % 8;
        for (size_t k = 0; k < pieces; k++) add(&t, piece, 5 + (r >> (k & 15)) % 20);
        Text *at = &row[r % ROW];
        if (at->len) sum += at->len + at->at[at->len - 1];
        free(at->at);
        *at = t;
    }
    for (int i = 0; i < ROW; i++) free(row[i].at);
    free(row);
    return sum;
}

typedef struct { u64 *at; size_t len, room; } Map;

static void put(Map *m, u64 key, u64 value);

static void widen(Map *m) {
    Map old = *m;
    m->room = old.room ? old.room * 2 : 8;
    m->at = calloc(m->room, 16);
    m->len = 0;
    for (size_t i = 0; i < old.room; i++)
        if (old.at[2 * i]) put(m, old.at[2 * i], old.at[2 * i + 1]);
    free(old.at);
}

static void put(Map *m, u64 key, u64 value) {
    if (m->len * 4 >= m->room * 3) widen(m);
    size_t i = key * 0x9e3779b97f4a7c15ull >> 20;
    for (;; i++) {
        i &= m->room - 1;
        if (!m->at[2 * i]) {
            m->at[2 * i] = key;
            m->len++;
        }
        if (m->at[2 * i] == key) {
            m->at[2 * i + 1] += value;
            return;
        }
    }
}

static u64 maps(size_t me) {
    u64 s = seed(me), sum = 0;
    for (size_t round = 0; round < 40 / threads; round++) {
        Map large = {0};
        for (int i = 0; i < 100000; i++) put(&large, next(&s) % 200000 + 1, 1);
        sum += large.len;
        free(large.at);
        for (int i = 0; i < 2000; i++) {
            Map few = {0};
            for (int k = 0; k < 20; k++) put(&few, next(&s) | 1, 1);
            sum += few.len;
            free(few.at);
        }
    }
    return sum;
}

static const struct {
    const char *name;
    u64 (*run)(size_t);
    void (*begin)(void);
    void (*over)(void);
} all[] = {{"larson", larson, 0, larson_over},
           {"xmalloc", xmalloc, 0, xmalloc_over},
           {"cache_scratch", cache_scratch, cache_scratch_begin, 0},
           {"cache_thrash", cache_thrash, 0, 0},
           {"sh6", sh6, 0, 0},
           {"sh8", sh8, 0, sh8_over},
           {"mstress", mstress, 0, blocks_over},
           {"rptest", rptest, 0, rptest_over},
           {"alloc_test", alloc_test, 0, 0},
           {"glibc_simple", glibc_simple, 0, 0},
           {"fragmentation", fragmentation, 0, 0},
           {"nothing", nothing, 0, 0},
           {"lists", lists, 0, 0},
           {"texts", texts, 0, 0},
           {"maps", maps, 0, 0}};

static u64 (*chosen)(size_t);
static _Atomic u64 total;

static void *body(void *me) {
    atomic_fetch_add(&total, chosen((size_t)me));
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    threads = atoi(argv[2]);
    for (unsigned i = 0; i < sizeof all / sizeof *all; i++) {
        if (strcmp(all[i].name, argv[1])) continue;
        chosen = all[i].run;
        struct timespec a, b;
        clock_gettime(CLOCK_MONOTONIC, &a);
        for (int round = 0; round < (chosen == mstress ? 10 : 1); round++) {
            if (all[i].begin) all[i].begin();
            if (threads == 1) {
                body(NULL);
            } else {
                pthread_t t[64];
                for (size_t k = 0; k < threads; k++) pthread_create(&t[k], NULL, body, (void *)k);
                for (size_t k = 0; k < threads; k++) pthread_join(t[k], NULL);
            }
            if (all[i].over) all[i].over();
        }
        clock_gettime(CLOCK_MONOTONIC, &b);
        long most = 0, now = 0;
        char line[200];
        FILE *f = fopen("/proc/self/status", "r");
        while (fgets(line, sizeof line, f)) {
            sscanf(line, "VmHWM: %ld", &most);
            sscanf(line, "VmRSS: %ld", &now);
        }
        fclose(f);
        long ns = (b.tv_sec - a.tv_sec) * 1000000000L + b.tv_nsec - a.tv_nsec;
        printf("%ld %ld %ld %lu\n", ns, most, now, (unsigned long)total);
        return 0;
    }
    return 2;
}
