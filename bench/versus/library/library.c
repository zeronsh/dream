#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "simdutf_c.h"
#include "libdeflate.h"
#include "zstd.h"
#include "yyjson.h"
#define XXH_INLINE_ALL
#include "xxhash.h"
#include "ksort.h"

typedef uint64_t u64;
typedef uint32_t u32;
typedef struct { const char *at; size_t len; } Text;
typedef struct { u32 key, place; u64 rest[3]; } Record;

#define NAME map
#define KEY_TY u64
#define VAL_TY u64
#include "verstable.h"

static u64 hash_text(Text t) { return XXH3_64bits(t.at, t.len); }
static _Bool same_text(Text a, Text b) { return a.len == b.len && !memcmp(a.at, b.at, a.len); }
#define NAME words
#define KEY_TY Text
#define VAL_TY u64
#define HASH_FN hash_text
#define CMPR_FN same_text
#include "verstable.h"

static int text_before(Text a, Text b) {
    int c = memcmp(a.at, b.at, a.len < b.len ? a.len : b.len);
    return c < 0 || (!c && a.len < b.len);
}
#define itself(x) (x)
#define by_key(r) ((r).key)
#define float_before(a, b) ((a) < (b))
KRADIX_SORT_INIT(whole, u64, itself, 8)
KSORT_INIT(floats, double, float_before)
KSORT_INIT(texts, Text, text_before)

#define FULL 32
typedef struct Leaf Leaf;
struct Leaf { u32 count; u64 keys[FULL], values[FULL]; Leaf *next; };
typedef struct { u32 count; u64 keys[FULL]; void *kids[FULL + 1]; } Inner;
typedef struct { void *root; int height; size_t count; } Tree;

static u32 rank(const u64 *keys, u32 n, u64 key) {
    u32 r = 0;
    for (u32 i = 0; i < FULL; i++) r += (i < n) & (keys[i] < key);
    return r;
}
static u32 upper(const u64 *keys, u32 n, u64 key) {
    u32 r = 0;
    for (u32 i = 0; i < FULL; i++) r += (i < n) & (keys[i] <= key);
    return r;
}
static void *grow_tree(Tree *t, void *at, int height, u64 key, u64 value, u64 *middle) {
    if (!height) {
        Leaf *l = at;
        u32 i = rank(l->keys, l->count, key);
        if (i < l->count && l->keys[i] == key) {
            l->values[i] = value;
            return 0;
        }
        t->count++;
        Leaf *right = 0;
        if (l->count == FULL) {
            right = malloc(sizeof *right);
            right->count = l->count = FULL / 2;
            memcpy(right->keys, l->keys + FULL / 2, sizeof l->keys / 2);
            memcpy(right->values, l->values + FULL / 2, sizeof l->values / 2);
            right->next = l->next;
            l->next = right;
            *middle = right->keys[0];
            if (i > FULL / 2) l = right, i -= FULL / 2;
        }
        memmove(l->keys + i + 1, l->keys + i, (l->count - i) * 8);
        memmove(l->values + i + 1, l->values + i, (l->count - i) * 8);
        l->keys[i] = key;
        l->values[i] = value;
        l->count++;
        return right;
    }
    Inner *n = at;
    u32 i = upper(n->keys, n->count, key);
    u64 up;
    void *kid = grow_tree(t, n->kids[i], height - 1, key, value, &up);
    if (!kid) return 0;
    Inner *right = 0;
    if (n->count == FULL) {
        right = malloc(sizeof *right);
        *middle = n->keys[FULL / 2];
        right->count = FULL / 2 - 1;
        memcpy(right->keys, n->keys + FULL / 2 + 1, right->count * 8);
        memcpy(right->kids, n->kids + FULL / 2 + 1, (right->count + 1) * 8);
        n->count = FULL / 2;
        if (i > FULL / 2) n = right, i -= FULL / 2 + 1;
    }
    memmove(n->keys + i + 1, n->keys + i, (n->count - i) * 8);
    memmove(n->kids + i + 2, n->kids + i + 1, (n->count - i) * 8);
    n->keys[i] = up;
    n->kids[i + 1] = kid;
    n->count++;
    return right;
}
static void tree_put(Tree *t, u64 key, u64 value) {
    if (!t->root) t->root = calloc(1, sizeof(Leaf));
    u64 middle;
    void *right = grow_tree(t, t->root, t->height, key, value, &middle);
    if (!right) return;
    Inner *top = malloc(sizeof *top);
    top->count = 1;
    top->keys[0] = middle;
    top->kids[0] = t->root;
    top->kids[1] = right;
    t->root = top;
    t->height++;
}
static const Leaf *tree_seek(const Tree *t, u64 key, u32 *at) {
    void *n = t->root;
    for (int h = t->height; h; h--) n = ((Inner *)n)->kids[upper(((Inner *)n)->keys, ((Inner *)n)->count, key)];
    const Leaf *l = n;
    *at = rank(l->keys, l->count, key);
    return l;
}

static u64 next(u64 *d) { return *d = *d * 6364136223846793005u + 1442695040888963407u; }
static u64 roll(u64 *d, u64 sides) { return (next(d) >> 33) % sides; }

static double from;
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static const char *folder;
static Text load(const char *name) {
    char path[1000];
    snprintf(path, sizeof path, "%s/%s", folder, name);
    FILE *f = fopen(path, "rb");
    fseek(f, 0, SEEK_END);
    size_t n = (size_t)ftell(f);
    rewind(f);
    char *p = malloc(n + 64);
    if (fread(p, 1, n, f) != n) exit(1);
    memset(p + n, 0, 64);
    fclose(f);
    return (Text){ p, n };
}

static const char *word(const char *p, const char *end, Text *w) {
    while (p < end && (unsigned char)*p <= ' ') p++;
    w->at = p;
    while (p < end && (unsigned char)*p > ' ') p++;
    w->len = (size_t)(p - w->at);
    return w->len ? p : 0;
}

static int texts(const char *what, u64 *sum) {
    int of_ints = strstr(what, "_ints") != 0, of_floats = strstr(what, "_floats") != 0;
    Text t = load(!strcmp(what, "utf8") ? "mixed.txt" : of_ints ? "ints.txt" : of_floats ? "floats.txt" : "words.txt");
    const char *p = t.at, *end = t.at + t.len;
    from = now();
    if (!strcmp(what, "lines")) {
        for (const char *q; p < end; p = q + 1) {
            q = memchr(p, '\n', (size_t)(end - p));
            if (!q) q = end;
            *sum += (u64)(q - p) & 1;
        }
    } else if (!strcmp(what, "count_words")) {
        for (Text w; (p = word(p, end, &w));) *sum += w.len & 1;
    } else if (!strcmp(what, "find")) {
        while ((p = memmem(p, (size_t)(end - p), "quophakaneter", 13))) p += 13, ++*sum;
    } else if (!strcmp(what, "utf8")) {
        for (int i = 0; i < 10; i++) *sum += simdutf_validate_utf8(t.at + i, t.len - (size_t)i);
    } else if (!strcmp(what, "replace")) {
        char *out = malloc(t.len + 1), *o = out;
        for (const char *q; (q = memmem(p, (size_t)(end - p), "ter", 3)); p = q + 3) {
            o = (char *)memcpy(o, p, (size_t)(q - p)) + (q - p);
            *o++ = 'x';
        }
        o = (char *)memcpy(o, p, (size_t)(end - p)) + (end - p);
        *sum = (u64)(o - out);
    } else if (of_ints || of_floats) {
        yyjson_val v;
        size_t n = 0;
        yyjson_val *all = malloc(1000001 * sizeof *all);
        if (!strncmp(what, "read", 4)) {
            for (; p < end; p++) {
                p = yyjson_read_number(p, &v, 0, 0, 0);
                if (of_ints) *sum += (u64)yyjson_get_sint(&v);
                else {
                    double x = yyjson_get_num(&v);
                    u64 bits;
                    memcpy(&bits, &x, 8);
                    *sum ^= bits;
                }
            }
        } else {
            for (; p < end; p++) p = yyjson_read_number(p, &all[n++], 0, 0, 0);
            from = now();
            char *out = malloc(n * 40), *o = out;
            for (size_t i = 0; i < n; i++) {
                o = yyjson_write_number(&all[i], o);
                *o++ = '\n';
            }
            *sum = of_ints ? (u64)(o - out) : o - out > 1000000;
        }
    } else return 0;
    return 1;
}

static u64 smaller(const char *what, size_t size) { return printf("%s_size %.3f kB\n", what, (double)size / 1e3) > 0; }

static int codecs(const char *what, u64 *sum) {
    Text t = load(!strcmp(what, "gunzip") ? "words.gz" : !strcmp(what, "unzstd") ? "words.zst" : "words.txt");
    size_t room = t.len < 16000000 ? 17000000 : t.len * 3 / 2, got = 0;
    from = now();
    char *out = malloc(room);
    if (!strcmp(what, "gunzip")) {
        libdeflate_gzip_decompress(libdeflate_alloc_decompressor(), t.at, t.len, out, room, &got);
        *sum = got;
    } else if (!strcmp(what, "unzstd")) *sum = ZSTD_decompress(out, room, t.at, t.len);
    else if (!strcmp(what, "gzip")) *sum = smaller(what, libdeflate_gzip_compress(libdeflate_alloc_compressor(6), t.at, t.len, out, room));
    else if (!strcmp(what, "zstd")) *sum = smaller(what, ZSTD_compress(out, room, t.at, t.len, 3));
    else if (!strcmp(what, "crc32")) for (int i = 0; i < 10; i++) *sum = *sum * 31 + libdeflate_crc32(0, t.at + i, t.len - (size_t)i);
    else if (!strcmp(what, "hash")) {
        for (int i = 0; i < 10; i++) *sum ^= XXH3_64bits_withSeed(t.at + i, t.len - (size_t)i, (u64)i);
        *sum = *sum != 1;
    } else if (!strcmp(what, "to_base64")) *sum = simdutf_binary_to_base64(t.at, t.len, out, SIMDUTF_BASE64_DEFAULT);
    else if (!strcmp(what, "from_base64")) {
        size_t n = simdutf_binary_to_base64(t.at, t.len, out, SIMDUTF_BASE64_DEFAULT);
        from = now();
        char *back = malloc(t.len + 64);
        *sum = simdutf_base64_to_binary(out, n, back, SIMDUTF_BASE64_DEFAULT, SIMDUTF_LAST_CHUNK_LOOSE).count;
        fprintf(stderr, "%s", back[0] ? "" : "?");
    } else return 0;
    return 1;
}

static void records_sort(Record *a, Record *b, size_t n) {
    for (int shift = 0; shift < 32; shift += 11) {
        size_t count[2049] = {0};
        for (size_t i = 0; i < n; i++) count[((a[i].key >> shift) & 2047) + 1]++;
        for (int i = 0; i < 2048; i++) count[i + 1] += count[i];
        for (size_t i = 0; i < n; i++) b[count[(a[i].key >> shift) & 2047]++] = a[i];
        Record *t = a;
        a = b;
        b = t;
    }
    memcpy(b, a, n * sizeof *a);
}

static int sorts(const char *what, u64 *sum) {
    u64 dice = 1;
    size_t n = 1000000;
    if (!strcmp(what, "sort_strings")) {
        Text t = load("words.txt"), *all = malloc(500000 * sizeof *all);
        const char *p = t.at;
        for (size_t i = 0; i < 500000; i++) p = word(p, t.at + t.len, &all[i]);
        from = now();
        ks_introsort(texts, 500000, all);
        *sum = all[250000].len;
    } else if (!strcmp(what, "sort_records")) {
        Record *all = malloc(n * sizeof *all);
        for (size_t i = 0; i < n; i++) all[i] = (Record){ (u32)roll(&dice, 100000), (u32)i, { i, i, i } };
        from = now();
        records_sort(all, malloc(n * sizeof *all), n);
        *sum = all[n / 2].place;
    } else if (!strcmp(what, "sort_floats")) {
        double *all = malloc(n * 8);
        for (size_t i = 0; i < n; i++) all[i] = (double)next(&dice) / 1e9;
        from = now();
        ks_introsort(floats, n, all);
        *sum = (u64)all[n / 2];
    } else {
        u64 *all = malloc(n * 8);
        for (size_t i = 0; i < n; i++)
            all[i] = !strcmp(what, "sort_random") ? next(&dice) : !strcmp(what, "sort_few") ? roll(&dice, 20) : roll(&dice, 100) == 0 ? roll(&dice, n) : i;
        from = now();
        radix_sort_whole(all, all + n);
        *sum = all[n / 2];
    }
    return 1;
}

static int maps(const char *what, u64 *sum) {
    u64 dice = 1, n = 1000000;
    if (!strcmp(what, "map_words")) {
        Text t = load("words.txt");
        from = now();
        words m;
        vt_init(&m);
        const char *p = t.at;
        for (Text w; (p = word(p, t.at + t.len, &w));) vt_get_or_insert(&m, w, 0).data->val++;
        *sum = vt_size(&m);
        return 1;
    }
    map m;
    vt_init(&m);
    if (!strcmp(what, "map_churn")) {
        u64 old = 1;
        for (u64 i = 0; i < 100000; i++) vt_insert(&m, next(&dice) >> 1, i);
        from = now();
        for (u64 i = 0; i < 3000000; i++) {
            map_itr at = vt_get(&m, next(&old) >> 1);
            if (!vt_is_end(at)) {
                *sum += at.data->val;
                vt_erase_itr(&m, at);
            }
            vt_insert(&m, next(&dice) >> 1, i);
        }
        *sum += vt_size(&m);
        return 1;
    }
    for (u64 i = 0; i < n; i++) vt_insert(&m, next(&dice) >> 1, i);
    if (!strcmp(what, "map_insert")) {
        *sum = vt_size(&m);
        return 1;
    }
    from = now();
    if (!strcmp(what, "map_iterate")) {
        for (int i = 0; i < 10; i++)
            for (map_itr at = vt_first(&m); !vt_is_end(at); at = vt_next(at)) *sum += at.data->key ^ at.data->val;
        return 1;
    }
    if (!strcmp(what, "map_shuffled")) {
        u64 *keys = malloc(n * 8), *asked = malloc(n * 8);
        dice = 1;
        for (u64 i = 0; i < n; i++) keys[i] = next(&dice) >> 1;
        for (u64 i = 0; i < n; i++) asked[i] = keys[i * 611953 % n];
        from = now();
        for (int k = 0; k < 2; k++)
            for (u64 i = 0; i < n; i++) {
                map_itr at = vt_get(&m, asked[i]);
                if (!vt_is_end(at)) *sum += at.data->val;
            }
        return 1;
    }
    for (int k = 0; k < 2; k++) {
        dice = !strcmp(what, "map_hit") ? 1 : 2;
        for (u64 i = 0; i < n; i++) {
            map_itr at = vt_get(&m, next(&dice) >> 1);
            if (!vt_is_end(at)) *sum += at.data->val;
        }
    }
    return 1;
}

static int trees(const char *what, u64 *sum) {
    u64 dice = 1, n = 500000;
    Tree t = {0};
    for (u64 i = 0; i < n; i++) tree_put(&t, next(&dice) >> 1, i);
    if (!strcmp(what, "tree_insert")) {
        *sum = t.count;
        return 1;
    }
    from = now();
    u32 at;
    if (!strcmp(what, "tree_range")) {
        for (int i = 0; i < 50000; i++) {
            const Leaf *l = tree_seek(&t, next(&dice) >> 1, &at);
            for (int k = 0; k < 50 && l; l = l->next, at = 0)
                for (; at < l->count && k < 50; at++, k++) *sum += l->keys[at] ^ l->values[at];
        }
        return 1;
    }
    dice = 1;
    for (u64 i = 0; i < n; i++) {
        u64 key = next(&dice) >> 1;
        const Leaf *l = tree_seek(&t, key, &at);
        if (at < l->count && l->keys[at] == key) *sum += l->values[at];
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    const char *what = argv[1];
    folder = argv[2];
    u64 sum = 0;
    from = now();
    int known = !strncmp(what, "sort", 4) ? sorts(what, &sum) : !strncmp(what, "map", 3) ? maps(what, &sum) : !strncmp(what, "tree", 4) ? trees(what, &sum) : codecs(what, &sum) || texts(what, &sum);
    if (known) {
        printf("%s %.3f ms\n", what, (now() - from) / 1e6);
        fprintf(stderr, "%lu\n", sum);
    }
}
