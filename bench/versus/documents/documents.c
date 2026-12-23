#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "yyjson.h"

typedef uint64_t u64;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static char *load(const char *folder, const char *name, size_t *n) {
    char path[2000];
    snprintf(path, sizeof path, "%s/%s", folder, name);
    FILE *f = fopen(path, "rb");
    if (!f) exit(1);
    fseek(f, 0, SEEK_END);
    *n = (size_t)ftell(f);
    rewind(f);
    char *p = calloc(*n + 64, 1);
    if (fread(p, 1, *n, f) != *n) exit(1);
    fclose(f);
    return p;
}

static u64 size(yyjson_val *v) { return yyjson_is_ctn(v) ? yyjson_get_len(v) : 1; }

static u64 whole(const char *text, size_t n, int turns, const char *key) {
    u64 sum = 0;
    for (int i = 0; i < turns; i++) {
        yyjson_doc *d = yyjson_read(text, n, 0);
        yyjson_val *root = yyjson_doc_get_root(d), *inner = yyjson_obj_get(root, key);
        sum += size(root) + (inner ? size(inner) : 0);
        yyjson_doc_free(d);
    }
    return sum;
}

static u64 count(const char *text, size_t n, const char *pattern) {
    int error;
    size_t where, at = 0;
    u64 sum = 0;
    pcre2_code *code = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &error, &where, 0);
    pcre2_jit_compile(code, PCRE2_JIT_COMPLETE);
    pcre2_match_data *m = pcre2_match_data_create_from_pattern(code, 0);
    while (pcre2_match(code, (PCRE2_SPTR)text, n, at, 0, m, 0) > 0) {
        const size_t *found = pcre2_get_ovector_pointer(m);
        sum += found[1] - found[0];
        at = found[1];
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    const char *what = argv[1];
    char json[1500];
    snprintf(json, sizeof json, "%s/../sources/simdjson-data/jsonexamples", argv[2]);
    size_t n;
    char *text = !strcmp(what, "json_citm") ? load(json, "citm_catalog.json", &n) : !strcmp(what, "json_canada") ? load(json, "canada.json", &n) : !strncmp(what, "json", 4) ? load(json, "twitter.json", &n) : load(argv[2], "words.txt", &n);
    double from = now();
    u64 sum = 0;
    if (!strcmp(what, "json_twitter")) sum = whole(text, n, 50, "statuses");
    else if (!strcmp(what, "json_citm")) sum = whole(text, n, 20, "events");
    else if (!strcmp(what, "json_canada")) sum = whole(text, n, 10, "features");
    else if (!strcmp(what, "json_typed")) {
        for (int i = 0; i < 50; i++) {
            yyjson_doc *d = yyjson_read(text, n, 0);
            yyjson_val *all = yyjson_obj_get(yyjson_doc_get_root(d), "statuses"), *s;
            size_t at, most;
            yyjson_arr_foreach(all, at, most, s) {
                yyjson_val *user = yyjson_obj_get(s, "user");
                sum += yyjson_get_uint(yyjson_obj_get(user, "followers_count")) + yyjson_get_uint(yyjson_obj_get(s, "retweet_count"));
                sum += yyjson_get_len(yyjson_obj_get(user, "screen_name")) + yyjson_get_len(yyjson_obj_get(s, "text"));
            }
            yyjson_doc_free(d);
        }
    } else if (!strcmp(what, "json_write")) {
        yyjson_doc *d = yyjson_read(text, n, 0);
        from = now();
        for (int i = 0; i < 50; i++) {
            size_t len;
            char *out = yyjson_write(d, 0, &len);
            sum += len > 400000;
            free(out);
        }
    } else if (!strcmp(what, "regex_choice")) sum = count(text, n, "quophaka|terranne|velyl|suranbur");
    else if (!strcmp(what, "regex_word")) sum = count(text, n, "[a-z]+ranter\\b");
    else if (!strcmp(what, "regex_pair")) sum = count(text, n, "\\bka[a-z]* lo[a-z]*\\b");
    else sum = count(text, n, "[a-z]{12,}\\n");
    printf("%s %.3f ms\n", what, (now() - from) / 1e6);
    fprintf(stderr, "%lu\n", sum);
}
