#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    char *at;
    size_t len;
} String;

static uint64_t roll(uint64_t *state, uint64_t sides) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (*state >> 33) % sides;
}

static int compare(const String *a, const String *b) {
    int order = memcmp(a->at, b->at, a->len < b->len ? a->len : b->len);
    return order ? order : (a->len > b->len) - (a->len < b->len);
}

static void merge_sort(String *p, String *space, size_t n) {
    if (n <= 16) {
        for (size_t i = 1; i < n; i++) {
            String x = p[i];
            size_t j = i;
            for (; j > 0 && compare(&x, &p[j - 1]) < 0; j--) p[j] = p[j - 1];
            p[j] = x;
        }
        return;
    }
    size_t half = n / 2, i = 0, j = half, k = 0;
    merge_sort(p, space, half);
    merge_sort(p + half, space, n - half);
    memcpy(space, p, half * sizeof(String));
    while (i < half && j < n) p[k++] = compare(&p[j], &space[i]) < 0 ? p[j++] : space[i++];
    memcpy(p + k, space + i, (half - i) * sizeof(String));
}

int main(int argc, char **argv) {
    size_t count = argc > 1 ? strtoul(argv[1], 0, 10) : 300000;
    uint64_t state = 9;
    String *words = malloc(count * sizeof(String)), *space = malloc(count * sizeof(String));
    for (size_t i = 0; i < count; i++) {
        size_t len = roll(&state, 16) + 4;
        words[i] = (String){malloc(len + 1), len};
        for (size_t k = 0; k < len; k++) words[i].at[k] = 'a' + roll(&state, 26);
        words[i].at[len] = 0;
    }
    merge_sort(words, space, count);
    uint64_t h = 0;
    for (size_t i = 0; i < count; i++) h = h * 31 + ((uint8_t)words[i].at[0] * 256u + (uint8_t)words[i].at[3]) + words[i].len;
    printf("%s %s %s %lu\n", words[0].at, words[count / 2].at, words[count - 1].at, h);
    for (size_t i = 0; i < count; i++) free(words[i].at);
    free(words);
    free(space);
}
