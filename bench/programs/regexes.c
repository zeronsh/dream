#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t roll(uint64_t *state, uint64_t sides) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (*state >> 33) % sides;
}

static bool is_letter(char c) {
    return c >= 'a' && c <= 'z';
}

static bool find_email(const char *text, size_t len, size_t from, size_t *start, size_t *end) {
    size_t i = from;
    while (i < len) {
        while (i < len && !is_letter(text[i])) i++;
        size_t begin = i;
        while (i < len && is_letter(text[i])) i++;
        if (i == len || text[i] != '@') continue;
        size_t domain = i + 1, k = domain;
        while (k < len && is_letter(text[k])) k++;
        if (k > domain && len - k >= 4 && !memcmp(text + k, ".com", 4)) {
            *start = begin;
            *end = k + 4;
            return true;
        }
    }
    return false;
}

int main(int argc, char **argv) {
    static const char *const ends[4] = {"@example.com ", "@example.org ", "@nowhere ", ".\n"};
    size_t size = argc > 1 ? strtoul(argv[1], 0, 10) : 16000000, len = 0;
    char *text = malloc(size + 64);
    uint64_t state = 23;
    while (len < size) {
        for (uint64_t n = roll(&state, 8) + 1; n > 0; n--) text[len++] = 'a' + roll(&state, 26);
        uint64_t kind = roll(&state, 40);
        const char *end = kind < 4 ? ends[kind] : " ";
        size_t n = strlen(end);
        memcpy(text + len, end, n);
        len += n;
    }
    size_t count = 0, length = 0;
    uint64_t h = 0;
    for (int round = 0; round < 5; round++) {
        size_t start, end = 0;
        while (find_email(text, len, end, &start, &end)) {
            count++;
            length += end - start;
            h = h * 31 + (uint8_t)text[start];
        }
    }
    printf("%zu %zu %lu\n", count, length, h);
    free(text);
}
