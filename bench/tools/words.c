#define VALUE struct { uint32_t count; }
#include "files.h"
#include "table.h"
#include <ctype.h>

static int by_count(const void *a, const void *b) {
    const Slot *x = a, *y = b;
    if (x->value.count != y->value.count) return x->value.count < y->value.count ? 1 : -1;
    int order = memcmp(x->key, y->key, x->len < y->len ? x->len : y->len);
    return order ? order : (int)x->len - (int)y->len;
}

int main(int argc, char **argv) {
    size_t len, n = 0;
    char *text = load(argv[1], &len);
    if (!text) return perror(argv[1]), 1;
    Table counts = {0};
    for (size_t i = 0; i < len;) {
        size_t from = i;
        for (; i < len && isalpha((unsigned char)text[i]); i++) text[i] = tolower((unsigned char)text[i]);
        if (i > from) {
            uint64_t hash = hash_of(text + from, i - from);
            Slot *s = find(&counts, text + from, i - from, hash);
            if (!s) s = add(&counts, text + from, i - from, hash);
            s->value.count++;
        }
        i++;
    }
    for (size_t i = 0; i < counts.room; i++)
        if (counts.slots[i].key) counts.slots[n++] = counts.slots[i];
    qsort(counts.slots, n, sizeof(Slot), by_count);
    printf("%zu different words\n", n);
    for (size_t i = 0; i < n && i < 20; i++) printf("%8u %.*s\n", counts.slots[i].value.count, (int)counts.slots[i].len, counts.slots[i].key);
}
