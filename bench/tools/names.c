#define VALUE struct { uint32_t visits; }
#include "table.h"

static uint64_t state = 1;

static uint64_t roll(void) {
    state = state * 6364136223846793005 + 1442695040888963407;
    return state >> 33;
}

static size_t write_name(char *into, uint64_t n) { return sprintf(into, "user-%lu@%lu.example.com", n, n % 97); }

int main(int argc, char **argv) {
    uint64_t count = argc > 1 ? strtoull(argv[1], NULL, 10) : 1000000, hits = 0, most = 0, removed = 0, sum = 0;
    Table visits = {0};
    char name[64];
    for (uint64_t round = 0; round < 3; round++) {
        for (uint64_t i = 0; i < count; i++) {
            size_t len = write_name(name, roll() % (count * 2));
            uint64_t hash = hash_of(name, len);
            Slot *s = find(&visits, name, len, hash);
            if (!s) s = add(&visits, strdup(name), len, hash);
            s->value.visits++;
        }
        if (visits.len > most) most = visits.len;
        for (uint64_t i = 0; i < count; i++) {
            size_t len = write_name(name, roll() % (count * 4));
            hits += find(&visits, name, len, hash_of(name, len)) != NULL;
        }
        for (uint64_t n = 0; n < count * 2; n++) {
            if (n % 8 == round) continue;
            size_t len = write_name(name, n);
            Slot *s = find(&visits, name, len, hash_of(name, len));
            if (!s) continue;
            free(s->key);
            take_out(&visits, s);
            removed++;
        }
    }
    for (size_t i = 0; i < visits.room; i++)
        if (visits.slots[i].key && visits.slots[i].key != gone) sum += visits.slots[i].value.visits;
    printf("%zu left, %lu at most, %lu found, %lu removed, %lu visits\n", visits.len, most, hits, removed, sum);
}
