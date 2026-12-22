#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct __attribute__((packed)) { uint16_t kind; uint32_t id; uint64_t amount; float rate; uint16_t extra; } Head;

int main(int argc, char **argv) {
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 3000000;
    uint8_t *data = malloc(n * 40);
    size_t len = 0;
    uint64_t s = 21;
    for (size_t i = 0; i < n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        Head h = { s >> 62, i, s >> 30, (float)(s >> 50 & 255) / 8, (s >> 45 & 3) * 4 };
        memcpy(data + len, &h, sizeof h);
        len += sizeof h;
        for (int k = 0; k < h.extra; k++) data[len++] = s >> k;
    }
    uint64_t total = 0, wrong = 0;
    double weighted = 0;
    for (int round = 0; round < 10; round++) {
        size_t at = 0;
        while (len - at >= sizeof(Head)) {
            const Head *h = (const Head *)(data + at);
            at += sizeof(Head);
            if (len - at < h->extra) { wrong++; break; }
            switch (h->kind) {
            case 0: total += h->amount; break;
            case 1: total ^= h->id; break;
            case 2: total += h->amount >> 7; break;
            default: weighted += h->rate; break;
            }
            for (uint32_t k = 0; k < h->extra; k += 4) { uint32_t w; memcpy(&w, data + at + k, 4); total += __builtin_bswap32(w); }
            at += h->extra;
        }
    }
    printf("%lu %lu %.1f\n", total, wrong, weighted);
}
