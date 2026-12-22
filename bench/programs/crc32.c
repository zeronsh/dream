#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t T[8][256];

static void fill_tables(void) {
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) c = c & 1 ? c >> 1 ^ 0xedb88320 : c >> 1;
        T[0][i] = c;
    }
    for (uint32_t i = 0; i < 256; i++)
        for (int k = 1; k < 8; k++) T[k][i] = T[k - 1][i] >> 8 ^ T[0][T[k - 1][i] & 255];
}

static uint32_t crc32(const uint8_t *p, size_t n) {
    uint32_t c = 0xffffffff;
    for (; n >= 8; p += 8, n -= 8) {
        uint32_t a = c ^ (p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24);
        c = T[7][a & 255] ^ T[6][a >> 8 & 255] ^ T[5][a >> 16 & 255] ^ T[4][a >> 24] ^ T[3][p[4]] ^ T[2][p[5]] ^ T[1][p[6]] ^ T[0][p[7]];
    }
    for (; n; p++, n--) c = T[0][(c ^ *p) & 255] ^ c >> 8;
    return ~c;
}

int main(int argc, char **argv) {
    size_t size = argc > 1 ? strtoul(argv[1], 0, 10) : 200000000;
    uint8_t *data = malloc(size + 1);
    for (size_t i = 0; i < size; i++) data[i] = i * 31 + (i >> 8);
    fill_tables();
    printf("%08x\n", crc32(data, size));
    free(data);
}
