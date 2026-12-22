#include "common.h"

KERNEL uint32_t histogram(const uint8_t *a, size_t n) {
    uint32_t count[256] = { 0 };
    for (size_t i = 0; i < n; i++) count[a[i]]++;
    uint32_t most = 0;
    for (int i = 0; i < 256; i++) if (count[i] > most) most = count[i];
    return most;
}

KERNEL uint32_t histogram4(const uint8_t *a, size_t n) {
    uint32_t count[4][256] = { { 0 } };
    for (size_t i = 0; i + 4 <= n; i += 4)
        for (int k = 0; k < 4; k++) count[k][a[i + k]]++;
    uint32_t most = 0;
    for (int i = 0; i < 256; i++) {
        uint32_t s = count[0][i] + count[1][i] + count[2][i] + count[3][i];
        if (s > most) most = s;
    }
    return most;
}

KERNEL void radix_pass(const uint32_t *restrict a, int32_t *restrict b, size_t n, unsigned shift) {
    uint32_t start[256] = { 0 };
    for (size_t i = 0; i < n; i++) start[a[i] >> (shift & 31) & 255]++;
    uint32_t sum = 0;
    for (int i = 0; i < 256; i++) {
        uint32_t c = start[i];
        start[i] = sum;
        sum += c;
    }
    for (size_t i = 0; i < n; i++) b[start[a[i] >> (shift & 31) & 255]++] = (int32_t)a[i];
}

KERNEL void gather_f32(const float *restrict a, const uint32_t *restrict at, float *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[at[i]];
}

KERNEL uint64_t translate_u8(const uint8_t *restrict a, const uint8_t table[256], uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = table[a[i]];
    return b[0];
}

KERNEL void prefix_sum(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) {
        s += (uint32_t)a[i];
        b[i] = (int32_t)s;
    }
}

KERNEL void running_max(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    int32_t m = INT32_MIN;
    for (size_t i = 0; i < n; i++) {
        if (a[i] > m) m = a[i];
        b[i] = m;
    }
}

KERNEL void delta_encode(const int32_t *restrict a, int32_t *restrict b, size_t n) {
    int32_t last = 0;
    for (size_t i = 0; i < n; i++) {
        b[i] = (int32_t)((uint32_t)a[i] - (uint32_t)last);
        last = a[i];
    }
}

KERNEL uint32_t fnv1a(const uint8_t *a, size_t n) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < n; i++) h = (h ^ a[i]) * 16777619u;
    return h;
}

static uint32_t crc_entry(uint32_t i) {
    for (int k = 0; k < 8; k++) i = i & 1 ? 0xedb88320u ^ i >> 1 : i >> 1;
    return i;
}

KERNEL uint32_t crc32_bytes(const uint32_t table[256], const uint8_t *a, size_t n) {
    uint32_t c = 0xffffffffu;
    for (size_t i = 0; i < n; i++) c = table[(c ^ a[i]) & 255] ^ c >> 8;
    return ~c;
}

KERNEL uint32_t adler32(const uint8_t *data, size_t n) {
    uint32_t a = 1, b = 0;
    size_t i = 0;
    while (i < n) {
        size_t end = n - i < 4096 ? n : i + 4096;
        for (; i < end; i++) {
            a += data[i];
            b += a;
        }
        a %= 65521;
        b %= 65521;
    }
    return b << 16 | a;
}

KERNEL uint64_t hash_words(const uint64_t *a, size_t n) {
    uint64_t h = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t x = a[i] * 0x9e3779b97f4a7c15u;
        x ^= x >> 32;
        h = (h ^ x) * 0xbf58476d1ce4e5b9u;
        h = h << 27 | h >> 37;
    }
    return h;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    const char *which = argv[1];
    size_t reps = strtoull(argv[2], 0, 10), n = strtoull(argv[3], 0, 10);
    Data d = make(n);
    uint32_t crc[256];
    for (uint32_t i = 0; i < 256; i++) crc[i] = crc_entry(i);
    uint64_t acc = 0;
    VALUE("histogram", histogram(d.b1, n))
    VALUE("histogram4", histogram4(d.b1, n))
    EFFECT("radix_pass", radix_pass(d.u2, d.i3, n, 8))
    EFFECT("gather_f32", gather_f32(d.f1, d.u1, d.f3, n))
    VALUE("translate_u8", translate_u8(d.text, d.b2, d.b3, n))
    EFFECT("prefix_sum", prefix_sum(d.i1, d.i3, n))
    EFFECT("running_max", running_max(d.i1, d.i3, n))
    EFFECT("delta_encode", delta_encode(d.i1, d.i3, n))
    VALUE("fnv1a", fnv1a(d.b1, n))
    VALUE("crc32_bytes", crc32_bytes(crc, d.b1, n))
    VALUE("adler32", adler32(d.b1, n))
    VALUE("hash_words", hash_words(d.w1, n))
    EFFECT("none", (void)0)
    printf("%016llx\n", (unsigned long long)mix(acc, digest(&d)));
    return 0;
}
