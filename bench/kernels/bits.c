#include "common.h"

KERNEL uint64_t popcount_u64(const uint64_t *a, size_t n) {
    uint64_t c = 0;
    for (size_t i = 0; i < n; i++) c += (uint64_t)__builtin_popcountll(a[i]);
    return c;
}

KERNEL uint64_t hamming(const uint64_t *a, const uint64_t *b, size_t n) {
    uint64_t c = 0;
    for (size_t i = 0; i < n; i++) c += (uint64_t)__builtin_popcountll(a[i] ^ b[i]);
    return c;
}

KERNEL void reverse_bits(const uint32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t x = a[i];
        x = (x >> 1 & 0x55555555u) | (x & 0x55555555u) << 1;
        x = (x >> 2 & 0x33333333u) | (x & 0x33333333u) << 2;
        x = (x >> 4 & 0x0f0f0f0fu) | (x & 0x0f0f0f0fu) << 4;
        x = (x >> 8 & 0x00ff00ffu) | (x & 0x00ff00ffu) << 8;
        b[i] = (int32_t)(x >> 16 | x << 16);
    }
}

static uint64_t spread(uint32_t v) {
    uint64_t x = v;
    x = (x | x << 16) & 0x0000ffff0000ffffu;
    x = (x | x << 8) & 0x00ff00ff00ff00ffu;
    x = (x | x << 4) & 0x0f0f0f0f0f0f0f0fu;
    x = (x | x << 2) & 0x3333333333333333u;
    x = (x | x << 1) & 0x5555555555555555u;
    return x;
}

KERNEL void morton(const uint32_t *restrict a, const uint32_t *restrict b, uint64_t *restrict c, size_t n) {
    for (size_t i = 0; i < n; i++) c[i] = spread(a[i]) | spread(b[i]) << 1;
}

KERNEL uint64_t leading_zeros(const uint32_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i] ? (uint64_t)__builtin_clz(a[i]) : 32;
    return s;
}

KERNEL uint64_t set_bits(const uint64_t *a, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t x = a[i];
        while (x) {
            s += i * 64 + (uint64_t)__builtin_ctzll(x);
            x &= x - 1;
        }
    }
    return s;
}

KERNEL void rotate_mix(const uint32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t x = a[i];
        b[i] = (int32_t)(((x << 7 | x >> 25) ^ (x << 18 | x >> 14) ^ x >> 3) + x);
    }
}

KERNEL void byte_swap(const uint32_t *restrict a, int32_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = (int32_t)__builtin_bswap32(a[i]);
}

KERNEL uint64_t xorshift(uint64_t s, size_t n) {
    uint64_t t = 0;
    for (size_t i = 0; i < n; i++) {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        t += s;
    }
    return t;
}

KERNEL size_t pack_flags(const int32_t *restrict a, uint8_t *restrict b, size_t n) {
    size_t o = 0;
    for (size_t i = 0; i + 8 <= n; i += 8) {
        uint8_t x = 0;
        for (int j = 0; j < 8; j++) x |= (uint8_t)((a[i + j] < 0) << j);
        b[o++] = x;
    }
    return o;
}

MAIN(
    VALUE("popcount_u64", popcount_u64(d.w1, n))
    VALUE("hamming", hamming(d.w1, d.w2, n))
    EFFECT("reverse_bits", reverse_bits(d.u2, d.i3, n))
    EFFECT("morton", morton(d.u1, d.u2, d.w3, n))
    VALUE("leading_zeros", leading_zeros(d.u2, n))
    VALUE("set_bits", set_bits(d.w1, n))
    EFFECT("rotate_mix", rotate_mix(d.u2, d.i3, n))
    EFFECT("byte_swap", byte_swap(d.u2, d.i3, n))
    VALUE("xorshift", xorshift(r + 1, n))
    VALUE("pack_flags", pack_flags(d.i1, d.b3, n))
)
