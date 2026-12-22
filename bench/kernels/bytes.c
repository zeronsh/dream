#include "common.h"

KERNEL size_t count_spaces(const uint8_t *a, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) c += a[i] == ' ' || a[i] == '\n' || a[i] == '\t';
    return c;
}

KERNEL int is_ascii(const uint8_t *a, size_t n) {
    uint8_t x = 0;
    for (size_t i = 0; i < n; i++) x |= a[i];
    return x < 128;
}

KERNEL void to_upper(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[i] >= 'a' && a[i] <= 'z' ? a[i] - 32 : a[i];
}

KERNEL size_t count_words(const uint8_t *a, size_t n) {
    size_t c = 0;
    int inside = 0;
    for (size_t i = 0; i < n; i++) {
        int letter = (a[i] | 32) >= 'a' && (a[i] | 32) <= 'z';
        c += letter && !inside;
        inside = letter;
    }
    return c;
}

KERNEL void hex_encode(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    static const char digits[16] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        b[2 * i] = (uint8_t)digits[a[i] >> 4];
        b[2 * i + 1] = (uint8_t)digits[a[i] & 15];
    }
}

static const char alphabet[64] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

KERNEL size_t base64_encode(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    size_t o = 0;
    for (size_t i = 0; i + 3 <= n; i += 3) {
        uint32_t x = (uint32_t)a[i] << 16 | (uint32_t)a[i + 1] << 8 | a[i + 2];
        b[o] = (uint8_t)alphabet[x >> 18];
        b[o + 1] = (uint8_t)alphabet[x >> 12 & 63];
        b[o + 2] = (uint8_t)alphabet[x >> 6 & 63];
        b[o + 3] = (uint8_t)alphabet[x & 63];
        o += 4;
    }
    return o;
}

KERNEL size_t base64_decode(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    uint8_t value[256];
    for (int i = 0; i < 256; i++) value[i] = 64;
    for (int i = 0; i < 64; i++) value[(uint8_t)alphabet[i]] = (uint8_t)i;
    size_t o = 0;
    for (size_t i = 0; i + 4 <= n; i += 4) {
        uint32_t x = (uint32_t)(value[a[i]] & 63) << 18 | (uint32_t)(value[a[i + 1]] & 63) << 12 | (uint32_t)(value[a[i + 2]] & 63) << 6 | (value[a[i + 3]] & 63);
        b[o] = (uint8_t)(x >> 16);
        b[o + 1] = (uint8_t)(x >> 8);
        b[o + 2] = (uint8_t)x;
        o += 3;
    }
    return o;
}

KERNEL size_t utf8_count(const uint8_t *a, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) c += (a[i] & 0xc0) != 0x80;
    return c;
}

KERNEL int utf8_valid(const uint8_t *a, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t x = a[i];
        size_t extra;
        if (x < 0x80) { i++; continue; }
        if (x >= 0xc2 && x < 0xe0) extra = 1;
        else if (x >= 0xe0 && x < 0xf0) extra = 2;
        else if (x >= 0xf0 && x < 0xf5) extra = 3;
        else return 0;
        if (i + extra >= n) return 0;
        for (size_t k = 1; k <= extra; k++) if ((a[i + k] & 0xc0) != 0x80) return 0;
        i += extra + 1;
    }
    return 1;
}

KERNEL uint64_t parse_numbers(const uint8_t *a, size_t n) {
    uint64_t sum = 0, x = 0;
    for (size_t i = 0; i < n; i++) {
        if (a[i] >= '0' && a[i] <= '9') x = x * 10 + (a[i] - '0');
        else { sum += x; x = 0; }
    }
    return sum + x;
}

KERNEL void reverse_u8(const uint8_t *restrict a, uint8_t *restrict b, size_t n) {
    for (size_t i = 0; i < n; i++) b[i] = a[n - 1 - i];
}

KERNEL void swap_case(uint8_t *a, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t x = a[i];
        if (x >= 'a' && x <= 'z') a[i] = x - 32;
        else if (x >= 'A' && x <= 'Z') a[i] = x + 32;
    }
}

MAIN(
    VALUE("count_spaces", count_spaces(d.text, n))
    VALUE("is_ascii", is_ascii(d.text, n))
    EFFECT("to_upper", to_upper(d.text, d.b3, n))
    VALUE("count_words", count_words(d.text, n))
    EFFECT("hex_encode", hex_encode(d.b1, d.b3, n))
    VALUE("base64_encode", base64_encode(d.b1, d.b3, n))
    VALUE("base64_decode", base64_decode(d.text, d.b3, n))
    VALUE("utf8_count", utf8_count(d.b1, n))
    VALUE("utf8_valid", utf8_valid(d.text, n))
    VALUE("parse_numbers", parse_numbers(d.text, n))
    EFFECT("reverse_u8", reverse_u8(d.b1, d.b3, n))
    EFFECT("swap_case", { memcpy(d.b3, d.text, n); swap_case(d.b3, n); })
)
