#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__aarch64__)
#include <arm_acle.h>
#include <arm_neon.h>
#endif

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static u64 state;
static u64 next(void) {
    state = state * 6364136223846793005u + 1442695040888963407u;
    return state ^ state >> 29;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}
static const char *asked = "";
static u64 sum;
#define ROW(name, unit, amount, work)                                                         \
    if (strstr(name, asked)) {                                                                \
        double best = 1e300, total = 0;                                                       \
        for (int run = 0; run < 7 || total < 6e7; run++) {                                    \
            u64 turns = 1;                                                                    \
            double spent;                                                                     \
            for (;;) {                                                                        \
                double start = now();                                                         \
                for (u64 turn = 0; turn < turns; turn++) sum = sum * 31 + (u64)(work);        \
                if ((spent = now() - start) > 2e5) break;                                     \
                turns *= 2;                                                                   \
            }                                                                                 \
            if (spent / turns < best) best = spent / turns;                                   \
            total += spent;                                                                   \
        }                                                                                     \
        double value = !strcmp(unit, "GB/s") ? (amount) / best : best / (amount);             \
        printf("%-16s %12.3f %-5s %d\n", name, value, unit, (int)(sum % 10));                 \
    }

static size_t letters(char *to, size_t n) {
    static const char *words[] = {"the", "of", "connection", "request", "server", "a", "timeout", "after",
                                  "and", "error", "value", "in", "warning", "retry", "is", "session"};
    state = 3;
    size_t len = 0;
    while (len < n) {
        const char *w = words[next() >> 7 & 15];
        memcpy(to + len, w, strlen(w));
        len += strlen(w);
        to[len++] = (next() >> 9 & 7) == 0 ? '\n' : ' ';
    }
    return len;
}
static size_t mixture(char *to, size_t n) {
    static const char *words[] = {"the ", "größe ", "и так ", "日本語 ", "value ", "émoji 🙂 ", "naïve ", "αβγ "};
    state = 5;
    size_t len = 0;
    while (len < n) {
        const char *w = words[next() >> 7 & 7];
        memcpy(to + len, w, strlen(w));
        len += strlen(w);
    }
    return len;
}

static const char LETTERS[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
static const char DIGITS[] = "0123456789abcdef";
static u8 VALUES[256];

static size_t find_byte(const u8 *p, size_t n, u8 b) {
    const u8 *q = memchr(p, b, n);
    return q ? (size_t)(q - p) : 0;
}
static size_t find_text(const u8 *p, size_t n, const char *t) {
    const u8 *q = memmem(p, n, t, strlen(t));
    return q ? (size_t)(q - p) : 0;
}
static size_t count_text(const u8 *p, size_t n, const char *t) {
    size_t k = strlen(t), c = 0;
    const u8 *end = p + n;
    while ((p = memmem(p, end - p, t, k))) c++, p += k;
    return c;
}
static u32 sum_u32(const u32 *x, size_t n) {
    u32 s = 0;
    for (size_t i = 0; i < n; i++) s += x[i];
    return s;
}
static double max_f64(const double *x, size_t n) {
    double m = 0;
    size_t i = 0;
#if defined(__aarch64__)
    float64x2_t a = vdupq_n_f64(0), b = a, c = a, d = a;
    for (; i + 8 <= n; i += 8) {
        a = vmaxnmq_f64(a, vld1q_f64(x + i)), b = vmaxnmq_f64(b, vld1q_f64(x + i + 2));
        c = vmaxnmq_f64(c, vld1q_f64(x + i + 4)), d = vmaxnmq_f64(d, vld1q_f64(x + i + 6));
    }
    m = vmaxnmvq_f64(vmaxnmq_f64(vmaxnmq_f64(a, b), vmaxnmq_f64(c, d)));
#endif
    for (; i < n; i++) m = x[i] > m ? x[i] : m;
    return m;
}
static double matrix(double *restrict c, const double *restrict a, const double *restrict b, int side) {
    memset(c, 0, side * side * 8);
    for (int i = 0; i < side; i++)
        for (int k = 0; k < side; k++)
            for (int j = 0; j < side; j++) c[i * side + j] += a[i * side + k] * b[k * side + j];
    return c[side];
}
static int by_value(const void *a, const void *b) {
    u64 x = *(const u64 *)a, y = *(const u64 *)b;
    return x < y ? -1 : x > y;
}

#if defined(__aarch64__)
static size_t count_byte(const u8 *p, size_t n, u8 b) {
    size_t c = 0, i = 0;
    uint8x16_t w = vdupq_n_u8(b);
    while (i + 64 <= n) {
        uint8x16_t s = vdupq_n_u8(0), t = s;
        for (int k = 0; k < 127 && i + 64 <= n; k++, i += 64) {
            uint8x16x4_t v = vld1q_u8_x4(p + i);
            s = vsubq_u8(vsubq_u8(s, vceqq_u8(v.val[0], w)), vceqq_u8(v.val[1], w));
            t = vsubq_u8(vsubq_u8(t, vceqq_u8(v.val[2], w)), vceqq_u8(v.val[3], w));
        }
        c += vaddlvq_u8(s) + vaddlvq_u8(t);
    }
    for (; i < n; i++) c += p[i] == b;
    return c;
}
static size_t chars(const u8 *p, size_t n) {
    size_t c = 0, i = 0;
    int8x16_t w = vdupq_n_s8(-65);
    while (i + 64 <= n) {
        uint8x16_t s = vdupq_n_u8(0), t = s;
        for (int k = 0; k < 127 && i + 64 <= n; k++, i += 64) {
            int8x16x4_t v = vld1q_s8_x4((const int8_t *)p + i);
            s = vsubq_u8(vsubq_u8(s, vcgtq_s8(v.val[0], w)), vcgtq_s8(v.val[1], w));
            t = vsubq_u8(vsubq_u8(t, vcgtq_s8(v.val[2], w)), vcgtq_s8(v.val[3], w));
        }
        c += vaddlvq_u8(s) + vaddlvq_u8(t);
    }
    for (; i < n; i++) c += (int8_t)p[i] > -65;
    return c;
}
static void to_hex(const u8 *p, size_t n, u8 *o) {
    uint8x16_t t = vld1q_u8((const u8 *)DIGITS);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        uint8x16_t v = vld1q_u8(p + i);
        uint8x16x2_t r = {{vqtbl1q_u8(t, vshrq_n_u8(v, 4)), vqtbl1q_u8(t, vandq_u8(v, vdupq_n_u8(15)))}};
        vst2q_u8(o + 2 * i, r);
    }
    for (; i < n; i++) o[2 * i] = DIGITS[p[i] >> 4], o[2 * i + 1] = DIGITS[p[i] & 15];
}
static int from_hex(const u8 *p, size_t n, u8 *o) {
    uint8x16_t bad = vdupq_n_u8(0);
    for (size_t i = 0; i + 32 <= n; i += 32) {
        uint8x16x2_t v = vld2q_u8(p + i);
        for (int k = 0; k < 2; k++) {
            uint8x16_t d = vsubq_u8(v.val[k], vdupq_n_u8('0'));
            uint8x16_t l = vsubq_u8(vorrq_u8(v.val[k], vdupq_n_u8(32)), vdupq_n_u8('a'));
            uint8x16_t is = vcltq_u8(d, vdupq_n_u8(10));
            bad = vorrq_u8(bad, vbicq_u8(vcgeq_u8(l, vdupq_n_u8(6)), is));
            v.val[k] = vbslq_u8(is, d, vaddq_u8(l, vdupq_n_u8(10)));
        }
        vst1q_u8(o + i / 2, vsliq_n_u8(v.val[1], v.val[0], 4));
    }
    return vmaxvq_u8(bad) == 0;
}
static void to_base64(const u8 *p, size_t n, u8 *o) {
    uint8x16x4_t t = vld1q_u8_x4((const u8 *)LETTERS);
    uint8x16_t m = vdupq_n_u8(63);
    for (size_t i = 0; i + 48 <= n; i += 48, o += 64) {
        uint8x16x3_t v = vld3q_u8(p + i);
        uint8x16x4_t r;
        r.val[0] = vqtbl4q_u8(t, vshrq_n_u8(v.val[0], 2));
        r.val[1] = vqtbl4q_u8(t, vandq_u8(vsliq_n_u8(vshrq_n_u8(v.val[1], 4), v.val[0], 4), m));
        r.val[2] = vqtbl4q_u8(t, vandq_u8(vsliq_n_u8(vshrq_n_u8(v.val[2], 6), v.val[1], 2), m));
        r.val[3] = vqtbl4q_u8(t, vandq_u8(v.val[2], m));
        vst4q_u8(o, r);
    }
}
static int from_base64(const u8 *p, size_t n, u8 *o) {
    uint8x16x4_t a = vld1q_u8_x4(VALUES), b = vld1q_u8_x4(VALUES + 64);
    uint8x16_t bad = vdupq_n_u8(0);
    for (size_t i = 0; i + 64 <= n; i += 64, o += 48) {
        uint8x16x4_t v = vld4q_u8(p + i);
        for (int k = 0; k < 4; k++) {
            uint8x16_t x = v.val[k];
            v.val[k] = vqtbx4q_u8(vqtbl4q_u8(a, x), b, veorq_u8(x, vdupq_n_u8(64)));
            bad = vorrq_u8(bad, vorrq_u8(v.val[k], x));
        }
        uint8x16x3_t r = {{vorrq_u8(vshlq_n_u8(v.val[0], 2), vshrq_n_u8(v.val[1], 4)),
                           vorrq_u8(vshlq_n_u8(v.val[1], 4), vshrq_n_u8(v.val[2], 2)),
                           vorrq_u8(vshlq_n_u8(v.val[2], 6), v.val[3])}};
        vst3q_u8(o, r);
    }
    return vmaxvq_u8(bad) < 128;
}
static int is_utf8(const u8 *p, size_t n) {
    static const u8 first_high[16] = {2, 2, 2, 2, 2, 2, 2, 2, 0x80, 0x80, 0x80, 0x80, 0x21, 1, 0x15, 0x49};
    static const u8 first_low[16] = {0xe7, 0xa3, 0x83, 0x83, 0x8b, 0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xdb, 0xcb, 0xcb};
    static const u8 second_high[16] = {1, 1, 1, 1, 1, 1, 1, 1, 0xe6, 0xae, 0xba, 0xba, 1, 1, 1, 1};
    uint8x16_t fh = vld1q_u8(first_high), fl = vld1q_u8(first_low), sh = vld1q_u8(second_high);
    uint8x16_t bad = vdupq_n_u8(0), before = bad, nibble = vdupq_n_u8(15);
    for (size_t i = 0; i + 64 <= n; i += 64) {
        uint8x16x4_t v = vld1q_u8_x4(p + i);
        uint8x16_t any = vorrq_u8(vorrq_u8(v.val[0], v.val[1]), vorrq_u8(v.val[2], v.val[3]));
        if (vmaxvq_u8(vorrq_u8(any, vextq_u8(before, before, 13))) < 128) {
            before = v.val[3];
            continue;
        }
        for (int k = 0; k < 4; k++) {
            uint8x16_t x = v.val[k], one = vextq_u8(before, x, 15);
            uint8x16_t special = vandq_u8(vandq_u8(vqtbl1q_u8(fh, vshrq_n_u8(one, 4)), vqtbl1q_u8(fl, vandq_u8(one, nibble))), vqtbl1q_u8(sh, vshrq_n_u8(x, 4)));
            uint8x16_t third = vqsubq_u8(vextq_u8(before, x, 14), vdupq_n_u8(0xe0 - 0x80));
            uint8x16_t fourth = vqsubq_u8(vextq_u8(before, x, 13), vdupq_n_u8(0xf0 - 0x80));
            bad = vorrq_u8(bad, veorq_u8(vandq_u8(vorrq_u8(third, fourth), vdupq_n_u8(128)), special));
            before = x;
        }
    }
    return vmaxvq_u8(bad) == 0;
}
static u32 crc32_of(const u8 *p, size_t n) {
    u32 c = ~0u;
    poly64x2_t by = {0x154442bd4, 0x1c6e41596}, last = {0x1751997d0, 0x0ccaa009e};
    uint8x16x4_t x = vld1q_u8_x4(p);
    x.val[0] = veorq_u8(x.val[0], vreinterpretq_u8_u64((uint64x2_t){c, 0}));
#define FOLD(a, k, b) veor3(vreinterpretq_u8_p128(vmull_p64(vgetq_lane_p64(vreinterpretq_p64_u8(a), 0), vgetq_lane_p64(k, 0))), vreinterpretq_u8_p128(vmull_high_p64(vreinterpretq_p64_u8(a), k)), b)
#define veor3(a, b, c) veorq_u8(veorq_u8(a, b), c)
    size_t i = 64;
    for (; i + 64 <= n; i += 64) {
        uint8x16x4_t y = vld1q_u8_x4(p + i);
        for (int k = 0; k < 4; k++) x.val[k] = FOLD(x.val[k], by, y.val[k]);
    }
    for (int k = 1; k < 4; k++) x.val[0] = FOLD(x.val[0], last, x.val[k]);
    c = __crc32d(__crc32d(0, vgetq_lane_u64(vreinterpretq_u64_u8(x.val[0]), 0)), vgetq_lane_u64(vreinterpretq_u64_u8(x.val[0]), 1));
    for (; i + 8 <= n; i += 8) {
        u64 w;
        memcpy(&w, p + i, 8);
        c = __crc32d(c, w);
    }
    for (; i < n; i++) c = __crc32b(c, p[i]);
    return ~c;
}
static u32 adler32(const u8 *p, size_t n) {
    static const u8 weights[32] = {32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1};
    u32 a = 1, b = 0;
    size_t i = 0;
    while (i + 32 <= n) {
        size_t m = (n - i) / 32 < 173 ? (n - i) / 32 : 173;
        uint32x4_t s = {a, 0, 0, 0}, t = vdupq_n_u32(0);
        uint16x8_t c[4] = {vdupq_n_u16(0), vdupq_n_u16(0), vdupq_n_u16(0), vdupq_n_u16(0)};
        for (size_t k = 0; k < m; k++, i += 32) {
            uint8x16_t v = vld1q_u8(p + i), w = vld1q_u8(p + i + 16);
            t = vaddq_u32(t, s);
            s = vpadalq_u16(s, vpadalq_u8(vpaddlq_u8(v), w));
            c[0] = vaddw_u8(c[0], vget_low_u8(v)), c[1] = vaddw_high_u8(c[1], v);
            c[2] = vaddw_u8(c[2], vget_low_u8(w)), c[3] = vaddw_high_u8(c[3], w);
        }
        t = vshlq_n_u32(t, 5);
        for (int k = 0; k < 4; k++) {
            uint16x8_t w = vmovl_u8(vld1_u8(weights + 8 * k));
            t = vmlal_high_u16(vmlal_u16(t, vget_low_u16(c[k]), vget_low_u16(w)), c[k], w);
        }
        a = vaddvq_u32(s) % 65521, b = (b + (u64)vaddvq_u32(t)) % 65521;
    }
    for (; i < n; i++) a += p[i], b += a;
    return b % 65521 << 16 | a % 65521;
}
static u32 crc32c_of(const u8 *p, size_t n) {
    u32 c = ~0u;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        u64 w;
        memcpy(&w, p + i, 8);
        c = __crc32cd(c, w);
    }
    for (; i < n; i++) c = __crc32cb(c, p[i]);
    return ~c;
}
#else
static size_t count_byte(const u8 *p, size_t n, u8 b) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) c += p[i] == b;
    return c;
}
static size_t chars(const u8 *p, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) c += (int8_t)p[i] > -65;
    return c;
}
static void to_hex(const u8 *p, size_t n, u8 *o) {
    for (size_t i = 0; i < n; i++) o[2 * i] = DIGITS[p[i] >> 4], o[2 * i + 1] = DIGITS[p[i] & 15];
}
static int from_hex(const u8 *p, size_t n, u8 *o) {
    u8 bad = 0;
    for (size_t i = 0; i < n / 2; i++) {
        u8 r = 0;
        for (int k = 0; k < 2; k++) {
            u8 x = p[2 * i + k], d = x - '0', l = (x | 32) - 'a';
            bad |= d > 9 && l > 5;
            r = r << 4 | (d < 10 ? d : l + 10);
        }
        o[i] = r;
    }
    return !bad;
}
static void to_base64(const u8 *p, size_t n, u8 *o) {
    for (size_t i = 0; i + 3 <= n; i += 3, o += 4) {
        u32 x = p[i] << 16 | p[i + 1] << 8 | p[i + 2];
        for (int k = 0; k < 4; k++) o[k] = LETTERS[x >> (18 - 6 * k) & 63];
    }
}
static int from_base64(const u8 *p, size_t n, u8 *o) {
    u8 bad = 0;
    for (size_t i = 0; i + 4 <= n; i += 4, o += 3) {
        u8 a = VALUES[p[i]], b = VALUES[p[i + 1]], c = VALUES[p[i + 2]], d = VALUES[p[i + 3]];
        bad |= a | b | c | d;
        o[0] = a << 2 | b >> 4, o[1] = b << 4 | c >> 2, o[2] = c << 6 | d;
    }
    return bad < 128;
}
static u32 adler32(const u8 *p, size_t n) {
    u32 a = 1, b = 0;
    for (size_t i = 0; i < n;) {
        for (size_t end = i + 5552 < n ? i + 5552 : n; i < end; i++) a += p[i], b += a;
        a %= 65521, b %= 65521;
    }
    return b << 16 | a;
}
#endif

int main(int count, char **args) {
    asked = count > 1 ? args[1] : "";
    size_t n = 1 << 20;
    u8 *data = malloc(n + 64), *text = malloc(n + 64), *mixed = malloc(n + 64), *out = malloc(3 * n), *hex = malloc(2 * n + 64), *coded = malloc(2 * n);
    state = 1;
    for (size_t i = 0; i < n; i++) data[i] = next() >> 33;
    size_t len = letters((char *)text, n), many = mixture((char *)mixed, n), k = n / 48 * 48;
    memset(VALUES, 128, 256);
    for (int i = 0; i < 64; i++) VALUES[(u8)LETTERS[i]] = i;
    to_hex(data, n, hex);
    to_base64(data, k, coded);
#if defined(__aarch64__)
    ROW("crc32", "GB/s", n, crc32_of(data + (turn & 1), n - (turn & 1)));
    ROW("crc32c", "GB/s", n, crc32c_of(data + (turn & 1), n - (turn & 1)));
    ROW("utf8_ascii", "GB/s", len, is_utf8(text + (turn & 1), len - (turn & 1)));
    ROW("utf8_mixed", "GB/s", many, is_utf8(mixed + (turn & 1), many - (turn & 1)));
#endif
    ROW("adler32", "GB/s", n, adler32(data + (turn & 1), n - (turn & 1)));
    ROW("to_hex", "GB/s", n, (to_hex(data + (turn & 1), n - (turn & 1), out), out[turn & 63]));
    ROW("from_hex", "GB/s", 2 * n, from_hex(hex + 2 * (turn & 1), 2 * n - 64, out) + out[turn & 63]);
    ROW("to_base64", "GB/s", k, (to_base64(data + (turn & 1), k - 48, out), out[turn & 63]));
    ROW("from_base64", "GB/s", k / 3 * 4, from_base64(coded + 4 * (turn & 1), k / 3 * 4 - 64, out) + out[turn & 63]);
    ROW("chars", "GB/s", many, chars(mixed + (turn & 1), many - (turn & 1)));
    ROW("find_byte", "GB/s", len, find_byte(text + (turn & 1), len - (turn & 1), '#'));
    ROW("count_byte", "GB/s", len, count_byte(text + (turn & 1), len - (turn & 1), '\n'));
    ROW("find_text", "GB/s", len, find_text(text + (turn & 1), len - (turn & 1), "connection refused"));
    ROW("count_text", "GB/s", len, count_text(text + (turn & 1), len - (turn & 1), "session"));
    size_t m = n / 8;
    u64 *words = malloc(n), *all = malloc(n);
    u32 *halves = malloc(n);
    double *reals = malloc(n), product[64 * 64];
    state = 1;
    for (size_t i = 0; i < m; i++) words[i] = next();
    for (size_t i = 0; i < m; i++) halves[i] = next() >> 32;
    for (size_t i = 0; i < m; i++) reals[i] = (words[i] >> 40) / 1e3;
    ROW("sort_u64", "ns", m, (memcpy(all, words, n), qsort(all, m, 8, by_value), all[m / 2]));
    ROW("sum_u32", "GB/s", m * 4, sum_u32(halves + (turn & 1), m - (turn & 1)));
    ROW("max_f64", "GB/s", m * 8, max_f64(reals + (turn & 1), m - (turn & 1)));
    ROW("matrix", "ns", 64 * 64 * 64, matrix(product, reals, reals + 64, 64));
    return 0;
}
