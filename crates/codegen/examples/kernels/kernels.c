#include <stdint.h>
#include <stddef.h>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;
typedef int32_t i32;

i64 dot_i32(const i32 *restrict a, const i32 *restrict b, i64 n) {
    i64 s = 0;
    for (i64 i = 0; i < n; i++) s += (i64)a[i] * b[i];
    return s;
}
double dot_f64(const double *restrict a, const double *restrict b, i64 n) {
    double s = 0;
    for (i64 i = 0; i < n; i++) s += a[i] * b[i];
    return s;
}
void saxpy(float *restrict y, const float *restrict x, i64 n, float a) {
    for (i64 i = 0; i < n; i++) y[i] = a * x[i] + y[i];
}
void prefix_sum(i64 *restrict out, const i64 *restrict in, i64 n) {
    i64 s = 0;
    for (i64 i = 0; i < n; i++) { s += in[i]; out[i] = s; }
}
i64 find_byte(const u8 *p, i64 n, u8 c) {
    for (i64 i = 0; i < n; i++) if (p[i] == c) return i;
    return n;
}
i64 count_lines(const u8 *p, i64 n) {
    i64 k = 0;
    for (i64 i = 0; i < n; i++) k += p[i] == '\n';
    return k;
}
u64 fnv1a(const u8 *p, i64 n) {
    u64 h = 0xcbf29ce484222325;
    for (i64 i = 0; i < n; i++) { h ^= p[i]; h *= 0x100000001b3; }
    return h;
}
static inline u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }
u64 xxhash(const u64 *p, i64 n) {
    const u64 p1 = 0x9E3779B185EBCA87, p2 = 0xC2B2AE3D27D4EB4F;
    u64 a = p1 + p2, b = p2, c = 0, d = -p1;
    for (i64 i = 0; i + 4 <= n; i += 4) {
        a = rotl(a + p[i] * p2, 31) * p1;
        b = rotl(b + p[i + 1] * p2, 31) * p1;
        c = rotl(c + p[i + 2] * p2, 31) * p1;
        d = rotl(d + p[i + 3] * p2, 31) * p1;
    }
    return rotl(a, 1) + rotl(b, 7) + rotl(c, 12) + rotl(d, 18);
}
typedef struct { double x, y, z, vx, vy, vz, m; } Body;
void nbody(Body *b, i64 n, i64 steps) {
    for (i64 s = 0; s < steps; s++) {
        for (i64 i = 0; i < n; i++) {
            for (i64 j = i + 1; j < n; j++) {
                double dx = b[i].x - b[j].x, dy = b[i].y - b[j].y, dz = b[i].z - b[j].z;
                double d2 = dx * dx + dy * dy + dz * dz;
                double mag = 0.01 / (d2 * __builtin_sqrt(d2));
                b[i].vx -= dx * b[j].m * mag; b[i].vy -= dy * b[j].m * mag; b[i].vz -= dz * b[j].m * mag;
                b[j].vx += dx * b[i].m * mag; b[j].vy += dy * b[i].m * mag; b[j].vz += dz * b[i].m * mag;
            }
        }
        for (i64 i = 0; i < n; i++) { b[i].x += 0.01 * b[i].vx; b[i].y += 0.01 * b[i].vy; b[i].z += 0.01 * b[i].vz; }
    }
}
i64 mandelbrot(i64 w, i64 h, i64 limit) {
    i64 total = 0;
    for (i64 py = 0; py < h; py++)
        for (i64 px = 0; px < w; px++) {
            double cr = 3.0 * px / w - 2.0, ci = 2.0 * py / h - 1.0, x = 0, y = 0;
            i64 k = 0;
            while (k < limit) {
                double xx = x * x, yy = y * y;
                if (xx + yy > 4.0) break;
                y = 2 * x * y + ci;
                x = xx - yy + cr;
                k++;
            }
            total += k;
        }
    return total;
}
void insertion_sort(i64 *a, i64 n) {
    for (i64 i = 1; i < n; i++) {
        i64 v = a[i], j = i;
        while (j > 0 && a[j - 1] > v) { a[j] = a[j - 1]; j--; }
        a[j] = v;
    }
}
i64 partition(i64 *a, i64 n, i64 pivot) {
    i64 k = 0;
    for (i64 i = 0; i < n; i++) {
        i64 v = a[i];
        a[i] = a[k];
        a[k] = v;
        k += v < pivot;
    }
    return k;
}
void heap_sort(i64 *a, i64 n) {
    for (i64 s = n / 2, e = n; e > 1;) {
        i64 v, r;
        if (s > 0) { r = --s; v = a[r]; } else { e--; v = a[e]; a[e] = a[0]; r = 0; }
        for (;;) {
            i64 c = 2 * r + 1;
            if (c >= e) break;
            if (c + 1 < e && a[c] < a[c + 1]) c++;
            if (v >= a[c]) break;
            a[r] = a[c];
            r = c;
        }
        a[r] = v;
    }
}
void matmul(double *restrict c, const double *restrict a, const double *restrict b, i64 n) {
    for (i64 i = 0; i < n; i++)
        for (i64 k = 0; k < n; k++) {
            double x = a[i * n + k];
            for (i64 j = 0; j < n; j++) c[i * n + j] += x * b[k * n + j];
        }
}
i64 binary_search(const i64 *a, i64 n, const i64 *q, i64 m) {
    i64 total = 0;
    for (i64 i = 0; i < m; i++) {
        i64 lo = 0, hi = n, x = q[i];
        while (lo < hi) {
            i64 mid = (u64)(lo + hi) >> 1;
            if (a[mid] < x) lo = mid + 1; else hi = mid;
        }
        total += lo;
    }
    return total;
}
i64 collatz(i64 n) {
    i64 best = 0;
    for (i64 i = 1; i < n; i++) {
        u64 x = i;
        i64 k = 0;
        while (x != 1) { x = x & 1 ? 3 * x + 1 : x >> 1; k++; }
        if (k > best) best = k;
    }
    return best;
}
u64 gcd_sum(const u64 *a, i64 n) {
    u64 s = 0;
    for (i64 i = 0; i + 1 < n; i++) {
        u64 x = a[i], y = a[i + 1];
        while (y) { u64 t = x % y; x = y; y = t; }
        s += x;
    }
    return s;
}
__attribute__((noinline)) i64 fib(i64 n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
u32 crc32(const u32 *table, const u8 *p, i64 n) {
    u32 c = ~0u;
    for (i64 i = 0; i < n; i++) c = table[(c ^ p[i]) & 255] ^ c >> 8;
    return ~c;
}
#define QR(a, b, c, d) a += b; d ^= a; d = d << 16 | d >> 16; c += d; b ^= c; b = b << 12 | b >> 20; a += b; d ^= a; d = d << 8 | d >> 24; c += d; b ^= c; b = b << 7 | b >> 25;
void chacha(u32 *restrict out, const u32 *restrict in, i64 blocks) {
    for (i64 k = 0; k < blocks; k++, out += 16) {
        u32 a = in[0], b = in[1], c = in[2], d = in[3], e = in[4], f = in[5], g = in[6], h = in[7];
        u32 i = in[8], j = in[9], l = in[10], m = in[11], n = in[12] + (u32)k, o = in[13], p = in[14], q = in[15];
        for (int r = 0; r < 10; r++) {
            QR(a, e, i, n) QR(b, f, j, o) QR(c, g, l, p) QR(d, h, m, q)
            QR(a, f, l, q) QR(b, g, m, n) QR(c, h, i, o) QR(d, e, j, p)
        }
        out[0] = a + in[0]; out[1] = b + in[1]; out[2] = c + in[2]; out[3] = d + in[3];
        out[4] = e + in[4]; out[5] = f + in[5]; out[6] = g + in[6]; out[7] = h + in[7];
        out[8] = i + in[8]; out[9] = j + in[9]; out[10] = l + in[10]; out[11] = m + in[11];
        out[12] = n + in[12] + (u32)k; out[13] = o + in[13]; out[14] = p + in[14]; out[15] = q + in[15];
    }
}
static u32 S0(u32 x) { return (x >> 7 | x << 25) ^ (x >> 18 | x << 14) ^ x >> 3; }
static u32 S1(u32 x) { return (x >> 17 | x << 15) ^ (x >> 19 | x << 13) ^ x >> 10; }
static u32 E0(u32 x) { return (x >> 2 | x << 30) ^ (x >> 13 | x << 19) ^ (x >> 22 | x << 10); }
static u32 E1(u32 x) { return (x >> 6 | x << 26) ^ (x >> 11 | x << 21) ^ (x >> 25 | x << 7); }
void sha256(u32 *restrict s, const u32 *restrict p, const u32 *restrict k, i64 blocks) {
    for (; blocks > 0; blocks--, p += 16) {
        u32 w[64];
        for (int i = 0; i < 16; i++) w[i] = __builtin_bswap32(p[i]);
        for (int i = 16; i < 64; i++) w[i] = w[i - 16] + S0(w[i - 15]) + w[i - 7] + S1(w[i - 2]);
        u32 a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
        for (int i = 0; i < 64; i++) {
            u32 t1 = h + E1(e) + ((e & f) ^ (~e & g)) + k[i] + w[i];
            u32 t2 = E0(a) + ((a & b) ^ (a & c) ^ (b & c));
            h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
        }
        s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
    }
}
i64 utf8_length(const u8 *p, i64 n) {
    i64 k = 0;
    for (i64 i = 0; i < n; ) {
        u8 c = p[i];
        i += c < 0x80 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4;
        k++;
    }
    return k;
}
i64 interpret(const u8 *code, i64 *stack, i64 n) {
    i64 *sp = stack, acc = n, steps = 0;
    const u8 *pc = code;
    for (;;) {
        steps++;
        switch (*pc++) {
        case 0: *sp++ = acc; break;
        case 1: acc = *--sp; break;
        case 2: acc += *pc++; break;
        case 3: acc -= *pc++; break;
        case 4: acc *= 3; break;
        case 5: acc ^= acc >> 7; break;
        case 6: { i64 t = sp[-1]; sp[-1] = acc; acc = t; break; }
        case 7: { i64 t = sp[-1] - 1; sp[-1] = t; if (t) pc = code + 2; break; }
        default: return acc + steps;
        }
    }
}
i64 hash_lookup(const u64 *keys, const u64 *values, u64 mask, const u64 *q, i64 n) {
    u64 s = 0;
    for (i64 i = 0; i < n; i++) {
        u64 k = q[i], h = (k * 0x9E3779B97F4A7C15) >> 32 & mask;
        while (keys[h] && keys[h] != k) h = (h + 1) & mask;
        if (keys[h]) s += values[h];
    }
    return s;
}
i64 list_sum(const i64 *next, const i64 *value, i64 at) {
    i64 s = 0;
    while (at >= 0) { s += value[at]; at = next[at]; }
    return s;
}
i64 levenshtein(const u8 *restrict a, i64 n, const u8 *restrict b, i64 m, i32 *restrict row) {
    for (i64 j = 0; j <= m; j++) row[j] = j;
    for (i64 i = 1; i <= n; i++) {
        i32 diag = row[0], left = i;
        row[0] = i;
        for (i64 j = 1; j <= m; j++) {
            i32 up = row[j], x = diag + (a[i - 1] != b[j - 1]);
            if (up + 1 < x) x = up + 1;
            if (left + 1 < x) x = left + 1;
            diag = up; left = x; row[j] = x;
        }
    }
    return row[m];
}
u64 sieve(u8 *flags, i64 n) {
    for (i64 i = 0; i < n; i++) flags[i] = 1;
    u64 k = 0;
    for (i64 i = 2; i < n; i++) if (flags[i]) { k++; for (i64 j = i * i; j < n; j += i) flags[j] = 0; }
    return k;
}
void blur(float *restrict out, const float *restrict in, i64 w, i64 h) {
    for (i64 y = 1; y < h - 1; y++)
        for (i64 x = 1; x < w - 1; x++) {
            const float *p = in + y * w + x;
            out[y * w + x] = (p[-w - 1] + 2 * p[-w] + p[-w + 1] + 2 * p[-1] + 4 * p[0] + 2 * p[1] + p[w - 1] + 2 * p[w] + p[w + 1]) * 0.0625f;
        }
}
i64 json_tokens(const u8 *p, i64 n) {
    i64 k = 0, i = 0;
    while (i < n) {
        u8 c = p[i];
        if (c == ' ' || c == '\n' || c == '\t' || c == '\r' || c == ',' || c == ':') { i++; continue; }
        k++;
        if (c == '"') { i++; while (i < n && p[i] != '"') i += p[i] == '\\' ? 2 : 1; i++; }
        else if (c >= '0' && c <= '9' || c == '-') { while (i < n && (p[i] >= '0' && p[i] <= '9' || p[i] == '-' || p[i] == '.')) i++; }
        else i++;
    }
    return k;
}
