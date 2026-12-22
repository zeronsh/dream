#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <immintrin.h>

static uint64_t rook_mask[64], bishop_mask[64], knight[64], king[64];
static uint32_t rook_at[64], bishop_at[64];
static uint64_t attacks[107648];

static uint64_t slide(int sq, uint64_t blocked, const int (*dirs)[2], int inner) {
    uint64_t out = 0;
    for (int d = 0; d < 4; d++) {
        int f = sq & 7, r = sq >> 3;
        for (;;) {
            f += dirs[d][0]; r += dirs[d][1];
            if (f < 0 || f > 7 || r < 0 || r > 7) break;
            if (inner && (f + dirs[d][0] < 0 || f + dirs[d][0] > 7 || r + dirs[d][1] < 0 || r + dirs[d][1] > 7)) break;
            out |= 1ull << (r * 8 + f);
            if (blocked >> (r * 8 + f) & 1) break;
        }
    }
    return out;
}
static const int straight[4][2] = {{1,0},{-1,0},{0,1},{0,-1}}, diagonal[4][2] = {{1,1},{-1,1},{1,-1},{-1,-1}};
static uint64_t steps(int sq, const int (*by)[2]) {
    uint64_t out = 0;
    for (int d = 0; d < 8; d++) {
        int f = (sq & 7) + by[d][0], r = (sq >> 3) + by[d][1];
        if (f >= 0 && f < 8 && r >= 0 && r < 8) out |= 1ull << (r * 8 + f);
    }
    return out;
}
static inline uint64_t rook(int sq, uint64_t all) { return attacks[rook_at[sq] + _pext_u64(all, rook_mask[sq])]; }
static inline uint64_t bishop(int sq, uint64_t all) { return attacks[bishop_at[sq] + _pext_u64(all, bishop_mask[sq])]; }

int main(int argc, char **argv) {
    uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 10000000;
    static const int leaps[8][2] = {{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}}, near[8][2] = {{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}};
    uint32_t next = 0;
    for (int sq = 0; sq < 64; sq++) {
        knight[sq] = steps(sq, leaps); king[sq] = steps(sq, near);
        for (int kind = 0; kind < 2; kind++) {
            const int (*dirs)[2] = kind ? diagonal : straight;
            uint64_t mask = slide(sq, 0, dirs, 1);
            uint32_t count = 1u << __builtin_popcountll(mask);
            (kind ? bishop_mask : rook_mask)[sq] = mask;
            (kind ? bishop_at : rook_at)[sq] = next;
            for (uint32_t i = 0; i < count; i++) attacks[next + i] = slide(sq, _pdep_u64(i, mask), dirs, 0);
            next += count;
        }
    }
    uint64_t s = 77, moves = 0, mix = 0;
    for (uint64_t i = 0; i < n; i++) {
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint64_t a = s;
        s = s * 6364136223846793005ull + 1442695040888963407ull;
        uint64_t b = s, all = a & b, own = all & (a << 21 | b >> 43), seen = 0;
        int turn = 0;
        for (uint64_t left = own; left; left &= left - 1) {
            int sq = __builtin_ctzll(left);
            uint64_t to;
            switch (turn++ & 3) {
            case 0: to = knight[sq]; break;
            case 1: to = rook(sq, all); break;
            case 2: to = bishop(sq, all); break;
            default: to = king[sq]; break;
            }
            to &= ~own;
            moves += __builtin_popcountll(to);
            seen |= to;
        }
        mix = (mix << 7 | mix >> 57) ^ seen;
    }
    printf("%lu %lu\n", moves, mix);
}
