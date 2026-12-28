use crate::Hash128;

const START: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];
const ORDER: [[u8; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];
const BLOCK: usize = 128;
const MOST_AT_ONCE: usize = 16;
const DIGEST: u64 = 16;

#[inline(always)]
fn mix(v: &mut [u64; 16], [a, b, c, d]: [usize; 4], x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}
#[inline(always)]
fn round<const R: usize>(v: &mut [u64; 16], m: &[u64; 16]) {
    let of = |i: usize| m[const { ORDER[R] }[i] as usize];
    mix(v, [0, 4, 8, 12], of(0), of(1));
    mix(v, [1, 5, 9, 13], of(2), of(3));
    mix(v, [2, 6, 10, 14], of(4), of(5));
    mix(v, [3, 7, 11, 15], of(6), of(7));
    mix(v, [0, 5, 10, 15], of(8), of(9));
    mix(v, [1, 6, 11, 12], of(10), of(11));
    mix(v, [2, 7, 8, 13], of(12), of(13));
    mix(v, [3, 4, 9, 14], of(14), of(15));
}

fn compress(h: &mut [u64; 8], block: &[u8; BLOCK], count: u64, is_last: bool) {
    let m: [u64; 16] = std::array::from_fn(|i| u64::from_le_bytes(block[i * 8..][..8].try_into().unwrap()));
    let mut v = [0; 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&START);
    v[12] ^= count;
    v[14] ^= if is_last { !0 } else { 0 };
    round::<0>(&mut v, &m);
    round::<1>(&mut v, &m);
    round::<2>(&mut v, &m);
    round::<3>(&mut v, &m);
    round::<4>(&mut v, &m);
    round::<5>(&mut v, &m);
    round::<6>(&mut v, &m);
    round::<7>(&mut v, &m);
    round::<8>(&mut v, &m);
    round::<9>(&mut v, &m);
    round::<0>(&mut v, &m);
    round::<1>(&mut v, &m);
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

#[derive(Clone)]
pub struct StrongHasher {
    state: [u64; 8],
    done: u64,
    filled: usize,
    open: [u8; BLOCK + MOST_AT_ONCE],
}
impl Default for StrongHasher {
    fn default() -> StrongHasher {
        let mut state = START;
        state[0] ^= 0x0101_0000 ^ DIGEST;
        StrongHasher { state, done: 0, filled: 0, open: [0; BLOCK + MOST_AT_ONCE] }
    }
}
impl StrongHasher {
    #[inline]
    fn few<const N: usize>(&mut self, bytes: [u8; N], count: usize) {
        self.open[self.filled..][..N].copy_from_slice(&bytes);
        self.filled += count;
        if self.filled > BLOCK {
            self.next();
        }
    }
    fn next(&mut self) {
        self.done += BLOCK as u64;
        let (block, rest) = self.open.split_first_chunk::<BLOCK>().unwrap();
        compress(&mut self.state, block, self.done, false);
        let rest: [u8; MOST_AT_ONCE] = rest.try_into().unwrap();
        self.open[..MOST_AT_ONCE].copy_from_slice(&rest);
        self.filled -= BLOCK;
    }
    #[inline]
    pub fn u64(&mut self, v: u64) -> &mut Self {
        if v < 0x80 {
            self.few([v as u8], 1);
        } else {
            self.long(v);
        }
        self
    }
    fn long(&mut self, v: u64) {
        let bytes = (64 - v.leading_zeros() as usize).div_ceil(8);
        let all = (v as u128) << 8 | (0x80 | bytes as u128);
        self.few(all.to_le_bytes(), 1 + bytes);
    }
    #[inline]
    pub fn u32(&mut self, v: u32) -> &mut Self {
        self.u64(v as u64)
    }
    #[inline]
    pub fn hash(&mut self, h: Hash128) -> &mut Self {
        self.few((h.0 as u128 | (h.1 as u128) << 64).to_le_bytes(), 16);
        self
    }
    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u64(b.len() as u64);
        self.raw(b);
        self
    }
    fn raw(&mut self, mut b: &[u8]) {
        while !b.is_empty() {
            let (now, later) = b.split_at(b.len().min(BLOCK + MOST_AT_ONCE - self.filled));
            self.open[self.filled..][..now.len()].copy_from_slice(now);
            self.filled += now.len();
            b = later;
            if self.filled > BLOCK {
                self.next();
            }
        }
    }
    pub fn str(&mut self, s: &str) -> &mut Self {
        self.bytes(s.as_bytes())
    }
    pub fn finish(&self) -> Hash128 {
        let mut last = [0; BLOCK];
        last[..self.filled].copy_from_slice(&self.open[..self.filled]);
        let mut state = self.state;
        compress(&mut state, &last, self.done + self.filled as u64, true);
        Hash128(state[0], state[1])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(b: &[u8]) -> String {
        let mut h = StrongHasher::default();
        h.raw(b);
        let h = h.finish();
        [h.0, h.1].iter().flat_map(|w| w.to_le_bytes()).map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn it_is_blake2b_of_16_bytes() {
        let text: Vec<u8> = (0..1000).map(|i| (i * 7 + i / 256) as u8).collect();
        let known = [
            (0, "cae66941d9efbd404e4d88758ea67670"),
            (1, "7025e075d5e2f6cde3cc051a31f07660"),
            (127, "40efb3ed1b6eb973c5f774422adb0230"),
            (128, "06e5bcee475a6bf6d9b8a07c6f4ae80a"),
            (129, "2ec7e7bf8a8265ffd68aadd70ecd2b7e"),
            (143, "b66e45c173cc7bfd231b5265d1f1d670"),
            (144, "1bc930ff81240bf27b0d416f7f7eb4ae"),
            (145, "51ff32c820d806acfddb44e096e313aa"),
            (256, "dbb08d79105462394550aa4d4e10133f"),
            (257, "85ffa7164e9200d4dddc7b7947e06eac"),
            (1000, "b5dd3e85ff93149ae3688ac5d41f0886"),
        ];
        for (n, is) in known {
            assert_eq!(of(&text[..n]), is, "{n} bytes");
        }
    }
}
