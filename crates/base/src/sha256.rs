pub type Digest = [u8; 32];

const FIRST: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
    0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

pub fn sha256(data: &[u8]) -> Digest {
    let mut state = FIRST;
    let (blocks, rest) = data.as_chunks::<64>();
    compress(&mut state, blocks);
    let mut end = [[0u8; 64]; 2];
    end.as_flattened_mut()[..rest.len()].copy_from_slice(rest);
    end.as_flattened_mut()[rest.len()] = 0x80;
    let used = if rest.len() < 56 { 1 } else { 2 };
    end[used - 1][56..].copy_from_slice(&(data.len() as u64 * 8).to_be_bytes());
    compress(&mut state, &end[..used]);
    let mut out = Digest::default();
    out.as_chunks_mut::<4>().0.iter_mut().zip(state).for_each(|(o, s)| *o = s.to_be_bytes());
    out
}

#[cfg(all(target_arch = "aarch64", target_feature = "sha2"))]
use neon::compress;
#[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "sha2"))))]
use portable as compress;
#[cfg(target_arch = "x86_64")]
fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    match std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("sse4.1") {
        true => unsafe { x64::compress(state, blocks) },
        false => portable(state, blocks),
    }
}

#[cfg(any(test, not(all(target_arch = "aarch64", target_feature = "sha2"))))]
fn portable(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    for block in blocks {
        let mut w = [0u32; 64];
        w.iter_mut().zip(block.as_chunks::<4>().0).for_each(|(w, b)| *w = u32::from_be_bytes(*b));
        for i in 16..64 {
            let (a, b) = (w[i - 15], w[i - 2]);
            let small = a.rotate_right(7) ^ a.rotate_right(18) ^ a >> 3;
            let large = b.rotate_right(17) ^ b.rotate_right(19) ^ b >> 10;
            w[i] = w[i - 16].wrapping_add(small).wrapping_add(w[i - 7]).wrapping_add(large);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let mixed = (e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)).wrapping_add(e & f ^ !e & g);
            let one = h.wrapping_add(mixed).wrapping_add(K[i]).wrapping_add(w[i]);
            let two = (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)).wrapping_add(a & b ^ a & c ^ b & c);
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(one), c, b, a, one.wrapping_add(two));
        }
        state.iter_mut().zip([a, b, c, d, e, f, g, h]).for_each(|(s, v)| *s = s.wrapping_add(v));
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "sha2"))]
mod neon {
    use super::K;
    use std::arch::aarch64::*;

    pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        unsafe {
            let mut abcd = vld1q_u32(state.as_ptr());
            let mut efgh = vld1q_u32(state[4..].as_ptr());
            for block in blocks {
                let (abcd_before, efgh_before) = (abcd, efgh);
                let mut w: [uint32x4_t; 4] = std::array::from_fn(|i| vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block[i * 16..].as_ptr()))));
                for i in 0..16 {
                    let sum = vaddq_u32(w[i % 4], vld1q_u32(K[i * 4..].as_ptr()));
                    if i < 12 {
                        let partial = vsha256su0q_u32(w[i % 4], w[(i + 1) % 4]);
                        w[i % 4] = vsha256su1q_u32(partial, w[(i + 2) % 4], w[(i + 3) % 4]);
                    }
                    let before = abcd;
                    abcd = vsha256hq_u32(abcd, efgh, sum);
                    efgh = vsha256h2q_u32(efgh, before, sum);
                }
                abcd = vaddq_u32(abcd, abcd_before);
                efgh = vaddq_u32(efgh, efgh_before);
            }
            vst1q_u32(state.as_mut_ptr(), abcd);
            vst1q_u32(state[4..].as_mut_ptr(), efgh);
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x64 {
    use super::K;
    use std::arch::x86_64::*;

    #[target_feature(enable = "sha,sse4.1,ssse3,sse2")]
    pub unsafe fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        unsafe {
            let [first, second] = [0, 4].map(|k| state[k..].as_mut_ptr().cast::<__m128i>());
            let (cdab, hgfe) = (_mm_shuffle_epi32(_mm_loadu_si128(first), 0xb1), _mm_shuffle_epi32(_mm_loadu_si128(second), 0x1b));
            let (mut abef, mut cdgh) = (_mm_alignr_epi8(cdab, hgfe, 8), _mm_blend_epi16(hgfe, cdab, 0xf0));
            let big_endian = _mm_set_epi64x(0x0c0d0e0f08090a0b, 0x0405060700010203);
            for block in blocks {
                let (abef_before, cdgh_before) = (abef, cdgh);
                let mut w = [0, 16, 32, 48].map(|k| _mm_shuffle_epi8(_mm_loadu_si128(block[k..].as_ptr().cast()), big_endian));
                for i in 0..16 {
                    let sum = _mm_add_epi32(w[i % 4], _mm_loadu_si128(K[i * 4..].as_ptr().cast()));
                    if i < 12 {
                        let (next, last) = (w[(i + 2) % 4], w[(i + 3) % 4]);
                        let partial = _mm_add_epi32(_mm_sha256msg1_epu32(w[i % 4], w[(i + 1) % 4]), _mm_alignr_epi8(last, next, 4));
                        w[i % 4] = _mm_sha256msg2_epu32(partial, last);
                    }
                    cdgh = _mm_sha256rnds2_epu32(cdgh, abef, sum);
                    abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(sum, 0x0e));
                }
                abef = _mm_add_epi32(abef, abef_before);
                cdgh = _mm_add_epi32(cdgh, cdgh_before);
            }
            let (feba, dchg) = (_mm_shuffle_epi32(abef, 0x1b), _mm_shuffle_epi32(cdgh, 0xb1));
            _mm_storeu_si128(first, _mm_blend_epi16(feba, dchg, 0xf0));
            _mm_storeu_si128(second, _mm_alignr_epi8(dchg, feba, 8));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(d: Digest) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn known_digests() {
        assert_eq!(hex(sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(hex(sha256(long)), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        assert_eq!(hex(sha256(&vec![b'a'; 1_000_000])), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }

    #[test]
    fn both_ways_agree() {
        let blocks: Vec<[u8; 64]> = (0..50u32).map(|i| std::array::from_fn(|k| (i * 97 + k as u32 * 31 >> 2) as u8)).collect();
        let (mut one, mut two) = (FIRST, FIRST);
        compress(&mut one, &blocks);
        portable(&mut two, &blocks);
        assert_eq!(one, two);
    }
}
