#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
use crate::hash::hash_bytes_seeded;

const LANES: usize = 4;
const LANE: usize = 16;
const STRIPE: usize = LANES * LANE;
const FIRST: [[u64; 2]; LANES] = [[0xa076_1d64_78bd_642f, 0xe703_7ed1_a0b4_28db], [0x8ebc_6af0_9c88_c6e3, 0x5899_65cc_7537_4cc3], [0x1d8e_4e27_c47d_124f, 0x9e37_79b9_7f4a_7c15], [0xeb44_acca_b455_d165, 0xc2b2_ae3d_27d4_eb4f]];

macro_rules! sum_in_lanes {
    ($(#[$feature:meta])? $lane:ident, $load:ident, $mix:ident, $words:ident) => {
        $(#[$feature])?
        pub fn sum(bytes: &[u8], seed: u64) -> u64 {
            let (stripes, rest) = bytes.as_chunks::<STRIPE>();
            let lane = |b: &[u8; STRIPE], k: usize| $load(b[k * LANE..].first_chunk().unwrap());
            let mut lanes: [$lane; LANES] = std::array::from_fn(|k| $mix($words(FIRST[k]), $words([seed, seed.rotate_left(32)])));
            for stripe in stripes {
                for k in 0..LANES {
                    lanes[k] = $mix(lanes[k], lane(stripe, k));
                }
            }
            let mut last = [0u8; STRIPE];
            last[..rest.len()].copy_from_slice(rest);
            for k in 0..LANES {
                lanes[k] = FIRST.iter().fold($mix(lanes[k], lane(&last, k)), |lane, c| $mix(lane, $words(*c)));
            }
            let len = $words([bytes.len() as u64, seed]);
            let all = $mix($mix(lanes[0], lanes[1]), $mix(lanes[2], lanes[3]));
            let mixed = $mix($mix($mix(all, len), $words(FIRST[0])), $words(FIRST[1]));
            let [low, high] = unsafe { std::mem::transmute::<$lane, [u64; 2]>(mixed) };
            low ^ high
        }
    };
}

#[cfg(target_arch = "x86_64")]
mod x64 {
    use super::*;
    use std::arch::x86_64::*;

    #[inline]
    fn load(b: &[u8; LANE]) -> __m128i {
        unsafe { _mm_loadu_si128(b.as_ptr().cast()) }
    }
    #[inline]
    fn words(w: [u64; 2]) -> __m128i {
        unsafe { std::mem::transmute(w) }
    }
    sum_in_lanes!(#[target_feature(enable = "aes")] __m128i, load, _mm_aesenc_si128, words);
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod neon {
    use super::*;
    use std::arch::aarch64::*;

    #[inline]
    fn load(b: &[u8; LANE]) -> uint8x16_t {
        unsafe { vld1q_u8(b.as_ptr()) }
    }
    #[inline]
    fn words(w: [u64; 2]) -> uint8x16_t {
        unsafe { std::mem::transmute(w) }
    }
    #[inline]
    fn mix(lane: uint8x16_t, with: uint8x16_t) -> uint8x16_t {
        unsafe { vaesmcq_u8(vaeseq_u8(lane, with)) }
    }
    sum_in_lanes!(uint8x16_t, load, mix, words);
}

#[cfg(target_arch = "x86_64")]
pub fn checksum(bytes: &[u8], seed: u64) -> u64 {
    if std::arch::is_x86_feature_detected!("aes") { unsafe { x64::sum(bytes, seed) } } else { hash_bytes_seeded(bytes, seed) }
}
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub use neon::sum as checksum;
#[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
pub use hash_bytes_seeded as checksum;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FxHashSet;

    #[test]
    fn each_bit_each_length_and_the_seed_change_the_sum() {
        let mut x = 5u64;
        let bytes: Vec<u8> = (0..700)
            .map(|_| {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (x >> 56) as u8
            })
            .collect();
        for all in [&bytes[..], &[0; 700]] {
            let mut seen = FxHashSet::default();
            for len in (0..200).chain([255, 256, 257, 700]) {
                assert!(seen.insert(checksum(&all[..len], 7)), "{len} bytes");
                assert!(seen.insert(checksum(&all[..len], 8)), "{len} bytes, another seed");
            }
            for len in [1, 15, 16, 17, 63, 64, 65, 129, 300] {
                let mut changed = all[..len].to_vec();
                for bit in 0..len * 8 {
                    changed[bit / 8] ^= 1 << (bit % 8);
                    assert!(seen.insert(checksum(&changed, 7)), "bit {bit} of {len} bytes");
                    changed[bit / 8] ^= 1 << (bit % 8);
                }
            }
        }
    }

    #[test]
    fn changes_in_two_places_do_not_make_up_for_each_other() {
        let mut bytes: Vec<u8> = (0..150u32).map(|i| (i.wrapping_mul(0x9E37_79B9) >> 24) as u8).collect();
        let before = checksum(&bytes, 3);
        for a in 0..150 * 8 {
            bytes[a / 8] ^= 1 << (a % 8);
            for b in a + 1..150 * 8 {
                bytes[b / 8] ^= 1 << (b % 8);
                assert_ne!(checksum(&bytes, 3), before, "bits {a} and {b}");
                bytes[b / 8] ^= 1 << (b % 8);
            }
            bytes[a / 8] ^= 1 << (a % 8);
        }
    }

    #[test]
    fn parts_that_change_places_change_the_sum() {
        let mut bytes: Vec<u8> = (0..256u32).flat_map(|i| i.wrapping_mul(0x9E37_79B9).to_le_bytes()).collect();
        let before = checksum(&bytes, 1);
        for (a, b) in [(0, 16), (0, 64), (16, 80), (64, 512), (32, 1008)] {
            let swap = |bytes: &mut Vec<u8>| (0..16).for_each(|i| bytes.swap(a + i, b + i));
            swap(&mut bytes);
            assert_ne!(checksum(&bytes, 1), before, "{a} and {b}");
            swap(&mut bytes);
        }
    }
}
