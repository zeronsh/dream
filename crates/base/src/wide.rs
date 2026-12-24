pub const LANES: usize = 16;

static LOW_BYTES: [u8; 2 * LANES] = {
    let mut t = [0u8; 2 * LANES];
    let mut i = 0;
    while i < LANES {
        t[i] = 0xff;
        i += 1;
    }
    t
};

#[cfg(target_arch = "x86_64")]
mod arch {
    use std::arch::x86_64::*;

    #[derive(Clone, Copy)]
    pub struct Bytes(__m128i);
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Lanes(u32);

    impl Bytes {
        #[inline(always)]
        pub unsafe fn load(at: *const u8) -> Bytes {
            Bytes(unsafe { _mm_loadu_si128(at.cast()) })
        }
        #[inline(always)]
        pub fn equal(self, to: u8) -> Bytes {
            Bytes(unsafe { _mm_cmpeq_epi8(self.0, _mm_set1_epi8(to as i8)) })
        }
        #[inline(always)]
        pub fn between(self, first: u8, count: u8) -> Bytes {
            unsafe {
                let x = _mm_sub_epi8(self.0, _mm_set1_epi8(first as i8));
                Bytes(_mm_cmpeq_epi8(_mm_min_epu8(x, _mm_set1_epi8(count as i8 - 1)), x))
            }
        }
        #[inline(always)]
        pub fn or(self, o: Bytes) -> Bytes {
            Bytes(unsafe { _mm_or_si128(self.0, o.0) })
        }
        #[inline(always)]
        pub fn or_each(self, bits: u8) -> Bytes {
            Bytes(unsafe { _mm_or_si128(self.0, _mm_set1_epi8(bits as i8)) })
        }
        #[inline(always)]
        pub fn and(self, o: Bytes) -> Bytes {
            Bytes(unsafe { _mm_and_si128(self.0, o.0) })
        }
        #[inline(always)]
        pub fn halves(self) -> (u64, u64) {
            unsafe { (_mm_cvtsi128_si64(self.0) as u64, _mm_cvtsi128_si64(_mm_unpackhi_epi64(self.0, self.0)) as u64) }
        }
        #[inline(always)]
        pub fn lanes(self) -> Lanes {
            Lanes(unsafe { _mm_movemask_epi8(self.0) } as u32)
        }
    }
    impl Lanes {
        #[inline(always)]
        pub fn any(self) -> bool {
            self.0 != 0
        }
        #[inline(always)]
        pub fn first(self) -> usize {
            self.0.trailing_zeros() as usize
        }
        #[inline(always)]
        pub fn first_unset(self) -> usize {
            (!self.0).trailing_zeros() as usize
        }
        #[inline(always)]
        pub fn any_below(self, n: usize) -> bool {
            self.0 & ((1 << n) - 1) != 0
        }
        #[inline(always)]
        pub fn without_first(self) -> Lanes {
            Lanes(self.0 & (self.0 - 1))
        }
        #[inline(always)]
        pub fn below(self, n: usize) -> Lanes {
            Lanes(self.0 & ((1 << n) - 1))
        }
        #[inline(always)]
        pub fn count(self) -> usize {
            self.0.count_ones() as usize
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arch {
    use std::arch::aarch64::*;

    const BITS_PER_LANE: u32 = 4;

    #[derive(Clone, Copy)]
    pub struct Bytes(uint8x16_t);
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Lanes(u64);

    impl Bytes {
        #[inline(always)]
        pub unsafe fn load(at: *const u8) -> Bytes {
            Bytes(unsafe { vld1q_u8(at) })
        }
        #[inline(always)]
        pub fn equal(self, to: u8) -> Bytes {
            Bytes(unsafe { vceqq_u8(self.0, vdupq_n_u8(to)) })
        }
        #[inline(always)]
        pub fn between(self, first: u8, count: u8) -> Bytes {
            Bytes(unsafe { vcltq_u8(vsubq_u8(self.0, vdupq_n_u8(first)), vdupq_n_u8(count)) })
        }
        #[inline(always)]
        pub fn or(self, o: Bytes) -> Bytes {
            Bytes(unsafe { vorrq_u8(self.0, o.0) })
        }
        #[inline(always)]
        pub fn or_each(self, bits: u8) -> Bytes {
            Bytes(unsafe { vorrq_u8(self.0, vdupq_n_u8(bits)) })
        }
        #[inline(always)]
        pub fn and(self, o: Bytes) -> Bytes {
            Bytes(unsafe { vandq_u8(self.0, o.0) })
        }
        #[inline(always)]
        pub fn halves(self) -> (u64, u64) {
            unsafe {
                let v = vreinterpretq_u64_u8(self.0);
                (vgetq_lane_u64::<0>(v), vgetq_lane_u64::<1>(v))
            }
        }
        #[inline(always)]
        pub fn lanes(self) -> Lanes {
            Lanes(unsafe { vget_lane_u64::<0>(vreinterpret_u64_u8(vshrn_n_u16::<4>(vreinterpretq_u16_u8(self.0)))) })
        }
    }
    impl Lanes {
        #[inline(always)]
        pub fn any(self) -> bool {
            self.0 != 0
        }
        #[inline(always)]
        pub fn first(self) -> usize {
            (self.0.trailing_zeros() / BITS_PER_LANE) as usize
        }
        #[inline(always)]
        pub fn first_unset(self) -> usize {
            ((!self.0).trailing_zeros() / BITS_PER_LANE) as usize
        }
        #[inline(always)]
        pub fn any_below(self, n: usize) -> bool {
            let above = u64::MAX.checked_shl(n as u32 * BITS_PER_LANE).unwrap_or(0);
            self.0 & !above != 0
        }
        #[inline(always)]
        pub fn without_first(self) -> Lanes {
            Lanes(self.0 & !(0xf << self.0.trailing_zeros()))
        }
        #[inline(always)]
        pub fn below(self, n: usize) -> Lanes {
            let above = u64::MAX.checked_shl(n as u32 * BITS_PER_LANE).unwrap_or(0);
            Lanes(self.0 & !above)
        }
        #[inline(always)]
        pub fn count(self) -> usize {
            (self.0.count_ones() / BITS_PER_LANE) as usize
        }
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
mod arch {
    use super::LANES;

    #[derive(Clone, Copy)]
    pub struct Bytes([u8; LANES]);
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Lanes(u32);

    impl Bytes {
        #[inline(always)]
        pub unsafe fn load(at: *const u8) -> Bytes {
            Bytes(unsafe { at.cast::<[u8; LANES]>().read_unaligned() })
        }
        #[inline(always)]
        fn map(self, o: Bytes, f: impl Fn(u8, u8) -> u8) -> Bytes {
            Bytes(std::array::from_fn(|k| f(self.0[k], o.0[k])))
        }
        #[inline(always)]
        pub fn equal(self, to: u8) -> Bytes {
            Bytes(self.0.map(|b| if b == to { 0xff } else { 0 }))
        }
        #[inline(always)]
        pub fn between(self, first: u8, count: u8) -> Bytes {
            Bytes(self.0.map(|b| if b.wrapping_sub(first) < count { 0xff } else { 0 }))
        }
        #[inline(always)]
        pub fn or(self, o: Bytes) -> Bytes {
            self.map(o, |a, b| a | b)
        }
        #[inline(always)]
        pub fn or_each(self, bits: u8) -> Bytes {
            Bytes(self.0.map(|b| b | bits))
        }
        #[inline(always)]
        pub fn and(self, o: Bytes) -> Bytes {
            self.map(o, |a, b| a & b)
        }
        #[inline(always)]
        pub fn halves(self) -> (u64, u64) {
            let whole = u128::from_le_bytes(self.0);
            (whole as u64, (whole >> 64) as u64)
        }
        #[inline(always)]
        pub fn lanes(self) -> Lanes {
            const GATHER: u64 = 0x0002_0408_1020_4081;
            let bits = |half: u64| ((half >> 7 & 0x0101_0101_0101_0101).wrapping_mul(GATHER) >> 49 & 0xff) as u32;
            let (low, high) = self.halves();
            Lanes(bits(low) | bits(high) << 8)
        }
    }
    impl Lanes {
        #[inline(always)]
        pub fn any(self) -> bool {
            self.0 != 0
        }
        #[inline(always)]
        pub fn first(self) -> usize {
            self.0.trailing_zeros() as usize
        }
        #[inline(always)]
        pub fn first_unset(self) -> usize {
            (!self.0).trailing_zeros() as usize
        }
        #[inline(always)]
        pub fn any_below(self, n: usize) -> bool {
            self.0 & ((1 << n) - 1) != 0
        }
        #[inline(always)]
        pub fn without_first(self) -> Lanes {
            Lanes(self.0 & (self.0 - 1))
        }
        #[inline(always)]
        pub fn below(self, n: usize) -> Lanes {
            Lanes(self.0 & ((1 << n) - 1))
        }
        #[inline(always)]
        pub fn count(self) -> usize {
            self.0.count_ones() as usize
        }
    }
}

pub use arch::{Bytes, Lanes};

impl Bytes {
    #[inline(always)]
    pub unsafe fn load_first(at: *const u8, len: usize) -> Bytes {
        unsafe { Bytes::load(at).and(Bytes::load(LOW_BYTES.as_ptr().add(LANES - len))) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar(set: &[bool; LANES]) -> (Option<usize>, usize) {
        (set.iter().position(|s| *s), set.iter().position(|s| !s).unwrap_or(LANES))
    }
    fn check(got: Bytes, expected: impl Fn(u8) -> bool, text: &[u8; LANES]) {
        let set = text.map(expected);
        let (first, first_unset) = scalar(&set);
        let mut lanes = got.lanes();
        assert_eq!((lanes.any().then(|| lanes.first()), lanes.first_unset()), (first, first_unset), "{text:?}");
        for n in 0..=LANES {
            assert_eq!(lanes.any_below(n), set[..n].contains(&true));
            assert_eq!(lanes.below(n).count(), set[..n].iter().filter(|s| **s).count());
        }
        for (i, _) in set.iter().enumerate().filter(|s| *s.1) {
            assert_eq!(lanes.first(), i);
            lanes = lanes.without_first();
        }
        assert!(!lanes.any());
    }

    #[test]
    fn sixteen_bytes_at_once_agree_with_one_at_a_time() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for round in 0..20_000 {
            let mut text = [0u8; LANES];
            for b in &mut text {
                *b = if round % 2 == 0 { b"aZz_09 \n\t\r@[`{/:\0\x80\xff"[random() as usize % 19] } else { random() as u8 };
            }
            let v = unsafe { Bytes::load(text.as_ptr()) };
            let (byte, first, count) = (text[random() as usize % LANES], random() as u8, 1 + (random() % 127) as u8);
            check(v.equal(byte), |b| b == byte, &text);
            check(v.between(first, count), |b| b.wrapping_sub(first) < count, &text);
            check(v.equal(byte).or(v.equal(b'\n')), |b| b == byte || b == b'\n', &text);
            check(v.or_each(0x20).between(b'a', 26), |b| b.is_ascii_alphabetic(), &text);
            assert_eq!(v.halves(), (u64::from_le_bytes(*text.first_chunk().unwrap()), u64::from_le_bytes(*text.last_chunk().unwrap())));
            for len in 0..=LANES {
                let mut start = text;
                start[len..].fill(0);
                assert_eq!(unsafe { Bytes::load_first(text.as_ptr(), len).halves() }, unsafe { Bytes::load(start.as_ptr()).halves() });
            }
        }
    }
}
