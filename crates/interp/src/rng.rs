#[derive(Clone, Debug)]
pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5851_f42d_4c95_7f2d)
    }
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next() as u128 * n as u128) >> 64) as usize
    }
    pub fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    pub fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len())]
    }
    pub fn weighted(&mut self, w: &[usize]) -> usize {
        let mut k = self.below(w.iter().sum());
        for (i, x) in w.iter().enumerate() {
            if k < *x {
                return i;
            }
            k -= x;
        }
        unreachable!()
    }
    pub fn int(&mut self, bits: u32) -> u64 {
        let m = crate::sem::mask(bits);
        m & match self.below(8) {
            0 => 0,
            1 => 1,
            2 => m,
            3 => 1 << (bits - 1),
            4 => m >> 1,
            5 => 1 << self.below(bits as usize),
            6 => self.below(64) as u64,
            _ => self.next(),
        }
    }
    pub fn float_bits(&mut self, single: bool) -> u64 {
        const V: [f64; 18] = [1e-38, -1.1754943508222875e-38, 3e-39, 1.5e-45, 0.0, -0.0, 1.0, -1.0, 0.5, 2.0, 1e10, -1e10, 1e300, 1e-310, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 9223372036854775808.0];
        let v = match self.below(4) {
            0 => self.pick(&V),
            2 => {
                let bits = if single { 23 } else { 52 };
                let low = self.next() & ((1 << bits) - 1);
                let keep = self.pick(&[bits, bits, 4, 4, 5, 1]);
                let v = 1.0 + (low >> (bits - keep) << (bits - keep)) as f64 / (1u64 << bits) as f64;
                let v = v * 2f64.powi(self.range(0, 9) as i32 - 4);
                if self.chance(30) { -v } else { v }
            }
            1 => (self.next() as i64 >> 40) as f64 / 8.0,
            _ => f64::from_bits(self.next()),
        };
        if single { (v as f32).to_bits() as u64 } else { v.to_bits() }
    }
}
