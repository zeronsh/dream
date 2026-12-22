#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unsigned {
    pub pre: u32,
    pub mul: u64,
    pub add: bool,
    pub post: u32,
}

fn search(bits: u32, d: u64, slack: u32) -> (u128, u32) {
    let top = 64 - (d - 1).leading_zeros();
    for s in 0..=top {
        let p = 1u128 << (bits + s);
        let m = p.div_ceil(d as u128);
        if m * d as u128 - p <= 1u128 << (s + slack) {
            return (m, s);
        }
    }
    unreachable!()
}

pub fn unsigned(bits: u32, d: u64) -> Unsigned {
    debug_assert!(d > 2 && !d.is_power_of_two() && d <= 1 << (bits - 1));
    let (m, s) = search(bits, d, 0);
    if m >> bits == 0 {
        return Unsigned { pre: 0, mul: m as u64, add: false, post: s };
    }
    let pre = d.trailing_zeros();
    if pre > 0 {
        let (m, s) = search(bits, d >> pre, pre);
        if m >> bits == 0 {
            return Unsigned { pre, mul: m as u64, add: false, post: s };
        }
    }
    Unsigned { pre: 0, mul: (m - (1u128 << bits)) as u64, add: true, post: s }
}

pub fn signed(bits: u32, d: i64) -> (i64, u32) {
    debug_assert!(d.unsigned_abs() > 2);
    let ad = d.unsigned_abs() as u128;
    let two = 1u128 << (bits - 1);
    let t = two + (d < 0) as u128;
    let anc = t - 1 - t % ad;
    let mut p = bits - 1;
    loop {
        p += 1;
        let q = 1u128 << p;
        let delta = ad - q % ad;
        if q > anc * delta {
            let m = (q + delta) / ad;
            let m = if d < 0 { (m as i128).wrapping_neg() } else { m as i128 };
            let m = if bits == 32 { m as i32 as i64 } else { m as i64 };
            return (m, p - bits);
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn unsigned_matches_division() {
        let ds32 = [3u64, 5, 6, 7, 9, 10, 11, 12, 14, 25, 28, 100, 125, 641, 1000, 1 << 20 | 1, 0x7fff_ffff, 0x8000_0000 - 3];
        let xs = [0u64, 1, 2, 3, 6, 7, 13, 14, 27, 28, 99, 100, 101, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff, 123456789];
        let run = |bits: u32, x: u64, d: u64| {
            let m = super::unsigned(bits, d);
            let y = x >> m.pre;
            let h = ((y as u128 * m.mul as u128) >> bits) as u64;
            if m.add { ((((x - h) >> 1) + h) >> (m.post - 1), m) } else { (h >> m.post, m) }
        };
        for d in ds32 {
            for x in xs.into_iter().chain((1..20).flat_map(|k| [k * d - 1, k * d, k * d + 1])).filter(|x| *x <= u32::MAX as u64) {
                let (q, m) = run(32, x, d);
                assert_eq!(q, x / d, "{x} / {d} {m:?}");
            }
        }
        for d in ds32.into_iter().chain([u64::MAX / 2, (1 << 63) - 25, 1_000_000_007, 0xcccc_cccc_cccd, 1 << 40 | 2]) {
            for x in xs.into_iter().chain([u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1, u64::MAX / d * d, u64::MAX / d * d - 1]) {
                let (q, m) = run(64, x, d);
                assert_eq!(q, x / d, "{x} / {d} {m:?}");
            }
        }
    }
    #[test]
    fn signed_matches_division() {
        for d in [3i64, 5, 6, 7, 9, 10, 25, 100, 125, 625, 1000, i32::MAX as i64, -3, -5, -7, -10, -1000] {
            for x in [0i64, 1, -1, 2, -2, 7, -7, 99, 100, -100, i32::MAX as i64, i32::MIN as i64, i32::MIN as i64 + 1, 12345678, -87654321] {
                let (m, s) = super::signed(32, d);
                let mut q = (x as i128 * m as i128 >> 32) as i64;
                if d > 0 && m < 0 {
                    q += x;
                } else if d < 0 && m > 0 {
                    q -= x;
                }
                q >>= s;
                q += (q < 0) as i64;
                assert_eq!(q, x / d, "{x} / {d}");
            }
            for x in [0i64, 1, -1, 2, -2, 7, -7, 99, 100, -100, i64::MAX, i64::MIN, i64::MIN + 1, 12345678, -87654321] {
                let (m, s) = super::signed(64, d);
                let mut q = (x as i128 * m as i128 >> 64) as i64;
                if d > 0 && m < 0 {
                    q = q.wrapping_add(x);
                } else if d < 0 && m > 0 {
                    q = q.wrapping_sub(x);
                }
                q >>= s;
                q += (q < 0) as i64;
                assert_eq!(q, x / d, "{x} / {d}");
            }
        }
    }
}
