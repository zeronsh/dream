pub const fn fits(v: i64, bits: u32) -> bool {
    v >= -(1 << (bits - 1)) && v < 1 << (bits - 1)
}
pub const fn fits12(v: i64) -> bool {
    fits(v, 12)
}
pub const fn store_field(v: i32) -> u32 {
    let v = v as u32;
    (v & 31) << 7 | (v >> 5 & 127) << 25
}
pub const fn branch_field(v: i32) -> u32 {
    let v = v as u32;
    (v >> 11 & 1) << 7 | (v >> 1 & 15) << 8 | (v >> 5 & 63) << 25 | (v >> 12 & 1) << 31
}
pub const fn branch_distance(w: u32) -> i32 {
    let v = (w >> 7 & 1) << 11 | (w >> 8 & 15) << 1 | (w >> 25 & 63) << 5 | (w >> 31) << 12;
    (v << 19) as i32 >> 19
}
pub const fn jump_field(v: i32) -> u32 {
    let v = v as u32;
    (v >> 12 & 255) << 12 | (v >> 11 & 1) << 20 | (v >> 1 & 1023) << 21 | (v >> 20 & 1) << 31
}
pub const fn jump_distance(w: u32) -> i32 {
    let v = (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1 | (w >> 31) << 20;
    (v << 11) as i32 >> 11
}
pub const fn store_distance(w: u32) -> i32 {
    (w & 0xfe00_0000) as i32 >> 20 | (w >> 7 & 31) as i32
}
pub const fn high_and_low(v: i64) -> (i64, i32) {
    let low = (v as i32) << 20 >> 20;
    ((v - low as i64) >> 12, low)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Lui(i32),
    Addi(i32),
    Addiw(i32),
    Slli(u32),
    Srli(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Steps {
    of: [Step; 8],
    n: usize,
}
impl Steps {
    fn push(&mut self, s: Step) {
        self.of[self.n] = s;
        self.n += 1;
    }
    pub fn iter(&self) -> std::slice::Iter<'_, Step> {
        self.of[..self.n].iter()
    }
    pub fn count(&self) -> usize {
        self.n
    }
}

fn plain(v: i64, out: &mut Steps) {
    if v == v as i32 as i64 {
        let (high, low) = high_and_low(v);
        let pages = (high as i32) << 12 >> 12;
        if pages != 0 {
            out.push(Step::Lui(pages));
        }
        if low != 0 || pages == 0 {
            out.push(if pages != 0 { Step::Addiw(low) } else { Step::Addi(low) });
        }
        return;
    }
    let low = ((v << 52) >> 52) as i32;
    let rest = v.wrapping_sub(low as i64);
    let zeros = rest.trailing_zeros();
    let upper = rest >> zeros;
    let zeros = if !fits12(upper) && zeros > 12 && (upper << 12) as i32 as i64 == upper << 12 {
        plain(upper << 12, out);
        zeros - 12
    } else {
        plain(upper, out);
        zeros
    };
    out.push(Step::Slli(zeros));
    if low != 0 {
        out.push(Step::Addi(low));
    }
}

pub fn steps(v: i64) -> Steps {
    let mut best = Steps { of: [Step::Addi(0); 8], n: 0 };
    plain(v, &mut best);
    if best.n > 2 && v > 0 {
        let zeros = v.leading_zeros();
        for shifted in [v << zeros, v << zeros | ((1i64 << zeros) - 1)] {
            let mut other = Steps { of: [Step::Addi(0); 8], n: 0 };
            plain(shifted, &mut other);
            if other.n + 1 < best.n {
                other.push(Step::Srli(zeros));
                best = other;
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(steps: &Steps) -> i64 {
        steps.iter().fold(0, |v: i64, s| match *s {
            Step::Lui(pages) => ((pages as u32) << 12) as i32 as i64,
            Step::Addi(by) => v.wrapping_add(by as i64),
            Step::Addiw(by) => (v as i32).wrapping_add(by) as i64,
            Step::Slli(by) => v << by,
            Step::Srli(by) => (v as u64 >> by) as i64,
        })
    }

    #[test]
    fn constants_are_built_from_few_instructions() {
        for (v, most) in [(0, 1), (1, 1), (-2048, 1), (2047, 1), (2048, 2), (0x7fff_ffff, 2), (-1 << 31, 1), (0xffff_ffff, 2), (1 << 32, 2), (i64::MAX, 2), (i64::MIN, 2), (0x5555_5555_5555_5555, 8), (0xffff, 2)] {
            let s = steps(v);
            assert_eq!(run(&s), v, "{v:#x}");
            assert!(s.count() <= most, "{v:#x} takes {s:?}");
        }
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for k in 0..200_000u32 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let v = (x as i64) >> (k % 64);
            let v = if k & 64 != 0 { v & !0 << (k >> 7 & 63) } else { v };
            assert_eq!(run(&steps(v)), v, "{v:#x}");
        }
    }

    #[test]
    fn fields_give_back_what_was_put() {
        for v in (-4096..4096).step_by(2) {
            assert_eq!(branch_distance(branch_field(v)), v);
            assert_eq!(jump_distance(jump_field(v * 250)), v * 250);
            assert_eq!(store_distance(store_field(v / 2)), v / 2);
        }
    }
}
