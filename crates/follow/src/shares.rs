use crate::bits::{Bits, How, In, Of, Turn, mask};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Part {
    Whole,
    Lowered { by: u32 },
    Share { pre: u32, mul: u128, post: u32, times: u64 },
    WithoutHigh { mul: u64 },
    HalfWithoutHigh { mul: u64 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Share {
    of: u32,
    most: u64,
    part: Part,
}

#[derive(Clone, Default, Debug)]
pub struct Shares {
    all: Vec<(u8, Share)>,
    has_begun: bool,
}

impl Share {
    fn largest(self) -> Option<u64> {
        match self.part {
            Part::Whole => Some(self.most),
            Part::Lowered { by } => Some(self.most >> by),
            Part::Share { pre, mul, post, times } => {
                let share = (self.most as u128 >> pre).checked_mul(mul)?.checked_shr(post).unwrap_or(0);
                share.checked_mul(times as u128)?.try_into().ok()
            }
            _ => Some(self.most),
        }
    }
    fn fits(self, bits: u32) -> bool {
        bits == 64 || self.largest().is_some_and(|n| n <= mask(bits - 1))
    }
    fn with(self, part: Part) -> Share {
        Share { part, ..self }
    }
    fn turned(self, turn: Option<Turn>) -> Option<Share> {
        let part = match (turn, self.part) {
            (None, part) => part,
            (Some(Turn::Left(by)), Part::Share { pre, mul, post, times }) => Part::Share { pre, mul, post, times: times.checked_shl(by)? },
            (Some(Turn::Right(by)), Part::Whole) => Part::Lowered { by },
            (Some(Turn::Right(by)), Part::Lowered { by: k }) if k + by < 64 => Part::Lowered { by: k + by },
            (Some(Turn::Right(by)), Part::Share { pre, mul, post, times: 1 }) => Part::Share { pre, mul, post: post + by, times: 1 },
            (Some(Turn::Right(1)), Part::WithoutHigh { mul }) => Part::HalfWithoutHigh { mul },
            _ => return None,
        };
        Some(self.with(part))
    }
    fn scaled(self, by: u64, high: bool) -> Option<Share> {
        let pre = match self.part {
            Part::Whole => 0,
            Part::Lowered { by } => by,
            Part::Share { pre, mul, post, times } if !high => return Some(self.with(Part::Share { pre, mul, post, times: times.wrapping_mul(by) })),
            _ => return None,
        };
        let is_exact = high || (self.most >> pre).checked_mul(by).is_some();
        is_exact.then_some(self.with(Part::Share { pre, mul: by as u128, post: if high { 64 } else { 0 }, times: 1 }))
    }
    fn and(self, o: Share, minus: bool) -> Option<Share> {
        if (self.of, self.most) != (o.of, o.most) {
            return None;
        }
        let part = match (self.part, o.part) {
            (Part::Share { pre, mul, post, times }, Part::Share { pre: p, mul: m, post: q, times: t }) if (pre, mul, post) == (p, m, q) => {
                Part::Share { pre, mul, post, times: if minus { times.wrapping_sub(t) } else { times.wrapping_add(t) } }
            }
            (Part::Whole, Part::Share { pre: 0, mul, post: 64, times: 1 }) if minus => Part::WithoutHigh { mul: mul.try_into().ok()? },
            (Part::HalfWithoutHigh { mul }, Part::Share { pre: 0, mul: m, post: 64, times: 1 }) | (Part::Share { pre: 0, mul: m, post: 64, times: 1 }, Part::HalfWithoutHigh { mul })
                if !minus && mul as u128 == m =>
            {
                Part::Share { pre: 0, mul: m + (1 << 64), post: 65, times: 1 }
            }
            _ => return None,
        };
        Some(self.with(part))
    }
    fn rest_below(self, o: Share) -> Option<u64> {
        let (Part::Whole, Part::Share { pre, mul, post, times }) = (self.part, o.part) else { return None };
        let (by, one) = (times as u128 >> pre, 1u128.checked_shl(post)?);
        let is_whole = (self.of, self.most) == (o.of, o.most) && times != 0 && times.trailing_zeros() >= pre;
        let over = mul.checked_mul(by)?.checked_sub(one)?;
        (is_whole && (self.most as u128 >> pre).checked_mul(over)? < one).then_some(times)
    }
}

impl Shares {
    pub fn forget(&mut self, written: u128) {
        self.has_begun = false;
        self.all.retain(|(r, _)| written >> r & 1 == 0);
    }
    pub fn meet(&mut self, o: &Shares, written: u128) -> bool {
        let before = self.all.len();
        self.all.retain(|x| written >> x.0 & 1 == 0 && o.all.contains(x));
        before != self.all.len()
    }
    pub fn give(&mut self, r: u8, s: Share) {
        self.all.retain(|x| x.0 != r);
        self.all.push((r, s));
    }
    fn get(&self, x: In, bits: u32) -> Option<Share> {
        let Of::Reg(r) = x.of else { return None };
        if x.not {
            return None;
        }
        let whole = self.all.iter().find(|s| s.0 == r)?.1;
        whole.fits(bits).then(|| whole.turned(x.turn))?.filter(|s| s.fits(bits))
    }
    fn begin(&mut self, at: u32, x: In, most: u64, bits: u32) -> Option<Share> {
        let Of::Reg(r) = x.of else { return None };
        let whole = Share { of: at, most, part: Part::Whole };
        if self.has_begun || x.not || !whole.fits(bits) || self.all.iter().any(|s| s.0 == r) {
            return None;
        }
        let part = whole.turned(x.turn)?;
        self.all.retain(|s| s.1.of != at);
        self.all.push((r, whole));
        self.has_begun = true;
        Some(part)
    }
    pub fn made(&mut self, at: u32, how: How, a: In, b: In, bits: u32, all: impl Fn(Of) -> Bits) -> (Option<Share>, Option<u64>) {
        let most = |x: In| !all(x.of).zero;
        let known = |x: In| {
            let b = x.get(&all, bits);
            (b.zero | b.one == !0).then_some(b.one)
        };
        let share = match how {
            How::Is => self.get(a, bits).or_else(|| self.begin(at, a, most(a), bits)),
            How::High | How::Times => {
                let high = how == How::High;
                if high && bits != 64 {
                    return (None, None);
                }
                let (x, by) = match (known(a), known(b)) {
                    (Some(k), Some(_)) if self.get(b, bits).is_some() && !matches!(b.of, Of::Number(_)) => (b, k),
                    (_, Some(k)) => (a, k),
                    (Some(k), None) => (b, k),
                    _ => return (None, None),
                };
                let of = if high || by >= 100 { self.get(x, bits).or_else(|| self.begin(at, x, most(x), bits)) } else { self.get(x, bits) };
                of.and_then(|s| s.scaled(by, high))
            }
            How::Sum | How::Minus if self.all.len() > 1 => {
                let (Some(x), Some(y)) = (self.get(a, bits), self.get(b, bits)) else { return (None, None) };
                if how == How::Minus && let Some(d) = x.rest_below(y) {
                    return (None, Some(d));
                }
                x.and(y, how == How::Minus)
            }
            _ => None,
        };
        (share.filter(|s| s.fits(bits)), None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rest_is_below_its_divisor_for_every_number_it_is_said_of() {
        let mut said = 0;
        for most in [1, 7, 63, 100, 255, 1000, 4095] {
            for pre in 0..3 {
                for d in 1..40u64 {
                    for post in 6..20 {
                        for near in 0..4 {
                            let mul = (1u128 << post) / (d as u128) + near;
                            let whole = Share { of: 0, most, part: Part::Whole };
                            let share = whole.with(Part::Share { pre, mul, post, times: d << pre });
                            let Some(below) = whole.rest_below(share) else { continue };
                            said += 1;
                            for x in 0..=most {
                                let r = x.wrapping_sub((((x >> pre) as u128 * mul) >> post) as u64 * (d << pre));
                                assert!(r < below, "{x} of {most}: {r} is not below {below} ({pre} {mul} {post})");
                            }
                        }
                    }
                }
            }
        }
        assert!(said > 5000, "{said}");
    }
}
