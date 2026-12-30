use crate::act::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bits {
    pub said: u64,
    pub zero: u64,
    pub one: u64,
    pub same: u8,
}

pub const ADDRESS: &str = "makes an address of";
pub const COMPARES: &str = "compares";
pub const FLAGS_AT: u8 = 96;

pub fn mask(bits: u32) -> u64 {
    if bits >= 64 { !0 } else { (1 << bits) - 1 }
}
fn more_than(same: u8) -> u8 {
    if same < 62 { same + 1 } else { same }
}
fn run(x: u64) -> u64 {
    mask(x.trailing_ones())
}

impl Bits {
    pub const ALL: Bits = Bits { said: !0, zero: 0, one: 0, same: 63 };
    const SMALL: Bits = Bits { said: !0, zero: !0xff, one: 0, same: 8 };
    pub const NONE: Bits = Bits { said: 0, zero: 0, one: 0, same: 63 };

    pub fn low(bits: u32) -> Bits {
        Bits { said: mask(bits), ..Bits::NONE }
    }
    pub fn signed(bits: u32) -> Bits {
        Bits { same: bits.clamp(1, 64) as u8 - 1, ..Bits::ALL }
    }
    pub fn of(n: u64) -> Bits {
        Bits { said: !0, zero: !n, one: n, same: 63 }.settled()
    }
    fn settled(self) -> Bits {
        let known = self.zero.leading_ones().max(self.one.leading_ones()).max(1);
        Bits { said: self.said | self.zero | self.one, same: self.same.min(64 - known as u8), ..self }
    }
    pub fn up_to(self, most: u64) -> Bits {
        Bits { zero: self.zero | !mask(64 - most.leading_zeros()), one: 0, ..self }.settled()
    }
    pub fn cut(self, bits: u32) -> Bits {
        if bits >= 64 {
            return self;
        }
        let m = mask(bits);
        Bits { said: self.said | !m, zero: self.zero | !m, one: self.one & m, same: 63 }.settled()
    }
    pub fn sign(self, bits: u32) -> Bits {
        if bits >= 64 {
            return self;
        }
        let up = 64 - bits;
        let by = |x: u64| ((x << up) as i64 >> up) as u64;
        Bits { said: by(self.said), zero: by(self.zero), one: by(self.one), same: self.same.min(bits as u8 - 1) }.settled()
    }
    pub fn with(self, o: Bits) -> Bits {
        Bits { said: self.said & o.said, zero: self.zero & o.zero, one: self.one & o.one, same: self.same.max(o.same) }.settled()
    }
    pub fn least(self, o: Bits) -> Bits {
        let top = self.zero.leading_ones().max(o.zero.leading_ones());
        let r = self.with(o);
        Bits { zero: r.zero | !mask(64 - top), ..r }.settled()
    }
    pub fn meet(self, o: Bits) -> Bits {
        const TOPS: [u32; 5] = [63, 56, 48, 32, 0];
        const SAME: [u8; 5] = [7, 15, 31, 62, 63];
        let met = self.with(o);
        if met == self || (self.zero | self.one) >> 63 == 0 && met.same == self.same {
            return met;
        }
        let top = |old: u64, new: u64| {
            let now = new.leading_ones();
            if now == old.leading_ones() {
                return new;
            }
            let kept = TOPS.into_iter().find(|t| *t <= now).unwrap();
            new & mask(64 - now) | !mask(64 - kept)
        };
        let same = if met.same == self.same { met.same } else { SAME.into_iter().find(|s| *s >= met.same).unwrap() };
        Bits { zero: top(self.zero, met.zero), one: top(self.one, met.one), same, said: met.said }.settled()
    }
    pub fn or_as_well(self, o: Bits) -> Bits {
        Bits { said: self.said | o.said, same: self.same.min(o.same), zero: self.zero & o.zero, one: self.one & o.one }
    }
    pub fn over(self, below: Bits, m: u64) -> Bits {
        let go = |x: u64, y: u64| x & m | y & !m;
        Bits { said: go(self.said, below.said), zero: go(self.zero, below.zero), one: go(self.one, below.one), same: 63 }.settled()
    }
    fn not(self) -> Bits {
        Bits { zero: self.one, one: self.zero, ..self }
    }
    fn and(self, o: Bits) -> Bits {
        let zero = self.zero | o.zero;
        Bits { said: self.said & o.said | zero, zero, one: self.one & o.one, same: self.same.max(o.same) }.settled()
    }
    fn or(self, o: Bits) -> Bits {
        self.not().and(o.not()).not()
    }
    fn xor(self, o: Bits) -> Bits {
        Bits { said: self.said & o.said, zero: self.zero & o.zero | self.one & o.one, one: self.zero & o.one | self.one & o.zero, same: self.same.max(o.same) }.settled()
    }
    fn said_of_a_sum(self, o: Bits) -> u64 {
        let (mut said, mut carry_is_zero, mut carry_is_said) = (0, true, true);
        for i in 0..64 {
            let of = |x: u64| x >> i & 1 == 1;
            let all = of(self.said) && of(o.said) && carry_is_said;
            said |= (all as u64) << i;
            carry_is_zero = of(self.zero) as u8 + of(o.zero) as u8 + carry_is_zero as u8 >= 2;
            carry_is_said = all || carry_is_zero;
        }
        said
    }
    fn sum(self, o: Bits, only_grows: bool) -> Bits {
        let both = self.zero & o.zero;
        let above = if only_grows { both.leading_ones().saturating_sub(1) } else { 0 };
        let known = self.said & o.said;
        let said = if only_grows && known != !0 { self.said_of_a_sum(o) } else { run(known) };
        Bits { said, zero: mask(both.trailing_ones()) | !mask(64 - above), one: 0, same: more_than(self.same.max(o.same)) }.settled()
    }
    pub fn more(self, o: Bits, bits: u32, after: After) -> Bits {
        let r = self.sum(o, false);
        if let After::Signs = after { r.sign(bits) } else { r.cut(bits) }
    }
    fn times(self, o: Bits) -> Bits {
        Bits { said: run(self.said & o.said), zero: mask(self.zero.trailing_ones().max(o.zero.trailing_ones())), one: 0, same: 63 }.settled()
    }
    pub fn left(self, by: u32) -> Bits {
        let by = by & 63;
        Bits { said: self.said << by | mask(by), zero: self.zero << by | mask(by), one: self.one << by, same: (self.same + by as u8).min(63) }.settled()
    }
    pub fn right(self, by: u32) -> Bits {
        let by = by & 63;
        let new = !(!0 >> by);
        Bits { said: self.said >> by | new, zero: self.zero >> by | new, one: self.one >> by, same: 63 }.settled()
    }
    pub fn arithmetic(self, by: u32) -> Bits {
        let by = by & 63;
        let go = |x: u64| (x as i64 >> by) as u64;
        Bits { said: go(self.said), zero: go(self.zero), one: go(self.one), same: self.same.saturating_sub(by as u8) }.settled()
    }
    fn turned(self, by: u32, bits: u32) -> Bits {
        let by = by % bits;
        let m = mask(bits);
        let go = |x: u64| if by == 0 { x & m } else { ((x & m) >> by | x << (bits - by)) & m };
        Bits { said: go(self.said), zero: go(self.zero), one: go(self.one), same: 63 }.settled()
    }
    fn by_groups(self, go: impl Fn(u64) -> u64) -> Bits {
        Bits { said: go(self.said), zero: go(self.zero), one: go(self.one), same: 63 }.settled()
    }
    fn zero_above(self) -> u64 {
        !mask(64 - self.zero.leading_ones())
    }
    fn whole(self, bits: u32) -> Bits {
        if self.said & mask(bits) == mask(bits) { Bits::ALL } else { Bits::NONE }
    }
    fn from_the_top(self, bits: u32) -> Bits {
        let m = mask(bits);
        let known = (self.one & m).checked_ilog2().map_or(0, |k| mask(k));
        if self.said & m & !known == m & !known { Bits::SMALL } else { Bits::NONE }
    }
    fn lowest(self) -> Bits {
        let above = if self.one == 0 { 0 } else { !mask(self.one.trailing_zeros() + 1) };
        Bits { said: run(self.said), zero: self.zero | above, one: 0, same: 63 }.settled()
    }
    fn from_the_bottom(self, bits: u32) -> Bits {
        let m = mask(bits);
        let one = self.one & m;
        let needed = if one == 0 { m } else { mask(one.trailing_zeros() + 1) };
        if self.said & needed == needed { Bits::SMALL } else { Bits::NONE }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Turn {
    Left(u32),
    Right(u32),
    Arithmetic(u32),
    Around(u32),
    Widen { bits: u32, signed: bool, by: u32 },
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Of {
    Reg(u8),
    Number(u64),
    Cell(Cell, u8),
    Bytes(u8),
    Constant { zero: u64, one: u64 },
    Unknown,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct In {
    pub of: Of,
    pub turn: Option<Turn>,
    pub not: bool,
}
impl In {
    pub fn reg(r: u8) -> In {
        In { of: Of::Reg(r), turn: None, not: false }
    }
    pub fn is_plain(self) -> bool {
        matches!(self.of, Of::Reg(_) | Of::Number(_)) && self.turn.is_none() && !self.not
    }
    pub fn number(n: u64) -> In {
        In { of: Of::Number(n), turn: None, not: false }
    }
    pub fn get(self, all: impl Fn(Of) -> Bits, bits: u32) -> Bits {
        let x = all(self.of);
        let x = match self.turn {
            None => x,
            Some(Turn::Left(by)) => x.left(by),
            Some(Turn::Right(by)) => x.cut(bits).right(by),
            Some(Turn::Arithmetic(by)) => x.sign(bits).arithmetic(by),
            Some(Turn::Around(by)) => x.turned(by, bits),
            Some(Turn::Widen { bits, signed: true, by }) => x.sign(bits).left(by),
            Some(Turn::Widen { bits, by, .. }) => x.cut(bits).left(by),
        };
        if self.not { x.not() } else { x }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    Is,
    And,
    Or,
    Xor,
    Sum,
    Minus,
    Times,
    One,
    OneOf,
    IfBelow,
    IfAbove,
    Least,
    Within,
    Signs { lane: u32, bytes: u32 },
    LanesOfAnd { lane: u32, bytes: u32 },
    Any,
    OneMoved,
    Truth,
    AndForFlags,
    Whole,
    High,
    Rest { signed: bool, by_zero_ends: bool },
    Share { of_a_pair: bool },
    ByLeft,
    ByAnother { shrinks: bool },
    Field { at: u32, bits: u32, signed: bool, by: u32 },
    Top,
    Bottom,
    Lowest,
    Count,
    TurnBits,
    TurnBytes,
    TurnBytesOf(u32),
    Put { at: u32, bits: u32 },
    Pair(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum After {
    Zeroes,
    Signs,
    Keeps(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wide {
    Make { to: u8, how: How, a: In, b: In, bits: u32, after: After },
    More { to: u8, a: In, bits: u32, after: After },
    Compare { a: In, b: In, bits: u32, by_and: bool },
    Ask { of: In, bits: u32, mask: u64, signed: bool, what: &'static str },
}

pub const EQUAL: i64 = 1;
pub const NEGATIVE: i64 = 2;
pub const TOO_FAR: i64 = 4;
pub const BELOW: i64 = 8;

pub fn is_less(flags: i64) -> bool {
    (flags & NEGATIVE != 0) != (flags & TOO_FAR != 0)
}
pub const UNKNOWN: i64 = 0xf0;
pub const EQUAL_ONLY: i64 = EQUAL;

pub fn decided(flags: i64, is: fn(i64) -> bool) -> Option<bool> {
    let unknown = flags >> 4;
    let mut all = (0..16).filter(|f| f & !unknown == flags & 0xf).map(is);
    let first = all.next()?;
    all.all(|x| x == first).then_some(first)
}
pub fn compared(a: Bits, b: Bits, bits: u32, by_and: bool) -> i64 {
    let (m, top) = (mask(bits), 1 << (bits - 1));
    let mut flags = UNKNOWN;
    let mut know = |flag: i64, is: bool| flags = flags & !(flag << 4) | if is { flag } else { 0 };
    if by_and {
        let (zero, one) = ((a.zero | b.zero) & m, a.one & b.one & m);
        know(TOO_FAR, false);
        know(BELOW, false);
        if zero == m || one != 0 {
            know(EQUAL, one == 0);
        }
        if (zero | one) & top != 0 {
            know(NEGATIVE, one & top != 0);
        }
        return flags;
    }
    let least = |x: Bits| x.one & m;
    let most = |x: Bits| !x.zero & m;
    let is_exact = least(a) == most(a) && least(b) == most(b);
    let below = if most(a) < least(b) { Some(true) } else if least(a) >= most(b) { Some(false) } else { None };
    if is_exact && least(a) == least(b) {
        know(EQUAL, true);
    } else if (a.one & b.zero | a.zero & b.one) & m != 0 || below == Some(true) || least(a) > most(b) {
        know(EQUAL, false);
    }
    if let Some(is) = below {
        know(BELOW, is);
    }
    if is_exact {
        let r = least(a).wrapping_sub(least(b));
        know(NEGATIVE, r & top != 0);
        know(TOO_FAR, (least(a) ^ least(b)) & (least(a) ^ r) & top != 0);
    } else if let Some(is) = below.filter(|_| (a.zero & b.zero | a.one & b.one) & top != 0) {
        know(NEGATIVE, is);
        know(TOO_FAR, false);
    }
    flags
}

fn amount(by: Bits, bits: u32) -> bool {
    by.said & (bits as u64 - 1) == bits as u64 - 1
}

pub fn made(how: How, a: In, b: In, bits: u32, after: After, all: impl Fn(Of) -> Bits) -> Bits {
    let (x, y) = (a.get(&all, bits), b.get(&all, bits));
    let same = a == b && a.turn.is_none();
    let r = match how {
        How::Is => x,
        How::And => x.and(y),
        How::Or => x.or(y),
        How::Xor if same => Bits::of(0),
        How::Xor => x.xor(y),
        How::Sum => x.sum(y, true),
        How::Minus => x.sum(y, false),
        How::Times => x.times(y),
        How::One | How::IfBelow | How::IfAbove => x.with(y),
        How::Within => Bits { zero: y.zero, ..Bits::ALL },
        How::Signs { lane, bytes } => {
            let (x, tops) = (x.cut(bytes), |all: u64| (0..64 / lane).fold(0, |r, k| r | (all >> (k * lane + lane - 1) & 1) << k));
            Bits { zero: tops(x.zero) | !mask(64 / lane), one: tops(x.one), ..Bits::ALL }
        }
        How::LanesOfAnd { lane, bytes } => {
            let x = x.and(y).cut(bytes);
            let zero = (0..64 / lane).fold(0, |r, k| r | ((x.zero >> (k * lane) & mask(lane) == mask(lane)) as u64) << k);
            Bits { zero: zero | !mask(64 / lane), ..Bits::ALL }
        }
        How::Least => if x.whole(bits) == Bits::ALL && y.whole(bits) == Bits::ALL { x.least(y) } else { Bits::NONE },
        How::OneOf => if x.whole(bits) == Bits::ALL && y.whole(bits) == Bits::ALL { x.with(y) } else { Bits::NONE },
        How::Any => Bits::ALL,
        How::OneMoved => Bits { said: x.said & run(y.said), ..Bits::NONE },
        How::Truth => Bits { said: !0, zero: !1, one: 0, same: 1 },
        How::AndForFlags => x.and(y).whole(bits),
        How::ByAnother { shrinks } => {
            let is_said = x.whole(bits) == Bits::ALL && amount(y, bits);
            let zero = if shrinks { !mask(64 - x.cut(bits).zero.leading_ones()) } else { 0 };
            if is_said { Bits { zero, ..Bits::ALL }.settled() } else { Bits::NONE }
        }
        How::Field { at, bits, signed, by } => {
            let x = x.right(at);
            if signed { x.sign(bits) } else { x.cut(bits) }.left(by)
        }
        How::Whole => if x.whole(bits) == Bits::ALL { y.whole(bits) } else { Bits::NONE },
        How::High => {
            let known = x.cut(bits).zero.leading_ones() + y.cut(bits).zero.leading_ones();
            Bits { zero: !mask(64 - (known + bits).saturating_sub(64).min(64)), ..x.whole(bits).with(y.whole(bits)) }.settled()
        }
        How::Rest { signed: true, by_zero_ends } => {
            let (whole, y) = (x.whole(bits).with(y.whole(bits)), y.sign(bits));
            Bits { same: x.sign(bits).same.min(if by_zero_ends || y.one != 0 { y.same } else { 63 }), ..whole }
        }
        How::Rest { by_zero_ends, .. } => {
            let (whole, x, y) = (x.whole(bits).with(y.whole(bits)), x.cut(bits), y.cut(bits));
            Bits { zero: x.zero_above() | if by_zero_ends || y.one != 0 { y.zero_above() } else { 0 }, ..whole }.settled()
        }
        How::Share { of_a_pair } => {
            let is_no_more = if of_a_pair { y.cut(bits).zero == !0 } else { y.cut(bits).one != 0 };
            Bits { zero: if is_no_more { x.cut(bits).zero_above() } else { 0 }, ..x.whole(bits).with(y.whole(bits)) }.settled()
        }
        How::ByLeft => if amount(y, bits) { Bits { said: run(x.said), zero: mask(x.zero.trailing_ones()), one: 0, same: 63 }.settled() } else { Bits::NONE },
        How::Top => x.from_the_top(bits),
        How::Bottom => x.from_the_bottom(bits),
        How::Lowest => x.lowest(),
        How::Count => if x.whole(bits) == Bits::ALL { Bits::SMALL } else { Bits::NONE },
        How::TurnBits => x.by_groups(|x| x.reverse_bits() >> (64 - bits)),
        How::TurnBytes => x.by_groups(|x| x.swap_bytes() >> (64 - bits)),
        How::TurnBytesOf(2) => x.by_groups(|x| (x & 0x00ff_00ff_00ff_00ff) << 8 | x >> 8 & 0x00ff_00ff_00ff_00ff),
        How::TurnBytesOf(_) => x.by_groups(|x| x.swap_bytes().rotate_right(32)),
        How::Put { at, bits } => {
            let m = mask(bits) << at;
            let y = y.left(at);
            let go = |x: u64, y: u64| x & !m | y & m;
            Bits { said: go(x.said, y.said), zero: go(x.zero, y.zero), one: go(x.one, y.one), same: 63 }.settled()
        }
        How::Pair(by) => {
            let (high, low) = (x.cut(bits), y.cut(bits).right(by));
            if by == 0 { y } else { high.left(bits - by).or(low) }
        }
    };
    match after {
        After::Zeroes => r.cut(bits),
        After::Signs => r.sign(bits),
        After::Keeps(old) => {
            r.over(all(Of::Reg(old)), mask(bits))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_known_of_a_high_product_a_quotient_and_a_remainder_holds_for_every_number() {
        let some = |k: u64| Bits { zero: k >> 4 & !(k & 15) & 15 | !15, one: k & 15 & !(k >> 4), ..Bits::ALL };
        let is_one_of = |n: u64, b: Bits| n & b.zero == 0 && !n & b.one == 0;
        let wide = |n: u64| (n as i64) << 60 >> 60;
        let rest = |x: u64, y: u64| if y == 0 { x } else { x % y };
        let signed_rest = |x: u64, y: u64| if y == 0 { x } else { wide(x).wrapping_rem(wide(y)) as u64 & 15 };
        type Computes<'a> = &'a dyn Fn(u64, u64) -> u64;
        let all: [(How, bool, Computes); 6] = [
            (How::High, false, &|x, y| x * y >> 4),
            (How::Share { of_a_pair: false }, false, &|x, y| x.checked_div(y).unwrap_or(15)),
            (How::Rest { signed: false, by_zero_ends: false }, false, &rest),
            (How::Rest { signed: false, by_zero_ends: true }, true, &rest),
            (How::Rest { signed: true, by_zero_ends: false }, false, &signed_rest),
            (How::Rest { signed: true, by_zero_ends: true }, true, &signed_rest),
        ];
        for (how, by_zero_ends, computes) in all {
            let mut said = 0;
            for (a, b) in (0..256).flat_map(|a| (0..256).map(move |b| (a, b))) {
                let of = |of: Of| if of == Of::Reg(0) { some(a) } else { some(b) };
                for after in [After::Zeroes, After::Signs] {
                    let r = made(how, In::reg(0), In::reg(1), 4, after, of);
                    said += (r.zero & 15 != 0 || r.same < 3) as u32;
                    for (x, y) in (0..16).filter(|x| is_one_of(*x, some(a))).flat_map(|x| (0..16).filter(|y| is_one_of(*y, some(b))).map(move |y| (x, y))) {
                        if y == 0 && by_zero_ends {
                            continue;
                        }
                        let n = computes(x, y);
                        let n = if after == After::Signs { wide(n) as u64 } else { n };
                        assert!(is_one_of(n, r), "{how:?} of {x} and {y} is {n:#x}, and {r:?} is said");
                        assert!((n as i64) << (63 - r.same) >> (63 - r.same) == n as i64, "{how:?} of {x} and {y} is {n:#x}, and {r:?} is said");
                    }
                }
            }
            assert!(said > 10_000, "{how:?} {said}");
        }
    }
    #[test]
    fn what_is_said_of_a_known_number_holds_where_ways_meet() {
        let holds = |n: u64, b: Bits| n & b.zero == 0 && !n & b.one == 0 && (n as i64) << (63 - b.same) >> (63 - b.same) == n as i64;
        let all: Vec<u64> = (0..64).flat_map(|k| [1 << k, (1 << k) - 1, !(1 << k), 5 << k]).collect();
        for (x, y) in all.iter().flat_map(|x| all.iter().map(move |y| (*x, *y))) {
            let both = Bits::of(x).meet(Bits::of(y));
            assert!(holds(x, Bits::of(x)) && holds(x, both) && holds(y, both), "{both:?} is said of {x:#x} and {y:#x}");
        }
    }
    #[test]
    fn what_is_known_of_a_comparison_holds_for_every_number_it_is_known_of() {
        let some = |k: u64| Bits { zero: k >> 4 & !(k & 15) & 15 | !15, one: k & 15 & !(k >> 4), ..Bits::ALL };
        let is_one_of = |n: u64, b: Bits| n & b.zero == 0 && !n & b.one == 0;
        let mut said = 0;
        for (a, b) in (0..256).flat_map(|a| (0..256).map(move |b| (some(a), some(b)))) {
            for by_and in [false, true] {
                let flags = compared(a, b, 4, by_and);
                said += (flags != UNKNOWN) as u32;
                for (x, y) in (0..16).filter(|x| is_one_of(*x, a)).flat_map(|x| (0..16).filter(|y| is_one_of(*y, b)).map(move |y| (x, y))) {
                    let exact = compared(Bits::of(x), Bits::of(y), 4, by_and);
                    assert_eq!(exact >> 4, 0);
                    assert_eq!((exact ^ flags) & 15 & !(flags >> 4), 0, "{a:?} {b:?} {x} {y} {by_and}");
                }
            }
        }
        assert!(said > 80_000, "{said}");
    }
}
