use crate::index::Idx;
use crate::symbol::sym;
use crate::token::{Token, TokenKind, TokenRange};
use crate::{Hash128, IndexVec, List, Pool, Span, Symbol};

pub const TAG: u8 = (1 << 6) - 1;
const LENGTHS: [u8; 64] = {
    let mut lengths = [0; 64];
    let mut zeros = 0;
    while zeros < 64 {
        lengths[zeros] = (64 - zeros).div_ceil(7) as u8;
        zeros += 1;
    }
    lengths
};
#[inline]
fn marked(n: u64, len: u32) -> u64 {
    n << len | (1 << (len - 1)) - 1
}

#[inline]
fn unzigzag(n: u32) -> i32 {
    (n >> 1) as i32 ^ -((n & 1) as i32)
}

#[derive(Default)]
pub struct Writer {
    pub out: Vec<u8>,
    pub value: u32,
    pub list: u32,
    pub block: u32,
    pub place: Span,
}
impl Writer {
    #[inline]
    pub fn mark(&mut self, at: usize, marks: u8) {
        debug_assert!(self.out[at] & marks == 0 && marks & TAG == 0);
        self.out[at] |= marks;
    }
    #[inline]
    pub fn small(&mut self, n: u32) {
        self.large(n as u64);
    }
    #[inline]
    pub fn large(&mut self, n: u64) {
        let len = LENGTHS[(n | 1).leading_zeros() as usize % 64] as u32;
        if len > 8 {
            return self.widest(n);
        }
        self.put_first(marked(n, len), len);
    }
    #[cold]
    fn widest(&mut self, n: u64) {
        self.out.push(u8::MAX);
        self.out.extend_from_slice(&n.to_le_bytes());
    }
    #[inline]
    fn put_first(&mut self, bytes: u64, len: u32) {
        let end = self.out.len() + len as usize;
        self.out.extend_from_slice(&bytes.to_le_bytes());
        self.out.truncate(end);
    }
    pub fn done(mut self) -> Vec<u8> {
        self.out.extend_from_slice(&[0; 7]);
        self.out
    }
    pub fn len(&mut self, n: usize) {
        self.large(n as u64);
    }
    #[inline]
    pub fn signed(&mut self, n: i32) {
        self.small((n << 1 ^ n >> 31) as u32);
    }
    pub fn after(&mut self, last: &mut u32, n: u32) {
        self.signed(n.wrapping_sub(*last) as i32);
        *last = n;
    }
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        self.out.extend_from_slice(bytes);
    }
    pub fn span(&mut self, last: &mut Span, s: Span) {
        let zigzag = |n: u32| (n << 1 ^ (n as i32 >> 31) as u32) as u64;
        let (from, to) = (zigzag(s.lo.wrapping_sub(last.lo)), zigzag(s.hi.wrapping_sub(s.lo)));
        *last = s;
        if (from | to) >> 28 != 0 {
            self.large(from);
            return self.large(to);
        }
        let [a, b] = [from, to].map(|n| LENGTHS[(n | 1).leading_zeros() as usize % 64] as u32);
        self.put_first(marked(from, a) | marked(to, b) << (8 * a), a + b);
    }
}

pub struct Careful<'a>(pub &'a [u8]);
impl<'a> Careful<'a> {
    pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }
    pub fn large(&mut self) -> Option<u64> {
        let len = self.0.first()?.trailing_ones() as usize + 1;
        if len > 8 {
            return self.take(9)?[1..].try_into().ok().map(u64::from_le_bytes);
        }
        let mut word = [0; 8];
        word[..len].copy_from_slice(self.take(len)?);
        Some(u64::from_le_bytes(word) >> len)
    }
    pub fn small(&mut self) -> Option<u32> {
        self.large()?.try_into().ok()
    }
    pub fn after(&mut self, last: &mut u32) -> Option<u32> {
        let n = self.small()?;
        *last = last.wrapping_add(n >> 1 ^ (n & 1).wrapping_neg());
        Some(*last)
    }
    pub fn wide(&mut self) -> Option<i64> {
        self.large().map(|n| (n >> 1) as i64 ^ -((n & 1) as i64))
    }
    pub fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.large()?;
        self.take(n.try_into().ok()?)
    }
    pub fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.large()?;
        (n <= self.0.len() as u64).then(|| (0..n).map(|_| item(self)).collect())?
    }
}

pub struct Reader<'a> {
    pub from: &'a [u8],
    pub at: usize,
    pub value: u32,
    pub list: u32,
    pub block: u32,
    pub place: Span,
}
impl<'a> Reader<'a> {
    pub fn new(from: &'a [u8]) -> Reader<'a> {
        Reader { from, at: 0, value: 0, list: 0, block: 0, place: Span::NONE }
    }
    #[inline]
    pub fn byte(&mut self) -> u8 {
        self.at += 1;
        self.from[self.at - 1]
    }
    #[inline]
    pub fn tag(&mut self) -> u8 {
        self.byte() & TAG
    }
    #[inline]
    pub fn marks(&self) -> u8 {
        self.from[self.at] & !TAG
    }
    #[inline]
    pub fn small(&mut self) -> u32 {
        self.large() as u32
    }
    #[inline]
    pub fn large(&mut self) -> u64 {
        let marked = self.eight_from(self.at);
        if marked & 1 == 0 {
            self.at += 1;
            return marked >> 1 & 0x7f;
        }
        let len = marked.trailing_ones() + 1;
        if len > 8 {
            self.at += 9;
            return self.eight_from(self.at - 8);
        }
        self.at += len as usize;
        marked >> len & u64::MAX >> (64 - 7 * len)
    }
    #[inline]
    fn eight_from(&self, at: usize) -> u64 {
        u64::from_le_bytes(*self.from[at..].first_chunk().expect("what is packed ends with room for a number"))
    }
    #[inline]
    pub fn len(&mut self) -> usize {
        self.large() as usize
    }
    #[inline]
    pub fn signed(&mut self) -> i32 {
        unzigzag(self.small())
    }
    #[inline]
    pub fn span(&mut self, last: &mut Span) -> Span {
        let both = self.eight_from(self.at) as u32;
        let (from, to) = if both & 0x0101 == 0 {
            self.at += 2;
            (unzigzag(both >> 1 & 0x7f), unzigzag(both >> 9 & 0x7f))
        } else {
            (self.signed(), self.signed())
        };
        let lo = last.lo.wrapping_add(from as u32);
        *last = Span { lo, hi: lo.wrapping_add(to as u32) };
        *last
    }
}

pub trait Compact: Sized {
    fn put(&self, w: &mut Writer);
    fn take(r: &mut Reader) -> Self;
}

impl Compact for Span {
    #[inline]
    fn put(&self, w: &mut Writer) {
        let mut last = w.place;
        w.span(&mut last, *self);
        w.place = last;
    }
    #[inline]
    fn take(r: &mut Reader) -> Span {
        let mut last = r.place;
        r.span(&mut last);
        r.place = last;
        last
    }
}
impl<T> Compact for List<T> {
    fn put(&self, w: &mut Writer) {
        let is_elsewhere = self.start != w.list;
        w.large((self.len as u64) << 1 | is_elsewhere as u64);
        if is_elsewhere {
            w.signed(self.start.wrapping_sub(w.list) as i32);
        }
        w.list = self.start.wrapping_add(self.len);
    }
    fn take(r: &mut Reader) -> List<T> {
        let head = r.large();
        let len = (head >> 1) as u32;
        let start = if head & 1 != 0 { r.list.wrapping_add(r.signed() as u32) } else { r.list };
        r.list = start.wrapping_add(len);
        List::new(start, len)
    }
}
impl<T: Compact> Compact for Vec<T> {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        self.iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> Vec<T> {
        (0..r.len()).map(|_| T::take(r)).collect()
    }
}
impl Compact for Hash128 {
    fn put(&self, w: &mut Writer) {
        w.out.extend(self.0.to_le_bytes());
        w.out.extend(self.1.to_le_bytes());
    }
    fn take(r: &mut Reader) -> Hash128 {
        r.at += 16;
        Hash128(r.eight_from(r.at - 16), r.eight_from(r.at - 8))
    }
}
impl Compact for Box<[u8]> {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        w.out.extend_from_slice(self);
    }
    fn take(r: &mut Reader) -> Box<[u8]> {
        let n = r.len();
        r.at += n;
        r.from[r.at - n..r.at].into()
    }
}
const FAR: u32 = 15;
impl Compact for Token {
    fn put(&self, w: &mut Writer) {
        let Token { lo, hi, val, kind, nl, ws } = *self;
        let (gap, len) = (lo.wrapping_sub(w.place.hi), hi.wrapping_sub(lo));
        let (is_short, says_nothing) = (len == 1, val == sym::EMPTY.0);
        w.out.extend([kind as u8, nl as u8 | (ws as u8) << 1 | (is_short as u8) << 2 | (says_nothing as u8) << 3 | (gap.min(FAR) as u8) << 4]);
        if gap >= FAR {
            w.signed(gap as i32);
        }
        if !is_short {
            w.small(len);
        }
        if !says_nothing {
            w.small(val);
        }
        w.place = Span { lo, hi };
    }
    fn take(r: &mut Reader) -> Token {
        let (kind, more) = (TokenKind::from_code(r.byte()), r.byte());
        let has = |bit: u8| more >> bit & 1 != 0;
        let gap = if (more >> 4) as u32 == FAR { r.signed() as u32 } else { (more >> 4) as u32 };
        let lo = r.place.hi.wrapping_add(gap);
        let hi = lo.wrapping_add(if has(2) { 1 } else { r.small() });
        r.place = Span { lo, hi };
        Token { lo, hi, val: if has(3) { sym::EMPTY.0 } else { r.small() }, kind, nl: has(0), ws: has(1) }
    }
}
impl<T: Compact> Compact for Option<T> {
    fn put(&self, w: &mut Writer) {
        self.is_some().put(w);
        self.iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> Option<T> {
        bool::take(r).then(|| T::take(r))
    }
}
impl<A: Compact, B: Compact> Compact for (A, B) {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
        self.1.put(w);
    }
    fn take(r: &mut Reader) -> (A, B) {
        (A::take(r), B::take(r))
    }
}
pub trait Listed: Sized {
    fn put_list(list: &[Self], w: &mut Writer);
    fn take_list(r: &mut Reader) -> &'static [Self];
}
impl<T: Listed> Compact for &'static [T] {
    fn put(&self, w: &mut Writer) {
        T::put_list(self, w);
    }
    fn take(r: &mut Reader) -> &'static [T] {
        T::take_list(r)
    }
}
impl Listed for i64 {
    fn put_list(list: &[i64], w: &mut Writer) {
        w.len(list.len());
        list.iter().for_each(|x| x.put(w));
    }
    fn take_list(r: &mut Reader) -> &'static [i64] {
        match Vec::take(r) {
            all if all.is_empty() => &[],
            all => all.leak(),
        }
    }
}
impl<I: Idx, T: Compact> Compact for IndexVec<I, T> {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        for (i, x) in self.iter().enumerate() {
            w.value = i as u32;
            x.put(w);
        }
    }
    fn take(r: &mut Reader) -> Self {
        let count = r.len();
        let each = |i: usize| {
            r.value = i as u32;
            T::take(r)
        };
        IndexVec::from_raw((0..count).map(each).collect())
    }
}
impl<T: Compact> Compact for Pool<T> {
    fn put(&self, w: &mut Writer) {
        self.raw.put(w);
    }
    fn take(r: &mut Reader) -> Self {
        Pool { raw: Compact::take(r) }
    }
}
impl Compact for i128 {
    fn put(&self, w: &mut Writer) {
        let n = (*self << 1 ^ *self >> 127) as u128;
        if n >> 63 == 0 {
            return w.large((n as u64) << 1);
        }
        w.large(1);
        w.out.extend_from_slice(&n.to_le_bytes());
    }
    fn take(r: &mut Reader) -> i128 {
        let n = match r.large() {
            1 => {
                r.at += 16;
                u128::from_le_bytes(*r.from[r.at - 16..].first_chunk().expect("a wide number has its bytes"))
            }
            n => (n >> 1) as u128,
        };
        (n >> 1) as i128 ^ -((n & 1) as i128)
    }
}

#[macro_export]
macro_rules! compact_numbers {
    ($($t:ty: |$n:ident| $to:expr, |$m:ident| $back:expr;)*) => {
        $(impl $crate::compact::Compact for $t {
            #[inline]
            fn put(&self, w: &mut $crate::compact::Writer) {
                let $n = *self;
                w.large($to);
            }
            #[inline]
            fn take(r: &mut $crate::compact::Reader) -> $t {
                let $m = r.large();
                $back
            }
        })*
    };
}
#[macro_export]
macro_rules! compact_kinds {
    ($($t:ident)*) => {
        $(impl $crate::compact::Compact for $t {
            #[inline]
            fn put(&self, w: &mut $crate::compact::Writer) {
                w.out.push(*self as u8);
            }
            #[inline]
            fn take(r: &mut $crate::compact::Reader) -> $t {
                $t::ALL[r.byte() as usize]
            }
        })*
    };
}
#[macro_export]
macro_rules! compact_fields {
    ($($t:ident { $($f:ident),* })*) => {
        $(impl $crate::compact::Compact for $t {
            #[inline]
            fn put(&self, w: &mut $crate::compact::Writer) {
                let $t { $($f),* } = *self;
                $($f.put(w);)*
            }
            #[inline]
            fn take(r: &mut $crate::compact::Reader) -> $t {
                $(let $f = $crate::compact::Compact::take(r);)*
                $t { $($f),* }
            }
        })*
    };
}
#[macro_export]
macro_rules! compact_cases {
    ($($t:ident { $($n:literal $v:ident $(($($a:ident)*))? $({$($f:ident)*})?)* })*) => {
        $($(const _: () = assert!($n <= $crate::compact::TAG);)*
        impl $crate::compact::Compact for $t {
            fn put(&self, w: &mut $crate::compact::Writer) {
                match *self {
                    $($t::$v $(($($a),*))? $({$($f),*})? => {
                        w.out.push($n);
                        $($($a.put(w);)*)?
                        $($($f.put(w);)*)?
                    })*
                }
            }
            fn take(r: &mut $crate::compact::Reader) -> $t {
                match r.tag() {
                    $($n => {
                        $($(let $a = $crate::compact::Compact::take(r);)*)?
                        $($(let $f = $crate::compact::Compact::take(r);)*)?
                        $t::$v $(($($a),*))? $({$($f),*})?
                    })*
                    n => unreachable!("{} is no {}", n, stringify!($t)),
                }
            }
        })*
    };
}
compact_fields! { TokenRange { start, end } }
compact_numbers! {
    bool: |x| x as u64, |n| n != 0;
    u8: |x| x as u64, |n| n as u8;
    u16: |x| x as u64, |n| n as u16;
    u32: |x| x as u64, |n| n as u32;
    Symbol: |x| x.0 as u64, |n| Symbol(n as u32);
    u64: |x| x, |n| n;
    i32: |x| (x << 1 ^ x >> 31) as u32 as u64, |n| (n as u32 >> 1) as i32 ^ -((n & 1) as i32);
    i64: |x| (x << 1 ^ x >> 63) as u64, |n| (n >> 1) as i64 ^ -((n & 1) as i64);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_careful_reader_takes_what_was_written_and_nothing_that_was_cut_off() {
        let all: Vec<u64> = (0..64).flat_map(|bit| [(1u64 << bit) - 1, 1 << bit, !0 >> bit]).collect();
        let mut w = Writer::default();
        let (mut last, mut before) = (0, 0);
        w.len(all.len());
        for n in &all {
            w.large(*n);
            (*n as i64).put(&mut w);
            w.after(&mut last, *n as u32);
            w.bytes(&n.to_le_bytes()[..*n as usize % 9]);
        }
        let mut read = |from: &[u8]| {
            before = 0;
            let mut r = Careful(from);
            let found = r.list(|r| Some((r.large()?, r.wide()?, r.after(&mut before)?, r.bytes()?.to_vec())))?;
            r.0.is_empty().then_some(found)
        };
        let whole: Vec<_> = all.iter().map(|n| (*n, *n as i64, *n as u32, n.to_le_bytes()[..*n as usize % 9].to_vec())).collect();
        assert_eq!(read(&w.out), Some(whole));
        assert!((0..w.out.len()).all(|len| read(&w.out[..len]).is_none()));
    }

    #[test]
    fn a_span_is_written_as_its_two_numbers() {
        let ends: Vec<u32> = (0..32).flat_map(|bit| [(1u32 << bit) - 1, 1 << bit, !0 >> bit]).collect();
        for (lo, hi) in ends.iter().flat_map(|lo| ends.iter().map(move |hi| (*lo, *hi))) {
            let (mut w, mut by_hand) = (Writer::default(), Writer::default());
            w.span(&mut Span::new(77, 99), Span { lo, hi });
            by_hand.signed(lo.wrapping_sub(77) as i32);
            by_hand.signed(hi.wrapping_sub(lo) as i32);
            assert_eq!(w.out, by_hand.out, "{lo}..{hi}");
            assert_eq!(Reader::new(&w.done()).span(&mut Span::new(77, 99)), Span { lo, hi });
        }
    }

    #[test]
    fn numbers_of_every_length_are_read_as_they_were_written() {
        let around = |bit: u32| [(1u64 << bit) - 1, 1 << bit, (1 << bit) + 1, !0 >> bit];
        let all: Vec<u64> = (0..64).flat_map(around).collect();
        let mut w = Writer::default();
        all.iter().for_each(|n| w.large(*n));
        [i32::MIN, -1, 0, 1, i32::MAX].iter().for_each(|n| w.signed(*n));
        [i64::MIN, i64::MAX].iter().for_each(|n| n.put(&mut w));
        let wide = [i128::MIN, i128::MAX, 0, -1, 1 << 62, (1 << 62) - 1, -(1 << 62), -(1 << 62) - 1, 1 << 63];
        wide.iter().for_each(|n| n.put(&mut w));
        let len = w.out.len();
        let bytes = w.done();
        let mut r = Reader::new(&bytes);
        assert!(all.iter().all(|n| r.large() == *n));
        assert_eq!([(); 5].map(|_| r.signed()), [i32::MIN, -1, 0, 1, i32::MAX]);
        assert_eq!((i64::take(&mut r), i64::take(&mut r), [(); 9].map(|_| i128::take(&mut r)), r.at), (i64::MIN, i64::MAX, wide, len));
    }
}
