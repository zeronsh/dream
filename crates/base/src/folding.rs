use crate::alloc::apart;
use crate::compact::{Compact, Reader, Writer};
use crate::index::{Idx, IndexVec, List, Pool};
use crate::opened::Opened;
use std::cell::Cell;
use std::fmt::{Debug, Formatter, Result};
use std::ops::{Deref, DerefMut, Index, IndexMut, Range, RangeFrom, RangeFull, RangeTo};
use std::slice::SliceIndex;
use std::sync::Once;

const PIECE: usize = 64;
thread_local!(static BYTES: Cell<Vec<u8>> = const { Cell::new(vec![]) });

pub trait Rows {
    type Row: Compact;
    fn of_rows(rows: Vec<Self::Row>) -> Self;
    fn rows(&self) -> &[Self::Row];
    fn clear(&mut self);
}
impl<T: Compact> Rows for Vec<T> {
    type Row = T;
    fn of_rows(rows: Vec<T>) -> Self {
        rows
    }
    fn rows(&self) -> &[T] {
        self
    }
    fn clear(&mut self) {
        Vec::clear(self);
    }
}
impl<T: Compact> Rows for Pool<T> {
    type Row = T;
    fn of_rows(raw: Vec<T>) -> Self {
        Pool { raw }
    }
    fn rows(&self) -> &[T] {
        &self.raw
    }
    fn clear(&mut self) {
        self.raw.clear();
    }
}
impl<I: Idx, T: Compact> Rows for IndexVec<I, T> {
    type Row = T;
    fn of_rows(raw: Vec<T>) -> Self {
        IndexVec::from_raw(raw)
    }
    fn rows(&self) -> &[T] {
        &self.raw
    }
    fn clear(&mut self) {
        self.raw.clear();
    }
}

pub enum Folding<T: Rows> {
    Open(T),
    Folded(Box<Folded<T>>),
}

pub struct Folded<T: Rows> {
    whole: Opened<T>,
    pieces: Opened<Pieces<T::Row>>,
    len: usize,
    starts: Box<[u32]>,
    bytes: Box<[u8]>,
}

struct Pieces<T> {
    first: *mut T,
    is_there: Box<[Once]>,
    _room: Vec<T>,
}
unsafe impl<T: Send> Send for Pieces<T> {}
unsafe impl<T: Send + Sync> Sync for Pieces<T> {}
impl<T> Pieces<T> {
    fn new(len: usize) -> Pieces<T> {
        const { assert!(!std::mem::needs_drop::<T>()) };
        let mut room = Vec::with_capacity(len);
        Pieces { first: room.as_mut_ptr(), is_there: (0..len.div_ceil(PIECE)).map(|_| Once::new()).collect(), _room: room }
    }
}

impl<T: Rows> Folded<T> {
    fn of(open: &T) -> Folded<T> {
        let rows = open.rows();
        let mut starts = Vec::with_capacity(rows.len().div_ceil(PIECE));
        let mut out = BYTES.take();
        out.clear();
        let out = apart(|| {
            for (p, piece) in rows.chunks(PIECE).enumerate() {
                starts.push(u32::try_from(out.len()).expect("a list folds into less than 4 GB"));
                let mut w = Writer { out: std::mem::take(&mut out), ..Writer::default() };
                for (i, x) in piece.iter().enumerate() {
                    w.value = (p * PIECE + i) as u32;
                    x.put(&mut w);
                }
                out = w.out;
            }
            Writer { out, ..Writer::default() }.done()
        });
        let bytes = out[..].into();
        BYTES.set(out);
        Folded { whole: Opened::new(), pieces: Opened::new(), len: rows.len(), starts: starts.into_boxed_slice(), bytes }
    }
    fn unfold(&self, piece: usize, mut row: impl FnMut(usize, T::Row)) {
        let mut r = Reader { at: self.starts[piece] as usize, ..Reader::new(&self.bytes) };
        for i in piece * PIECE..self.len.min((piece + 1) * PIECE) {
            r.value = i as u32;
            row(i, T::Row::take(&mut r));
        }
    }
    fn unfolded(&self) -> T {
        let mut rows = Vec::with_capacity(self.len);
        (0..self.starts.len()).for_each(|p| self.unfold(p, |_, x| rows.push(x)));
        T::of_rows(rows)
    }
    fn opened(&self) -> &T {
        self.whole.get_or_make(|| self.unfolded())
    }
    #[cold]
    #[inline(never)]
    fn between(&self, from: usize, to: usize) -> &[T::Row] {
        if let Some(whole) = self.whole.get() {
            return &whole.rows()[from..to];
        }
        assert!(from <= to && to <= self.len, "{from}..{to} of a list of {}", self.len);
        if from == to {
            return &[];
        }
        let pieces = self.pieces.get_or_make(|| Pieces::new(self.len));
        for p in from / PIECE..to.div_ceil(PIECE) {
            pieces.is_there[p].call_once(|| self.unfold(p, |i, x| unsafe { pieces.first.add(i).write(x) }));
        }
        unsafe { std::slice::from_raw_parts(pieces.first.add(from), to - from) }
    }
}
impl<T: Rows> Folding<T> {
    pub fn fold(&mut self) {
        match self {
            Folding::Open(open) => *self = Folding::Folded(Box::new(Folded::of(open))),
            Folding::Folded(f) => (f.whole, f.pieces) = Default::default(),
        }
    }
    pub fn is_folded(&self) -> bool {
        matches!(self, Folding::Folded(_))
    }
    pub fn take_folded(&mut self) -> Folding<T> {
        let folded = Folded::of(&**self);
        (**self).clear();
        Folding::Folded(Box::new(folded))
    }
    pub fn each_from(&self, first: usize, mut see: impl FnMut(usize, &T::Row)) {
        let open = match self {
            Folding::Open(open) => open,
            Folding::Folded(f) => match f.whole.get() {
                Some(whole) => whole,
                None => return (first / PIECE..f.starts.len()).for_each(|p| f.unfold(p, |i, x| if i >= first { see(i, &x) })),
            },
        };
        open.rows().iter().enumerate().skip(first).for_each(|(i, x)| see(i, x));
    }
    #[cold]
    #[inline(never)]
    fn stay_open(&mut self) {
        if let Folding::Folded(f) = self {
            *self = Folding::Open(f.whole.take().map_or_else(|| f.unfolded(), |open| *open));
        }
    }
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Folding::Open(open) => open.rows().len(),
            Folding::Folded(f) => f.len,
        }
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline]
    fn row(&self, i: usize) -> &T::Row {
        match self {
            Folding::Open(open) => &open.rows()[i],
            Folding::Folded(f) => &f.between(i, i + 1)[0],
        }
    }
    #[inline]
    fn between(&self, r: Range<usize>) -> &[T::Row] {
        match self {
            Folding::Open(open) => &open.rows()[r],
            Folding::Folded(f) => f.between(r.start, r.end),
        }
    }
}
impl<T: Rows> Deref for Folding<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        match self {
            Folding::Open(open) => open,
            Folding::Folded(f) => f.opened(),
        }
    }
}
impl<T: Rows> DerefMut for Folding<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        if let Folding::Folded(_) = self {
            self.stay_open();
        }
        match self {
            Folding::Open(open) => open,
            Folding::Folded(_) => unreachable!(),
        }
    }
}

pub trait Part<T>: SliceIndex<[T]> {
    fn rows_of(&self, len: usize) -> Range<usize>;
    fn of(self, rows: &[T]) -> &Self::Output;
}
impl<T> Part<T> for usize {
    #[inline]
    fn rows_of(&self, _: usize) -> Range<usize> {
        *self..*self + 1
    }
    #[inline]
    fn of(self, rows: &[T]) -> &T {
        &rows[0]
    }
}
macro_rules! ranges {
    ($($range:ty: |$r:ident, $len:ident| $rows:expr;)*) => {
        $(impl<T> Part<T> for $range {
            #[inline]
            fn rows_of(&self, $len: usize) -> Range<usize> {
                let $r = self;
                $rows
            }
            #[inline]
            fn of(self, rows: &[T]) -> &[T] {
                rows
            }
        })*
    };
}
ranges! {
    Range<usize>: |r, _len| r.clone();
    RangeFrom<usize>: |r, len| r.start..len;
    RangeTo<usize>: |r, _len| 0..r.end;
    RangeFull: |_r, len| 0..len;
}
impl<T: Compact> Folding<Vec<T>> {
    #[inline]
    pub fn get<P: Part<T>>(&self, part: P) -> Option<&P::Output> {
        let rows = part.rows_of(self.len());
        (rows.start <= rows.end && rows.end <= self.len()).then(|| part.of(self.between(rows)))
    }
}
impl<T: Compact, P: Part<T>> Index<P> for Folding<Vec<T>> {
    type Output = P::Output;
    #[inline]
    fn index(&self, part: P) -> &P::Output {
        let rows = part.rows_of(self.len());
        part.of(self.between(rows))
    }
}
impl<T: Compact, P: Part<T>> IndexMut<P> for Folding<Vec<T>> {
    #[inline]
    fn index_mut(&mut self, part: P) -> &mut P::Output {
        &mut (**self)[part]
    }
}
impl<I: Idx, T: Compact> Folding<IndexVec<I, T>> {
    #[inline]
    pub fn get(&self, i: I) -> Option<&T> {
        (i.index() < self.len()).then(|| self.row(i.index()))
    }
}
impl<I: Idx, T: Compact> Index<I> for Folding<IndexVec<I, T>> {
    type Output = T;
    #[inline]
    fn index(&self, i: I) -> &T {
        self.row(i.index())
    }
}
impl<I: Idx, T: Compact> IndexMut<I> for Folding<IndexVec<I, T>> {
    #[inline]
    fn index_mut(&mut self, i: I) -> &mut T {
        &mut (**self)[i]
    }
}
impl<T: Compact> Index<List<T>> for Folding<Pool<T>> {
    type Output = [T];
    #[inline]
    fn index(&self, l: List<T>) -> &[T] {
        self.between(l.range())
    }
}
impl<T: Compact> IndexMut<List<T>> for Folding<Pool<T>> {
    #[inline]
    fn index_mut(&mut self, l: List<T>) -> &mut [T] {
        &mut (**self)[l]
    }
}

impl<T: Rows + Clone> Clone for Folding<T> {
    fn clone(&self) -> Folding<T> {
        match self {
            Folding::Open(open) => Folding::Open(open.clone()),
            Folding::Folded(f) => Folding::Folded(Box::new(Folded { whole: Opened::new(), pieces: Opened::new(), len: f.len, starts: f.starts.clone(), bytes: f.bytes.clone() })),
        }
    }
}
impl<T: Rows> From<T> for Folding<T> {
    #[inline]
    fn from(open: T) -> Folding<T> {
        Folding::Open(open)
    }
}
impl<T: Rows + Default> Default for Folding<T> {
    fn default() -> Folding<T> {
        T::default().into()
    }
}
impl<T: Rows + Debug> Debug for Folding<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        (**self).fmt(f)
    }
}
impl<T: Rows + PartialEq> PartialEq for Folding<T> {
    fn eq(&self, other: &Folding<T>) -> bool {
        **self == **other
    }
}
