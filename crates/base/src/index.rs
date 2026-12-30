
use std::marker::PhantomData;
use std::ops::{Index, IndexMut};

pub trait Idx: Copy + Eq + std::hash::Hash + std::fmt::Debug + 'static {
    fn new(i: usize) -> Self;
    fn index(self) -> usize;
}

#[macro_export]
macro_rules! newtype_index {
    ($(#[$m:meta])* $v:vis struct $name:ident, $prefix:expr) => {
        $(#[$m])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        #[repr(transparent)]
        $v struct $name(pub u32);
        impl $name {
            pub const NONE: $name = $name(u32::MAX);
            #[inline] pub fn is_none(self) -> bool { self.0 == u32::MAX }
            #[inline] pub fn is_some(self) -> bool { self.0 != u32::MAX }
            #[inline] pub fn some(self) -> Option<$name> { if self.is_none() { None } else { Some(self) } }
        }
        impl $crate::index::Idx for $name {
            #[inline] fn new(i: usize) -> Self { debug_assert!(i < u32::MAX as usize); $name(i as u32) }
            #[inline] fn index(self) -> usize { self.0 as usize }
        }
        impl std::fmt::Debug for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                if self.is_none() { write!(f, "{}_", $prefix) } else { write!(f, "{}{}", $prefix, self.0) }
            }
        }
        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(self, f) }
        }
    };
}

pub struct IndexVec<I, T> {
    pub raw: Vec<T>,
    _m: PhantomData<fn(I)>,
}

impl<I: Idx, T> IndexVec<I, T> {
    pub const fn new() -> Self {
        IndexVec { raw: Vec::new(), _m: PhantomData }
    }
    pub fn with_capacity(n: usize) -> Self {
        IndexVec { raw: Vec::with_capacity(n), _m: PhantomData }
    }
    pub fn from_raw(raw: Vec<T>) -> Self {
        IndexVec { raw, _m: PhantomData }
    }
    pub fn from_elem(v: T, n: usize) -> Self
    where
        T: Clone,
    {
        Self::from_raw(vec![v; n])
    }
    #[inline]
    pub fn push(&mut self, v: T) -> I {
        let i = I::new(self.raw.len());
        self.raw.push(v);
        i
    }
    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }
    pub fn next_id(&self) -> I {
        I::new(self.raw.len())
    }
    pub fn ids(&self) -> impl DoubleEndedIterator<Item = I> + ExactSizeIterator + use<I, T> {
        (0..self.raw.len()).map(I::new)
    }
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.raw.iter()
    }
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.raw.iter_mut()
    }
    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
        self.raw.iter().enumerate().map(|(i, t)| (I::new(i), t))
    }
    pub fn get(&self, i: I) -> Option<&T> {
        self.raw.get(i.index())
    }
    pub fn resize(&mut self, n: usize, v: T)
    where
        T: Clone,
    {
        self.raw.resize(n, v)
    }
    pub fn clear(&mut self) {
        self.raw.clear()
    }
}
impl<I: Idx, T> Default for IndexVec<I, T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<I: Idx, T: Clone> Clone for IndexVec<I, T> {
    fn clone(&self) -> Self {
        Self::from_raw(self.raw.clone())
    }
}
impl<I: Idx, T: std::fmt::Debug> std::fmt::Debug for IndexVec<I, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.raw.fmt(f)
    }
}
impl<I: Idx, T> Index<I> for IndexVec<I, T> {
    type Output = T;
    #[inline]
    fn index(&self, i: I) -> &T {
        &self.raw[i.index()]
    }
}
impl<I: Idx, T> IndexMut<I> for IndexVec<I, T> {
    #[inline]
    fn index_mut(&mut self, i: I) -> &mut T {
        &mut self.raw[i.index()]
    }
}

pub struct List<T> {
    pub start: u32,
    pub len: u32,
    _m: PhantomData<fn() -> T>,
}
impl<T> List<T> {
    pub const EMPTY: List<T> = List { start: 0, len: 0, _m: PhantomData };
    #[inline]
    pub fn new(start: u32, len: u32) -> Self {
        List { start, len, _m: PhantomData }
    }
    #[inline]
    pub fn len(self) -> usize {
        self.len as usize
    }
    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
    #[inline]
    pub fn range(self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
    pub fn sub(self, from: usize, len: usize) -> Self {
        debug_assert!(from + len <= self.len());
        List::new(self.start + from as u32, len as u32)
    }
}
impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for List<T> {}
impl<T: PartialEq> PartialEq for Pool<T> {
    fn eq(&self, o: &Self) -> bool {
        self.raw == o.raw
    }
}
impl<I, T: PartialEq> PartialEq for IndexVec<I, T> {
    fn eq(&self, o: &Self) -> bool {
        self.raw == o.raw
    }
}
impl<T> PartialEq for List<T> {
    fn eq(&self, o: &Self) -> bool {
        self.start == o.start && self.len == o.len
    }
}
impl<T> Eq for List<T> {}
impl<T> std::hash::Hash for List<T> {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64((self.start as u64) << 32 | self.len as u64)
    }
}
impl<T> Default for List<T> {
    fn default() -> Self {
        Self::EMPTY
    }
}
impl<T> std::fmt::Debug for List<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "[{}..{}]", self.start, self.start + self.len)
    }
}

#[derive(Clone, Debug)]
pub struct Pool<T> {
    pub raw: Vec<T>,
}
impl<T> Default for Pool<T> {
    fn default() -> Self {
        Pool { raw: Vec::new() }
    }
}
impl<T> Pool<T> {
    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }
    #[inline]
    pub fn extend(&mut self, it: impl IntoIterator<Item = T>) -> List<T> {
        let s = self.raw.len() as u32;
        self.raw.extend(it);
        match self.raw.len() as u32 - s {
            0 => List::EMPTY,
            n => List::new(s, n),
        }
    }
    #[inline]
    pub fn commit(&mut self, scratch: &mut Vec<T>, from: usize) -> List<T> {
        if scratch.len() == from {
            return List::EMPTY;
        }
        let s = self.raw.len() as u32;
        self.raw.extend(scratch.drain(from..));
        List::new(s, self.raw.len() as u32 - s)
    }
    #[inline]
    pub fn get(&self, l: List<T>) -> &[T] {
        &self.raw[l.range()]
    }
    #[inline]
    pub fn get_mut(&mut self, l: List<T>) -> &mut [T] {
        &mut self.raw[l.range()]
    }
}
impl<T> Index<List<T>> for Pool<T> {
    type Output = [T];
    #[inline]
    fn index(&self, l: List<T>) -> &[T] {
        self.get(l)
    }
}
impl<T> IndexMut<List<T>> for Pool<T> {
    #[inline]
    fn index_mut(&mut self, l: List<T>) -> &mut [T] {
        self.get_mut(l)
    }
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct BitSet {
    pub words: Vec<u64>,
}
impl BitSet {
    pub fn fill_below(&mut self, n: usize) {
        self.words[..n / 64].fill(!0);
        if n % 64 != 0 {
            self.words[n / 64] |= (1 << (n % 64)) - 1;
        }
    }
    pub fn new(bits: usize) -> Self {
        BitSet { words: vec![0; bits.div_ceil(64)] }
    }
    #[inline]
    pub fn contains(&self, i: usize) -> bool {
        self.words.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 != 0)
    }
    #[inline]
    pub fn insert(&mut self, i: usize) -> bool {
        if i / 64 >= self.words.len() {
            self.words.resize(i / 64 + 1, 0);
        }
        let w = &mut self.words[i / 64];
        let new = *w >> (i % 64) & 1 == 0;
        *w |= 1 << (i % 64);
        new
    }
    #[inline]
    pub fn remove(&mut self, i: usize) {
        if let Some(w) = self.words.get_mut(i / 64) {
            *w &= !(1 << (i % 64));
        }
    }
    pub fn clear(&mut self) {
        self.words.fill(0);
    }
    pub fn union_with(&mut self, o: &BitSet) -> bool {
        if self.words.len() < o.words.len() {
            self.words.resize(o.words.len(), 0);
        }
        let mut ch = false;
        for (a, b) in self.words.iter_mut().zip(&o.words) {
            let n = *a | *b;
            ch |= n != *a;
            *a = n;
        }
        ch
    }
    pub fn meets(&self, o: &BitSet) -> bool {
        self.words.iter().zip(&o.words).any(|(a, b)| a & b != 0)
    }
    pub fn subtract(&mut self, o: &BitSet) {
        for (a, b) in self.words.iter_mut().zip(&o.words) {
            *a &= !*b;
        }
    }
    pub fn count(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.words.iter().enumerate().flat_map(|(i, &w)| {
            let mut w = w;
            std::iter::from_fn(move || {
                if w == 0 {
                    return None;
                }
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                Some(i * 64 + b)
            })
        })
    }
}
