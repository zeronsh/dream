use crate::{BitSet, FxHashMap};
use std::hash::BuildHasherDefault;
use std::ops::{Deref, DerefMut};

pub trait Blank: Default + 'static {
    fn blank() -> &'static Self;
    fn is_blank(&self) -> bool;
}
impl Blank for BitSet {
    fn blank() -> &'static BitSet {
        const { &BitSet { words: Vec::new() } }
    }
    fn is_blank(&self) -> bool {
        self.words.iter().all(|w| *w == 0)
    }
}
impl<T: 'static> Blank for Vec<T> {
    fn blank() -> &'static Vec<T> {
        const { &Vec::new() }
    }
    fn is_blank(&self) -> bool {
        self.is_empty()
    }
}
impl<K: 'static, V: 'static> Blank for FxHashMap<K, V> {
    fn blank() -> &'static FxHashMap<K, V> {
        const { &FxHashMap::with_hasher(BuildHasherDefault::new()) }
    }
    fn is_blank(&self) -> bool {
        self.is_empty()
    }
}

#[derive(Default)]
pub struct Seldom<T>(Option<Box<T>>);
impl<T: Blank + Clone> Clone for Seldom<T> {
    fn clone(&self) -> Seldom<T> {
        Seldom(self.0.as_ref().filter(|all| !all.is_blank()).cloned())
    }
}
impl<T: Blank> Deref for Seldom<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        self.0.as_deref().unwrap_or_else(|| T::blank())
    }
}
impl<T: Blank> DerefMut for Seldom<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        self.0.get_or_insert_default()
    }
}
impl<T: Blank + PartialEq> PartialEq for Seldom<T> {
    fn eq(&self, o: &Seldom<T>) -> bool {
        **self == **o || self.is_blank() && o.is_blank()
    }
}
impl<T: Blank + Eq> Eq for Seldom<T> {}
impl<T: Blank + std::fmt::Debug> std::fmt::Debug for Seldom<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}
impl<T: Blank> From<T> for Seldom<T> {
    fn from(all: T) -> Seldom<T> {
        Seldom((!all.is_blank()).then(|| Box::new(all)))
    }
}

impl<'a, T: Blank> IntoIterator for &'a Seldom<T>
where
    &'a T: IntoIterator,
{
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        (**self).into_iter()
    }
}
impl<T> Seldom<T> {
    pub const NOTHING: Seldom<T> = Seldom(None);
}
impl Seldom<BitSet> {
    #[inline]
    pub fn remove(&mut self, i: usize) {
        if let Some(all) = &mut self.0 {
            all.remove(i);
        }
    }
}
impl<K: Eq + std::hash::Hash + 'static, V: 'static> Seldom<FxHashMap<K, V>> {
    pub fn retain(&mut self, stays: impl FnMut(&K, &mut V) -> bool) {
        if let Some(all) = &mut self.0 {
            all.retain(stays);
        }
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().flat_map(|all| all.values_mut())
    }
    pub fn clear(&mut self) {
        self.0 = None;
    }
}

#[derive(Clone)]
pub enum Bits {
    One(u64),
    Many(Box<BitSet>),
}
impl Default for Bits {
    fn default() -> Bits {
        Bits::One(0)
    }
}
impl Bits {
    fn words(&self) -> &[u64] {
        let words = match self {
            Bits::One(word) => std::slice::from_ref(word),
            Bits::Many(all) => &all.words,
        };
        let used = words.iter().rposition(|w| *w != 0).map_or(0, |last| last + 1);
        &words[..used]
    }
    #[inline]
    pub fn contains(&self, i: usize) -> bool {
        match self {
            Bits::One(word) => i < 64 && word >> i & 1 != 0,
            Bits::Many(all) => all.contains(i),
        }
    }
    #[inline]
    pub fn insert(&mut self, i: usize) {
        match self {
            Bits::One(word) if i < 64 => *word |= 1 << i,
            Bits::One(word) => {
                let mut all = BitSet { words: vec![*word] };
                all.insert(i);
                *self = Bits::Many(Box::new(all));
            }
            Bits::Many(all) => _ = all.insert(i),
        }
    }
    #[inline]
    pub fn remove(&mut self, i: usize) {
        match self {
            Bits::One(word) if i < 64 => *word &= !(1 << i),
            Bits::One(_) => {}
            Bits::Many(all) => all.remove(i),
        }
    }
}
impl PartialEq for Bits {
    fn eq(&self, o: &Bits) -> bool {
        self.words() == o.words()
    }
}
impl Eq for Bits {}
impl std::fmt::Debug for Bits {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.words().fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_set_of_few_holds_what_a_set_of_many_holds() {
        assert_eq!(size_of::<Bits>(), 16);
        let mut x = 1u64;
        for most in [60, 64, 65, 300] {
            let (mut few, mut many) = (Bits::default(), BitSet::default());
            for round in 0..400 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let i = (x >> 33) as usize % most;
                if round % 3 == 2 {
                    few.remove(i);
                    many.remove(i);
                } else {
                    few.insert(i);
                    many.insert(i);
                }
                assert!((0..310).all(|i| few.contains(i) == many.contains(i)));
            }
            (0..most).for_each(|i| few.remove(i));
            assert!(few == Bits::default());
        }
    }

    #[test]
    fn what_is_empty_takes_one_word() {
        assert_eq!((size_of::<Seldom<BitSet>>(), size_of::<Seldom<FxHashMap<u32, u32>>>()), (8, 8));
        let (mut set, mut map) = (Seldom::<BitSet>::default(), Seldom::<FxHashMap<u32, Vec<u8>>>::default());
        assert!(!set.contains(3) && set.iter().next().is_none() && map.get(&1).is_none() && set.0.is_none() && map.0.is_none());
        set.remove(3);
        map.retain(|_, _| false);
        assert!(map.values_mut().next().is_none() && set.0.is_none() && map.0.is_none());
        set.insert(3);
        map.entry(1).or_default().push(7);
        assert!(set.contains(3) && map[&1] == [7] && set != Seldom::default() && Seldom::from(BitSet::default()).0.is_none());
        set.remove(3);
        assert!(set.0.is_some() && set == Seldom::default() && set.clone().0.is_none());
        assert!(Seldom::<BitSet>::default().iter().next().is_none());
    }
}
