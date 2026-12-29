use crate::FxHashSet;
use std::hash::Hash;

const FEW: usize = 32;

pub struct Met<T> {
    few: Vec<T>,
    many: FxHashSet<T>,
}
impl<T: Eq + Hash> Met<T> {
    pub fn none() -> Met<T> {
        Met { few: vec![], many: FxHashSet::default() }
    }
    pub fn is_new(&mut self, x: T) -> bool {
        if !self.many.is_empty() {
            return self.many.insert(x);
        }
        if self.few.contains(&x) {
            return false;
        }
        self.few.push(x);
        if self.few.len() > FEW {
            self.many.extend(self.few.drain(..));
        }
        true
    }
}

pub struct Walk<T> {
    all: Vec<T>,
    known: FxHashSet<T>,
    next: usize,
}
impl<T: Copy + Eq + Hash> Walk<T> {
    pub fn from(first: impl IntoIterator<Item = T>) -> Walk<T> {
        let mut walk = Walk { all: vec![], known: FxHashSet::default(), next: 0 };
        walk.extend(first);
        walk
    }
    pub fn add(&mut self, x: T) {
        if self.all.len() < FEW {
            if !self.all.contains(&x) {
                self.all.push(x);
            }
            return;
        }
        if self.known.is_empty() {
            self.known.extend(self.all.iter().copied());
        }
        if self.known.insert(x) {
            self.all.push(x);
        }
    }
    pub fn into_all(self) -> Vec<T> {
        self.all
    }
}
impl<T: Copy + Eq + Hash> Extend<T> for Walk<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, more: I) {
        more.into_iter().for_each(|x| self.add(x));
    }
}
impl<T: Copy> Iterator for Walk<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        let x = self.all.get(self.next).copied();
        self.next += x.is_some() as usize;
        x
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_is_met_once_however_many_there_are() {
        for n in [1u32, 30, 31, 32, 33, 400] {
            let mut walk = Walk::from([0, 0]);
            let (mut met, mut known) = (vec![], Met::none());
            while let Some(x) = walk.next() {
                met.push(x);
                assert!(known.is_new(x) && !known.is_new(x) && !known.is_new(0));
                walk.extend([x, x / 2, (x + 1).min(n)]);
            }
            assert_eq!(met, (0..=n).collect::<Vec<_>>());
            assert_eq!(walk.into_all(), met);
        }
    }
}
