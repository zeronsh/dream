pub type At = (u32, i64);

pub trait Packed: Copy {
    type As: Copy + PartialEq;
    fn pack(self) -> Self::As;
    fn unpack(_: Self::As) -> Self;
}

pub struct Places<T: Packed> {
    keys: Vec<u128>,
    held: Vec<T::As>,
}

impl<T: Packed> Clone for Places<T> {
    fn clone(&self) -> Places<T> {
        Places { keys: self.keys.clone(), held: self.held.clone() }
    }
    fn clone_from(&mut self, o: &Places<T>) {
        self.keys.clone_from(&o.keys);
        self.held.clone_from(&o.held);
    }
}

const MIDDLE: u64 = 1 << 63;

fn key((base, off): At) -> u128 {
    (base as u128) << 64 | (off as u64 ^ MIDDLE) as u128
}
fn at(key: u128) -> At {
    ((key >> 64) as u32, (key as u64 ^ MIDDLE) as i64)
}

impl<T: Packed> Places<T> {
    pub fn new() -> Places<T> {
        Places { keys: vec![], held: vec![] }
    }
    pub fn get(&self, k: At) -> Option<T> {
        self.keys.binary_search(&key(k)).ok().map(|i| T::unpack(self.held[i]))
    }
    pub fn insert(&mut self, k: At, v: T) {
        match self.keys.binary_search(&key(k)) {
            Ok(i) => self.held[i] = v.pack(),
            Err(i) => {
                self.keys.insert(i, key(k));
                self.held.insert(i, v.pack());
            }
        }
    }
    pub fn remove(&mut self, k: At) {
        if let Ok(i) = self.keys.binary_search(&key(k)) {
            self.keys.remove(i);
            self.held.remove(i);
        }
    }
    pub fn cut_below(&mut self, (base, end): At) {
        let first = self.keys.partition_point(|x| *x < key((base, i64::MIN)));
        let last = self.keys.partition_point(|x| *x < key((base, end)));
        self.keys.drain(first..last);
        self.held.drain(first..last);
    }
    pub fn from(&self, (base, start): At) -> impl Iterator<Item = (At, T)> + '_ {
        let first = self.keys.partition_point(|x| *x < key((base, start)));
        self.keys[first..].iter().zip(&self.held[first..]).map(|(k, v)| (at(*k), T::unpack(*v))).take_while(move |x| x.0.0 == base)
    }
    pub fn change(&mut self, by: impl Fn(&mut T)) {
        for x in &mut self.held {
            let mut v = T::unpack(*x);
            by(&mut v);
            *x = v.pack();
        }
    }
    pub fn meet(&mut self, o: &Places<T>, both: impl Fn(Option<T>, Option<T>) -> Option<T>) -> bool {
        let both = |a: Option<T::As>, b: Option<T::As>| both(a.map(T::unpack), b.map(T::unpack)).map(T::pack);
        if self.keys == o.keys {
            let mut changed = false;
            let mut gone = vec![];
            for (i, (a, b)) in self.held.iter_mut().zip(&o.held).enumerate().filter(|x| x.1.0 != x.1.1) {
                match both(Some(*a), Some(*b)) {
                    Some(met) => {
                        changed |= met != *a;
                        *a = met;
                    }
                    None => gone.push(i),
                }
            }
            gone.iter().rev().for_each(|i| {
                self.keys.remove(*i);
                self.held.remove(*i);
            });
            return changed || !gone.is_empty();
        }
        let mut met = Places::<T> { keys: Vec::with_capacity(self.keys.len()), held: Vec::with_capacity(self.keys.len()) };
        let (mut i, mut j) = (0, 0);
        while let Some(k) = [self.keys.get(i), o.keys.get(j)].into_iter().flatten().min().copied() {
            let (is_here, is_there) = (self.keys.get(i) == Some(&k), o.keys.get(j) == Some(&k));
            if let Some(v) = both(is_here.then(|| self.held[i]), is_there.then(|| o.held[j])) {
                met.keys.push(k);
                met.held.push(v);
            }
            i += is_here as usize;
            j += is_there as usize;
        }
        let changed = met.keys != self.keys || met.held != self.held;
        *self = met;
        changed
    }
}
