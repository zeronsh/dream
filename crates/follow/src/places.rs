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
    pub fn meet(&mut self, o: &Places<T>, both: impl Fn(At, Option<T>, Option<T>) -> Option<T>) -> bool {
        let both = |k: u128, a: Option<T::As>, b: Option<T::As>| both(at(k), a.map(T::unpack), b.map(T::unpack)).map(T::pack);
        const RUN: usize = 8;
        let (mut changed, mut gone, mut new) = (false, vec![], vec![]);
        let (mut i, mut j) = (0, 0);
        while i < self.keys.len() || j < o.keys.len() {
            let many = if self.keys[i..] == o.keys[j..] {
                self.keys.len() - i
            } else if self.keys[i..].first_chunk::<RUN>().is_some_and(|k| Some(k) == o.keys[j..].first_chunk()) {
                RUN
            } else {
                (i < self.keys.len() && self.keys.get(i) == o.keys.get(j)) as usize
            };
            if many > 0 {
                if self.held[i..i + many] != o.held[j..j + many] {
                    for (n, (a, b)) in self.held[i..i + many].iter_mut().zip(&o.held[j..j + many]).enumerate().filter(|x| x.1.0 != x.1.1) {
                        match both(self.keys[i + n], Some(*a), Some(*b)) {
                            Some(met) => {
                                changed |= met != *a;
                                *a = met;
                            }
                            None => gone.push(i + n),
                        }
                    }
                }
                (i, j) = (i + many, j + many);
            } else if let Some(k) = self.keys.get(i).filter(|k| o.keys.get(j).is_none_or(|l| *k < l)) {
                match both(*k, Some(self.held[i]), None) {
                    Some(met) => {
                        changed |= met != self.held[i];
                        self.held[i] = met;
                    }
                    None => gone.push(i),
                }
                i += 1;
            } else {
                new.extend(both(o.keys[j], None, Some(o.held[j])).map(|v| (o.keys[j], v)));
                j += 1;
            }
        }
        if !gone.is_empty() {
            let mut stay = vec![true; self.keys.len()];
            gone.iter().for_each(|i| stay[*i] = false);
            let mut at = stay.iter();
            self.keys.retain(|_| *at.next().unwrap());
            let mut at = stay.iter();
            self.held.retain(|_| *at.next().unwrap());
        }
        changed |= !gone.is_empty() || !new.is_empty();
        if !new.is_empty() {
            let mut met = Places::<T> { keys: Vec::with_capacity(self.keys.len() + new.len()), held: Vec::with_capacity(self.keys.len() + new.len()) };
            let mut from = 0;
            for (k, v) in new {
                let to = from + self.keys[from..].partition_point(|x| *x < k);
                met.keys.extend_from_slice(&self.keys[from..to]);
                met.held.extend_from_slice(&self.held[from..to]);
                met.keys.push(k);
                met.held.push(v);
                from = to;
            }
            met.keys.extend_from_slice(&self.keys[from..]);
            met.held.extend_from_slice(&self.held[from..]);
            *self = met;
        }
        changed
    }
}
