use dream_base::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Set(pub u32);
impl Set {
    pub const EMPTY: Set = Set(0);
    #[inline]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy)]
struct Range {
    start: u32,
    len: u32,
    next: u32,
}

pub struct Sets {
    data: Vec<u32>,
    ranges: Vec<Range>,
    interned: FxHashMap<u64, u32>,
    unions: FxHashMap<(u32, u32), Set>,
    scratch: Vec<u32>,
}
impl Default for Sets {
    fn default() -> Self {
        let mut s = Sets { data: vec![], ranges: vec![], interned: FxHashMap::default(), unions: FxHashMap::default(), scratch: vec![] };
        s.clear();
        s
    }
}

fn hash(items: &[u32]) -> u64 {
    items.iter().fold(items.len() as u64, |h, x| (h ^ *x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29))
}

impl Sets {
    pub fn clear(&mut self) {
        self.data.clear();
        self.ranges.clear();
        self.ranges.push(Range { start: 0, len: 0, next: 0 });
        self.interned.clear();
        self.unions.clear();
    }
    #[inline]
    pub fn get(&self, s: Set) -> &[u32] {
        let r = self.ranges[s.0 as usize];
        &self.data[r.start as usize..(r.start + r.len) as usize]
    }
    pub fn intern(&mut self, sorted: &[u32]) -> Set {
        if sorted.is_empty() {
            return Set::EMPTY;
        }
        debug_assert!(sorted.is_sorted_by(|a, b| a < b));
        let head = self.interned.entry(hash(sorted)).or_insert(0);
        let mut i = *head;
        while i != 0 {
            let r = self.ranges[i as usize];
            if self.data[r.start as usize..(r.start + r.len) as usize] == *sorted {
                return Set(i);
            }
            i = r.next;
        }
        let id = self.ranges.len() as u32;
        self.ranges.push(Range { start: self.data.len() as u32, len: sorted.len() as u32, next: *head });
        self.data.extend_from_slice(sorted);
        *head = id;
        Set(id)
    }
    pub fn one(&mut self, x: u32) -> Set {
        self.intern(&[x])
    }
    #[inline]
    pub fn union(&mut self, a: Set, b: Set) -> Set {
        if a == b || b.is_empty() {
            return a;
        }
        if a.is_empty() {
            return b;
        }
        self.union_slow(a, b)
    }
    fn union_slow(&mut self, a: Set, b: Set) -> Set {
        let key = (a.0.min(b.0), a.0.max(b.0));
        if let Some(s) = self.unions.get(&key) {
            return *s;
        }
        let mut out = std::mem::take(&mut self.scratch);
        out.clear();
        let (x, y) = (self.get(a), self.get(b));
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            let (p, q) = (x[i], y[j]);
            out.push(p.min(q));
            i += (p <= q) as usize;
            j += (q <= p) as usize;
        }
        out.extend_from_slice(&x[i..]);
        out.extend_from_slice(&y[j..]);
        let s = self.intern(&out);
        self.scratch = out;
        self.unions.insert(key, s);
        s
    }
    pub fn filter(&mut self, s: Set, mut keep: impl FnMut(u32) -> bool) -> Set {
        if s.is_empty() {
            return s;
        }
        let mut out = std::mem::take(&mut self.scratch);
        out.clear();
        out.extend(self.get(s).iter().copied().filter(|x| keep(*x)));
        let r = if out.len() == self.get(s).len() { s } else { self.intern(&out) };
        self.scratch = out;
        r
    }
    pub fn without(&mut self, a: Set, b: Set) -> Set {
        if a == b || a.is_empty() || b.is_empty() {
            return if a == b { Set::EMPTY } else { a };
        }
        let mut out = std::mem::take(&mut self.scratch);
        out.clear();
        let y = self.get(b);
        out.extend(self.get(a).iter().copied().filter(|x| y.binary_search(x).is_err()));
        let r = self.intern(&out);
        self.scratch = out;
        r
    }
    pub fn intersect(&mut self, a: Set, b: Set) -> Set {
        if a == b || a.is_empty() || b.is_empty() {
            return if a == b { a } else { Set::EMPTY };
        }
        let mut out = std::mem::take(&mut self.scratch);
        out.clear();
        let y = self.get(b);
        out.extend(self.get(a).iter().copied().filter(|x| y.binary_search(x).is_ok()));
        let r = self.intern(&out);
        self.scratch = out;
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn algebra() {
        let mut s = Sets::default();
        let (a, b) = (s.intern(&[1, 3, 5]), s.intern(&[2, 3]));
        let u = s.union(a, b);
        assert_eq!(s.get(u), [1, 2, 3, 5]);
        assert_eq!(s.union(b, a), u);
        assert_eq!(s.union(u, a), u);
        let i = s.intersect(a, b);
        assert_eq!(s.get(i), [3]);
        assert_eq!(s.one(3), i);
        assert_eq!(s.filter(u, |x| x > 2), s.intern(&[3, 5]));
        assert_eq!(s.filter(u, |x| x > 9), Set::EMPTY);
    }
}
