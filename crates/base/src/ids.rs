const FIRST: usize = 64;

#[derive(Clone, Default)]
pub struct Ids {
    slots: Vec<u64>,
    len: usize,
}
impl Ids {
    #[inline]
    pub fn find(&self, hash: u32, mut is: impl FnMut(u32) -> bool) -> Option<u32> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = hash as usize & mask;
        loop {
            let slot = *self.slots.get(at)?;
            if slot == 0 {
                return None;
            }
            if (slot >> 32) as u32 == hash && is(slot as u32 - 1) {
                return Some(slot as u32 - 1);
            }
            at = (at + 1) & mask;
        }
    }
    pub fn insert(&mut self, hash: u32, id: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            let slots = vec![0; (self.slots.len() * 2).max(FIRST)];
            let before = std::mem::replace(&mut self.slots, slots);
            before.into_iter().filter(|s| *s != 0).for_each(|s| self.put(s));
        }
        self.len += 1;
        self.put((hash as u64) << 32 | (id + 1) as u64);
    }
    fn put(&mut self, slot: u64) {
        let mask = self.slots.len() - 1;
        let mut at = (slot >> 32) as usize & mask;
        while self.slots[at] != 0 {
            at = (at + 1) & mask;
        }
        self.slots[at] = slot;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_are_found_under_the_hash_they_were_given() {
        let mut ids = Ids::default();
        let hash = |n: u32| n.wrapping_mul(0x9e37_79b9) >> (n % 3 * 12);
        assert_eq!(ids.find(0, |_| true), None);
        for n in 0..5000 {
            assert_eq!(ids.find(hash(n), |id| id == n), None);
            ids.insert(hash(n), n);
        }
        assert!((0..5000).all(|n| ids.find(hash(n), |id| id == n) == Some(n)));
        assert!((5000..9000).all(|n| ids.find(hash(n), |id| id == n).is_none()));
    }
}
