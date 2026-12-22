use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

const NONE: u32 = u32::MAX;

#[derive(Default)]
struct FastHasher(u64);

impl Hasher for FastHasher {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        let wide = (x ^ 0x9e3779b97f4a7c15) as u128 * 0x8bb84b93962eacc9;
        self.0 = wide as u64 ^ (wide >> 64) as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

struct Entry {
    key: u64,
    value: u64,
    before: u32,
    after: u32,
}

struct Lru {
    entries: Vec<Entry>,
    places: HashMap<u64, u32, BuildHasherDefault<FastHasher>>,
    capacity: usize,
    newest: u32,
    oldest: u32,
}

impl Lru {
    fn new(capacity: usize) -> Lru {
        Lru { entries: Vec::with_capacity(capacity), places: HashMap::with_capacity_and_hasher(capacity, Default::default()), capacity, newest: NONE, oldest: NONE }
    }
    fn unlink(&mut self, at: u32) {
        let Entry { before, after, .. } = self.entries[at as usize];
        if before == NONE { self.newest = after } else { self.entries[before as usize].after = after }
        if after == NONE { self.oldest = before } else { self.entries[after as usize].before = before }
    }
    fn link_newest(&mut self, at: u32) {
        self.entries[at as usize].before = NONE;
        self.entries[at as usize].after = self.newest;
        if self.newest == NONE { self.oldest = at } else { self.entries[self.newest as usize].before = at }
        self.newest = at;
    }
    fn get(&mut self, key: u64) -> Option<u64> {
        let at = *self.places.get(&key)?;
        if at != self.newest {
            self.unlink(at);
            self.link_newest(at);
        }
        Some(self.entries[at as usize].value)
    }
    fn put(&mut self, key: u64, value: u64) {
        if let Some(&at) = self.places.get(&key) {
            self.entries[at as usize].value = value;
            self.unlink(at);
            self.link_newest(at);
            return;
        }
        let entry = Entry { key, value, before: NONE, after: NONE };
        let mut at = self.entries.len() as u32;
        if self.entries.len() == self.capacity {
            at = self.oldest;
            self.unlink(at);
            self.places.remove(&self.entries[at as usize].key);
            self.entries[at as usize] = entry;
        } else {
            self.entries.push(entry);
        }
        self.places.insert(key, at);
        self.link_newest(at);
    }
}

fn main() {
    let count = std::env::args().nth(1).map_or(5000000, |a| a.parse::<usize>().unwrap());
    let mut cache = Lru::new(20000);
    let mut state = 3u64;
    let (mut hits, mut sum) = (0u64, 0u64);
    for i in 0..count {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let wide = (state >> 33) % 100000;
        let key = wide * wide / 100000;
        if let Some(v) = cache.get(key) {
            hits += 1;
            sum = sum.wrapping_add(v);
        } else {
            cache.put(key, i as u64);
        }
    }
    println!("{hits} {sum}");
}
