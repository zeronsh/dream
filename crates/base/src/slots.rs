use std::sync::OnceLock;

const CHUNK: usize = 32;

type Chunk<T> = Box<[OnceLock<T>]>;

pub struct Slots<T> {
    chunks: Vec<OnceLock<Chunk<T>>>,
}
impl<T> Slots<T> {
    pub fn new(len: usize) -> Slots<T> {
        Slots { chunks: (0..len.div_ceil(CHUNK)).map(|_| OnceLock::new()).collect() }
    }
    pub fn grow(&mut self, len: usize) {
        if len.div_ceil(CHUNK) > self.chunks.len() {
            self.chunks.resize_with(len.div_ceil(CHUNK), OnceLock::new);
        }
    }
    #[inline]
    fn slot(&self, i: usize) -> &OnceLock<T> {
        &self.chunks[i / CHUNK].get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect())[i % CHUNK]
    }
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        self.chunks[i / CHUNK].get()?[i % CHUNK].get()
    }
    #[inline]
    pub fn get_or_init(&self, i: usize, make: impl FnOnce() -> T) -> &T {
        self.slot(i).get_or_init(make)
    }
    pub fn set(&self, i: usize, value: T) -> bool {
        self.slot(i).set(value).is_ok()
    }
    pub fn replace(&mut self, i: usize, value: T) {
        self.slot(i);
        if let Some(chunk) = self.chunks[i / CHUNK].get_mut() {
            chunk[i % CHUNK] = OnceLock::from(value);
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = (usize, &T)> {
        let filled = self.chunks.iter().enumerate().filter_map(|(c, chunk)| Some((c, chunk.get()?)));
        filled.flat_map(|(c, chunk)| chunk.iter().enumerate().filter_map(move |(i, s)| Some((c * CHUNK + i, s.get()?))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slots_hold_the_first_value_they_get() {
        let mut s = Slots::new(4 * CHUNK + 1);
        let (middle, last) = (2 * CHUNK + 5, 4 * CHUNK);
        assert!(s.get(middle).is_none() && s.set(middle, 7) && !s.set(middle, 8));
        assert_eq!((*s.get_or_init(middle, || 9), *s.get_or_init(last, || 10)), (7, 10));
        s.replace(3, 1);
        s.replace(middle, 2);
        s.grow(1);
        assert_eq!(s.iter().map(|(i, v)| (i, *v)).collect::<Vec<_>>(), [(3, 1), (middle, 2), (last, 10)]);
        s.grow(9 * CHUNK);
        assert!(s.get(last) == Some(&10) && s.set(9 * CHUNK - 1, 4) && s.iter().count() == 4);
    }
}
