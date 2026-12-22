use std::sync::OnceLock;

const CHUNK: usize = 512;

pub struct Slots<T> {
    chunks: Vec<OnceLock<Box<[OnceLock<T>; CHUNK]>>>,
}
impl<T> Slots<T> {
    pub fn new(len: usize) -> Slots<T> {
        Slots { chunks: (0..len.div_ceil(CHUNK)).map(|_| OnceLock::new()).collect() }
    }
    #[inline]
    fn slot(&self, i: usize) -> &OnceLock<T> {
        &self.chunks[i / CHUNK].get_or_init(|| Box::new([const { OnceLock::new() }; CHUNK]))[i % CHUNK]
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
        let mut s = Slots::new(2 * CHUNK + 1);
        assert!(s.get(700).is_none() && s.set(700, 7) && !s.set(700, 8));
        assert_eq!((*s.get_or_init(700, || 9), *s.get_or_init(2 * CHUNK, || 10)), (7, 10));
        s.replace(3, 1);
        s.replace(700, 2);
        assert_eq!(s.iter().map(|(i, v)| (i, *v)).collect::<Vec<_>>(), [(3, 1), (700, 2), (2 * CHUNK, 10)]);
    }
}
