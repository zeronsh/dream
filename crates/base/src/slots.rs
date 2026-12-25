use crate::alloc::apart;
use crate::lock::Lock;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::OnceLock;

const CHUNK: usize = 32;

type Chunk<T> = Box<[OnceLock<T>]>;

type Chunks<T> = Box<[OnceLock<Chunk<T>>]>;

fn chunks<T>(n: usize) -> Chunks<T> {
    (0..n).map(|_| OnceLock::new()).collect()
}

pub struct Slots<T> {
    many: usize,
    chunks: OnceLock<Chunks<T>>,
}
impl<T> Slots<T> {
    pub fn new(len: usize) -> Slots<T> {
        Slots { many: len.div_ceil(CHUNK), chunks: OnceLock::new() }
    }
    pub fn len(&self) -> usize {
        self.many * CHUNK
    }
    pub fn is_empty(&self) -> bool {
        self.many == 0
    }
    pub fn grow(&mut self, len: usize) {
        let many = len.div_ceil(CHUNK);
        if many <= self.many {
            return;
        }
        self.many = many;
        if let Some(old) = self.chunks.take() {
            let mut all = old.into_vec();
            all.resize_with(many, OnceLock::new);
            self.chunks = OnceLock::from(all.into_boxed_slice());
        }
    }
    #[inline]
    fn slot(&self, i: usize) -> &OnceLock<T> {
        let all = self.chunks.get_or_init(|| chunks(self.many));
        &all[i / CHUNK].get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect())[i % CHUNK]
    }
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        self.chunks.get()?[i / CHUNK].get()?[i % CHUNK].get()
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
        if let Some(chunk) = self.chunks.get_mut().and_then(|all| all[i / CHUNK].get_mut()) {
            chunk[i % CHUNK] = OnceLock::from(value);
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = (usize, &T)> {
        let filled = self.chunks.get().into_iter().flatten().enumerate().filter_map(|(c, chunk)| Some((c, chunk.get()?)));
        filled.flat_map(|(c, chunk)| chunk.iter().enumerate().filter_map(move |(i, s)| Some((c * CHUNK + i, s.get()?))))
    }
}

struct Table<T: 'static> {
    of: usize,
    slots: Box<[AtomicPtr<T>]>,
}
impl<T> Table<T> {
    fn leaked(of: usize, len: usize) -> &'static Table<T> {
        apart(|| {
            let empty = vec![0usize; len].leak();
            let slots = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(empty.as_mut_ptr().cast(), len)) };
            Box::leak(Box::new(Table { of, slots }))
        })
    }
}

pub struct Opened<T: 'static> {
    first: OnceLock<&'static Table<T>>,
    others: Lock<Vec<&'static Table<T>>>,
}
impl<T> Opened<T> {
    pub const fn new() -> Opened<T> {
        Opened { first: OnceLock::new(), others: Lock::new(vec![]) }
    }
    #[inline]
    pub fn get(&'static self, of: usize, len: usize, i: usize, make: impl FnOnce() -> T) -> &'static T {
        let table = self.first.get_or_init(|| Table::leaked(of, len));
        let table = if table.of == of { table } else { self.of_another(of, len) };
        let open = table.slots[i].load(Ordering::Acquire);
        if open.is_null() { Opened::open(&table.slots[i], make) } else { unsafe { &*open } }
    }
    #[cold]
    fn open(slot: &'static AtomicPtr<T>, make: impl FnOnce() -> T) -> &'static T {
        let made = apart(|| Box::into_raw(Box::new(make())));
        match slot.compare_exchange(null_mut(), made, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => unsafe { &*made },
            Err(earlier) => unsafe { &*earlier },
        }
    }
    #[cold]
    fn of_another(&self, of: usize, len: usize) -> &'static Table<T> {
        let mut others = self.others.lock();
        if let Some(o) = others.iter().find(|o| o.of == of) {
            return o;
        }
        let table = Table::leaked(of, len);
        apart(|| others.push(table));
        table
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_opened_stays_the_same_for_all_threads() {
        static OPENED: Opened<String> = Opened::new();
        let get = |of: usize, i: usize| OPENED.get(of, 100, i, || format!("{of} {i}"));
        let all = || (0..300).map(|n| get(n / 100 + 1, n % 100)).collect::<Vec<_>>();
        let seen: Vec<Vec<&String>> = std::thread::scope(|s| [(); 8].map(|_| s.spawn(all)).into_iter().map(|t| t.join().unwrap()).collect());
        assert!(seen.iter().all(|s| s.iter().zip(&seen[0]).all(|(a, b)| std::ptr::eq(*a, *b))));
        assert_eq!((&**seen[0][99], &**seen[0][299]), ("1 99", "3 99"));
    }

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
