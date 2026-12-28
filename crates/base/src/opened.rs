use std::marker::PhantomData;
use std::ptr::null_mut;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicPtr, Ordering};

pub struct Opened<T> {
    at: AtomicPtr<T>,
    owns: PhantomData<OnceLock<Box<T>>>,
}
impl<T> Opened<T> {
    pub fn new() -> Opened<T> {
        Opened { at: AtomicPtr::new(null_mut()), owns: PhantomData }
    }
    #[inline]
    pub fn get(&self) -> Option<&T> {
        unsafe { self.at.load(Ordering::Acquire).as_ref() }
    }
    pub fn get_mut(&mut self) -> Option<&mut T> {
        unsafe { self.at.get_mut().as_mut() }
    }
    pub fn take(&mut self) -> Option<Box<T>> {
        let open = std::mem::replace(self.at.get_mut(), null_mut());
        (!open.is_null()).then(|| unsafe { Box::from_raw(open) })
    }
    #[cold]
    #[inline(never)]
    pub fn get_or_make(&self, make: impl FnOnce() -> T) -> &T {
        if let Some(open) = self.get() {
            return open;
        }
        let made = Box::into_raw(Box::new(make()));
        match self.at.compare_exchange(null_mut(), made, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => unsafe { &*made },
            Err(earlier) => unsafe {
                drop(Box::from_raw(made));
                &*earlier
            },
        }
    }
}
impl<T> Default for Opened<T> {
    fn default() -> Opened<T> {
        Opened::new()
    }
}
impl<T> Drop for Opened<T> {
    fn drop(&mut self) {
        self.take();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_threads_see_one_and_nothing_of_it_is_left_behind() {
        let mut opened: Opened<Vec<u32>> = Opened::new();
        for _ in 0..50 {
            let seen: Vec<usize> = std::thread::scope(|s| {
                let readers = [(); 8].map(|()| s.spawn(|| (std::ptr::from_ref(opened.get_or_make(|| (0..1000).collect())) as usize, opened.get().unwrap().iter().sum::<u32>())));
                readers.map(|r| r.join().unwrap()).map(|(at, sum)| at + (sum != 499_500) as usize).to_vec()
            });
            assert!(seen.iter().all(|s| *s == seen[0] && s % 8 == 0));
            opened.get_mut().unwrap().push(1);
            assert_eq!(opened.take().unwrap().len(), 1001);
            assert!(opened.get().is_none() && opened.at.get_mut().is_null());
        }
    }
}
