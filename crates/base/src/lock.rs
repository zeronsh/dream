#[cfg(target_os = "macos")]
mod kind {
    use std::cell::UnsafeCell;
    use std::ops::{Deref, DerefMut};
    use std::sync::atomic::{AtomicBool, Ordering};

    const LOOKS_BEFORE_GIVING_WAY: u32 = 100;

    pub struct Lock<T> {
        held: AtomicBool,
        value: UnsafeCell<T>,
    }
    unsafe impl<T: Send> Sync for Lock<T> {}

    pub struct Held<'l, T>(&'l Lock<T>);

    impl<T> Lock<T> {
        pub const fn new(value: T) -> Lock<T> {
            Lock { held: AtomicBool::new(false), value: UnsafeCell::new(value) }
        }
        #[inline]
        pub fn try_lock(&self) -> Option<Held<'_, T>> {
            self.held.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok().then(|| Held(self))
        }
        #[inline]
        pub fn lock(&self) -> Held<'_, T> {
            self.try_lock().unwrap_or_else(|| self.wait())
        }
        pub fn get_mut(&mut self) -> &mut T {
            self.value.get_mut()
        }
        #[cold]
        fn wait(&self) -> Held<'_, T> {
            loop {
                for _ in 0..LOOKS_BEFORE_GIVING_WAY {
                    if !self.held.load(Ordering::Relaxed)
                        && let Some(held) = self.try_lock()
                    {
                        return held;
                    }
                    std::hint::spin_loop();
                }
                std::thread::yield_now();
            }
        }
    }
    impl<T> Deref for Held<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            unsafe { &*self.0.value.get() }
        }
    }
    impl<T> DerefMut for Held<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            unsafe { &mut *self.0.value.get() }
        }
    }
    impl<T> Drop for Held<'_, T> {
        fn drop(&mut self) {
            self.0.held.store(false, Ordering::Release);
        }
    }
}

#[cfg(not(target_os = "macos"))]
mod kind {
    use std::sync::{Mutex, MutexGuard, TryLockError};

    pub struct Lock<T>(Mutex<T>);

    impl<T> Lock<T> {
        pub const fn new(value: T) -> Lock<T> {
            Lock(Mutex::new(value))
        }
        #[inline]
        pub fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
            match self.0.try_lock() {
                Ok(held) => Some(held),
                Err(TryLockError::Poisoned(e)) => Some(e.into_inner()),
                Err(TryLockError::WouldBlock) => None,
            }
        }
        #[inline]
        pub fn lock(&self) -> MutexGuard<'_, T> {
            self.0.lock().unwrap_or_else(|e| e.into_inner())
        }
        pub fn get_mut(&mut self) -> &mut T {
            self.0.get_mut().unwrap_or_else(|e| e.into_inner())
        }
    }
}

pub use kind::Lock;

impl<T: Default> Default for Lock<T> {
    fn default() -> Lock<T> {
        Lock::new(T::default())
    }
}
impl<T: Clone> Clone for Lock<T> {
    fn clone(&self) -> Lock<T> {
        Lock::new(self.lock().clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_allocator_and_what_lies_in_images_have_only_locks_that_never_allocate() {
        let of_std = ["Mutex", "RwLock", "Condvar", "LazyLock", "Barrier", "mpsc", "thread::park", "thread::current"];
        let files = [("alloc.rs", include_str!("alloc.rs")), ("image.rs", include_str!("image.rs")), ("slots.rs", include_str!("slots.rs")), ("symbol.rs", include_str!("symbol.rs")), ("ty.rs", include_str!("../../thir/src/ty.rs")), ("program.rs", include_str!("../../thir/src/program.rs"))];
        for (file, text) in files {
            let code = text.split("#[cfg(test)]").next().unwrap();
            let found: Vec<&str> = of_std.into_iter().filter(|name| code.contains(name)).collect();
            assert!(found.is_empty(), "{file} allocates or is written into images, on macOS {found:?} of std may allocate when it is first used, in memory that no image keeps: take `dream_base::lock::Lock`");
        }
    }

    #[test]
    fn one_thread_at_a_time_holds_a_lock() {
        const THREADS: usize = 4;
        const TURNS: usize = 20_000;
        static COUNT: Lock<(usize, usize)> = Lock::new((0, 0));
        std::thread::scope(|s| {
            for _ in 0..THREADS {
                s.spawn(|| {
                    for _ in 0..TURNS {
                        let mut count = COUNT.lock();
                        count.0 += 1;
                        count.1 += 1;
                        assert_eq!(count.0, count.1);
                    }
                });
            }
        });
        let held = COUNT.lock();
        assert_eq!(*held, (THREADS * TURNS, THREADS * TURNS));
        assert!(COUNT.try_lock().is_none());
        drop(held);
        assert!(COUNT.try_lock().is_some());
    }
}
