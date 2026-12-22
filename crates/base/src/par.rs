
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

struct Job {
    f: *const (dyn Fn(usize) + Sync),
    next: AtomicUsize,
    n: usize,
    grain: usize,
    active: AtomicUsize,
    panicked: AtomicBool,
}
unsafe impl Send for Job {}
unsafe impl Sync for Job {}
impl Job {
    fn run(&self) {
        loop {
            let s = self.next.fetch_add(self.grain, Ordering::Relaxed);
            if s >= self.n {
                return;
            }
            let f = unsafe { &*self.f };
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                for i in s..(s + self.grain).min(self.n) {
                    f(i)
                }
            }));
            if r.is_err() {
                self.panicked.store(true, Ordering::Relaxed);
                self.next.store(self.n, Ordering::Relaxed);
            }
        }
    }
}

struct PoolState {
    jobs: Mutex<Vec<Arc<Job>>>,
    wake: Condvar,
    done: Condvar,
}
static POOL: OnceLock<&'static PoolState> = OnceLock::new();
static THREADS: AtomicUsize = AtomicUsize::new(0);
thread_local!(static IN_POOL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

pub fn set_threads(n: usize) {
    THREADS.store(n.max(1), Ordering::Relaxed);
}
pub fn threads() -> usize {
    match THREADS.load(Ordering::Relaxed) {
        0 => {
            let n = std::thread::available_parallelism().map_or(1, |n| n.get());
            THREADS.store(n, Ordering::Relaxed);
            n
        }
        n => n,
    }
}

fn pool() -> &'static PoolState {
    POOL.get_or_init(|| {
        let p: &'static PoolState = Box::leak(Box::new(PoolState {
            jobs: Mutex::new(vec![]),
            wake: Condvar::new(),
            done: Condvar::new(),
        }));
        for _ in 1..threads() {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || {
                    IN_POOL.set(true);
                    let mut jobs = p.jobs.lock().unwrap();
                    loop {
                        let Some(job) = jobs.iter().find(|j| j.next.load(Ordering::Relaxed) < j.n).cloned() else {
                            jobs = p.wake.wait(jobs).unwrap();
                            continue;
                        };
                        job.active.fetch_add(1, Ordering::Relaxed);
                        drop(jobs);
                        job.run();
                        jobs = p.jobs.lock().unwrap();
                        job.active.fetch_sub(1, Ordering::Release);
                        p.done.notify_all();
                    }
                })
                .expect("spawn worker");
        }
        p
    })
}

pub fn par_for(n: usize, grain: usize, f: impl Fn(usize) + Sync) {
    let grain = grain.max(1);
    if n <= grain || threads() == 1 || IN_POOL.get() {
        return (0..n).for_each(f);
    }
    let p = pool();
    let fr: &(dyn Fn(usize) + Sync) = &f;
    let job = Arc::new(Job {
        f: unsafe { std::mem::transmute::<*const (dyn Fn(usize) + Sync + '_), *const (dyn Fn(usize) + Sync)>(fr) },
        next: AtomicUsize::new(0),
        n,
        grain,
        active: AtomicUsize::new(0),
        panicked: AtomicBool::new(false),
    });
    p.jobs.lock().unwrap().push(job.clone());
    p.wake.notify_all();
    IN_POOL.set(true);
    job.run();
    IN_POOL.set(false);
    let mut jobs = p.jobs.lock().unwrap();
    jobs.retain(|j| !Arc::ptr_eq(j, &job));
    while job.active.load(Ordering::Acquire) != 0 {
        jobs = p.done.wait(jobs).unwrap();
    }
    drop(jobs);
    if job.panicked.load(Ordering::Relaxed) {
        panic!("a parallel job panicked");
    }
}

pub fn par_map<T: Send>(n: usize, grain: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    struct Out<T>(*mut std::mem::MaybeUninit<T>);
    unsafe impl<T: Send> Sync for Out<T> {}
    let mut v: Vec<std::mem::MaybeUninit<T>> = Vec::with_capacity(n);
    let out = Out(v.as_mut_ptr());
    let o = &out;
    par_for(n, grain, |i| unsafe { (*o.0.add(i)).write(f(i)); });
    unsafe {
        v.set_len(n);
        std::mem::transmute::<Vec<std::mem::MaybeUninit<T>>, Vec<T>>(v)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn map() {
        for _ in 0..200 {
            let v = super::par_map(1000, 7, |i| i * 2);
            assert!(v.iter().enumerate().all(|(i, x)| *x == i * 2));
        }
    }

    #[test]
    fn callers_on_several_threads_share_the_workers() {
        std::thread::scope(|s| {
            for caller in 0..6 {
                s.spawn(move || {
                    for round in 0..300 {
                        let v = super::par_map(97, 1 + round % 5, |i| i * caller);
                        assert!(v.iter().enumerate().all(|(i, x)| *x == i * caller));
                    }
                });
            }
        });
    }

    #[test]
    fn a_panic_reaches_only_its_own_caller() {
        std::thread::scope(|s| {
            s.spawn(|| {
                for _ in 0..50 {
                    assert!(std::panic::catch_unwind(|| super::par_for(64, 1, |i| assert_ne!(i, 40))).is_err());
                }
            });
            s.spawn(|| {
                for _ in 0..200 {
                    super::par_for(64, 1, |i| assert_ne!(i, 64));
                }
            });
        });
    }
}
