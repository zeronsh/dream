//! Data parallelism: a lazily started, process-wide worker pool with an atomic work index.
//! `par_for` runs inline when the job is small, so tiny builds never touch a thread.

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
            // Safety: `par_for` does not return while `active` > 0 or indices remain.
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
    job: Mutex<(u64, Option<Arc<Job>>)>,
    wake: Condvar,
    done: Condvar,
    busy: Mutex<()>,
}
static POOL: OnceLock<&'static PoolState> = OnceLock::new();
static THREADS: AtomicUsize = AtomicUsize::new(0);
thread_local!(static IN_POOL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

/// Caps worker threads (the CLI's `-j`). Call before the first `par_for`.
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
            job: Mutex::new((0, None)),
            wake: Condvar::new(),
            done: Condvar::new(),
            busy: Mutex::new(()),
        }));
        for _ in 1..threads() {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || {
                    IN_POOL.set(true);
                    let mut seen = 0;
                    loop {
                        let job = {
                            let mut g = p.job.lock().unwrap();
                            loop {
                                if g.0 != seen {
                                    seen = g.0;
                                    if let Some(j) = g.1.clone() {
                                        j.active.fetch_add(1, Ordering::Relaxed);
                                        break j;
                                    }
                                }
                                g = p.wake.wait(g).unwrap();
                            }
                        };
                        job.run();
                        let _g = p.job.lock().unwrap();
                        job.active.fetch_sub(1, Ordering::Release);
                        p.done.notify_all();
                    }
                })
                .expect("spawn worker");
        }
        p
    })
}

/// Calls `f(i)` for every `i < n`, in chunks of `grain`, on all threads. Nested calls run inline.
pub fn par_for(n: usize, grain: usize, f: impl Fn(usize) + Sync) {
    let grain = grain.max(1);
    if n <= grain || threads() == 1 || IN_POOL.get() {
        return (0..n).for_each(f);
    }
    let p = pool();
    let Ok(_busy) = p.busy.try_lock() else { return (0..n).for_each(f) };
    let fr: &(dyn Fn(usize) + Sync) = &f;
    let job = Arc::new(Job {
        // Safety: lifetime erased; see `Job::run`.
        f: unsafe { std::mem::transmute::<*const (dyn Fn(usize) + Sync + '_), *const (dyn Fn(usize) + Sync)>(fr) },
        next: AtomicUsize::new(0),
        n,
        grain,
        active: AtomicUsize::new(0),
        panicked: AtomicBool::new(false),
    });
    {
        let mut g = p.job.lock().unwrap();
        g.0 += 1;
        g.1 = Some(job.clone());
    }
    p.wake.notify_all();
    IN_POOL.set(true);
    job.run();
    IN_POOL.set(false);
    let mut g = p.job.lock().unwrap();
    g.1 = None;
    while job.active.load(Ordering::Acquire) != 0 {
        g = p.done.wait(g).unwrap();
    }
    drop(g);
    if job.panicked.load(Ordering::Relaxed) {
        panic!("a parallel job panicked");
    }
}

/// Parallel map preserving order.
pub fn par_map<T: Send>(n: usize, grain: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    struct Out<T>(*mut std::mem::MaybeUninit<T>);
    unsafe impl<T: Send> Sync for Out<T> {}
    let mut v: Vec<std::mem::MaybeUninit<T>> = Vec::with_capacity(n);
    let out = Out(v.as_mut_ptr());
    let o = &out;
    // Safety: each index is written exactly once, into reserved capacity.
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
}
