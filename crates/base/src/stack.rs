use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, LazyLock, Mutex};
use std::thread::{Builder, JoinHandle, Scope, ScopedJoinHandle};

const MOST_STARTS: &str = "DREAM_THREADS_THAT_START";
static STARTS: AtomicUsize = AtomicUsize::new(0);
static ALLOWED: LazyLock<Option<usize>> = LazyLock::new(|| std::env::var(MOST_STARTS).ok()?.parse().ok());

fn may_start() -> std::io::Result<()> {
    match *ALLOWED {
        Some(most) if STARTS.fetch_add(1, Ordering::Relaxed) >= most => Err(std::io::ErrorKind::WouldBlock.into()),
        _ => Ok(()),
    }
}

pub fn start(builder: Builder, run: impl FnOnce() + Send + 'static) -> std::io::Result<JoinHandle<()>> {
    may_start()?;
    builder.spawn(run)
}

pub fn start_in<'s, T: Send + 's>(s: &'s Scope<'s, '_>, builder: Builder, run: impl FnOnce() -> T + Send + 's) -> std::io::Result<ScopedJoinHandle<'s, T>> {
    may_start()?;
    builder.spawn_scoped(s, run)
}

pub fn beside_or_here(run: impl FnOnce() + Send + 'static) {
    let place = Arc::new(Mutex::new(Some(run)));
    let theirs = place.clone();
    let take = |place: &Mutex<Option<_>>| place.lock().unwrap().take();
    if start(Builder::new(), move || take(&theirs).into_iter().for_each(|run| run())).is_err() {
        take(&place).into_iter().for_each(|run| run());
    }
}

pub fn on_a_thread<T: Send>(name: &str, size: usize, run: impl FnOnce() -> T + Send) -> T {
    let run = Mutex::new(Some(run));
    let work = || (run.lock().unwrap().take().unwrap())();
    let done = std::thread::scope(|s| start_in(s, Builder::new().name(name.into()).stack_size(size), work).ok().map(|t| t.join().unwrap_or_else(|why| resume_unwind(why))));
    done.unwrap_or_else(|| on_a_stack(size, work))
}

pub fn on_threads(name: &str, size: usize, most: usize, work: impl Fn() + Sync) {
    let has_one = std::thread::scope(|s| {
        let started: Vec<_> = (0..most).map_while(|_| start_in(s, Builder::new().name(name.into()).stack_size(size), &work).ok()).collect();
        let has_one = !started.is_empty();
        started.into_iter().for_each(|t| t.join().unwrap_or_else(|why| resume_unwind(why)));
        has_one
    });
    if !has_one && most > 0 {
        on_a_stack(size, work);
    }
}

pub fn on_a_stack<T>(size: usize, run: impl FnOnce() -> T) -> T {
    let mut run = Some(run);
    let mut done = None;
    let mut work = || done = Some(catch_unwind(AssertUnwindSafe(run.take().unwrap())));
    if !crate::system::on_a_stack(size, &mut work) {
        eprintln!("error: there is not enough memory for a stack of {} MB", size >> 20);
        crate::system::leave(1);
    }
    done.unwrap().unwrap_or_else(|why| resume_unwind(why))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SIZE: usize = 64 << 20;

    fn deep(n: usize) -> usize {
        let room = std::hint::black_box([n; 128]);
        if n == 0 { 0 } else { deep(n - 1) + room[n % 128] / n }
    }

    #[test]
    fn a_thread_goes_on_on_a_larger_stack() {
        let text = String::from("kept");
        let all: Vec<usize> = (1..4).map(|n| on_a_stack(SIZE, || deep(n * 10_000) + on_a_stack(SIZE, || deep(text.len())))).collect();
        assert_eq!(all, [10_004, 20_004, 30_004]);
    }

    #[test]
    fn a_panic_leaves_the_larger_stack() {
        let why = catch_unwind(|| on_a_stack(SIZE, || if deep(1000) == 1000 { std::panic::panic_any(7u8) })).unwrap_err();
        assert_eq!(why.downcast_ref(), Some(&7u8));
        assert_eq!(on_a_stack(SIZE, || deep(10)), 10);
    }

    #[test]
    fn work_runs_once_with_a_thread_and_without() {
        let ran = AtomicUsize::new(0);
        on_threads("work", SIZE, 3, || _ = ran.fetch_add(1, Ordering::Relaxed));
        assert_eq!((ran.into_inner(), on_a_thread("work", SIZE, || deep(5))), (3, 5));
    }
}
