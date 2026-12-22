use super::graph::Components;
use dream_base::par;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};

struct Queue<'a> {
    comps: &'a Components,
    pending: Vec<AtomicU32>,
    left: AtomicUsize,
    stop: AtomicBool,
    ready: Mutex<Vec<u32>>,
    wake: Condvar,
}
impl Queue<'_> {
    fn next(&self) -> Option<u32> {
        let mut g = self.ready.lock().unwrap();
        loop {
            if self.stop.load(Ordering::Acquire) {
                return None;
            }
            if let Some(c) = g.pop() {
                return Some(c);
            }
            g = self.wake.wait(g).unwrap();
        }
    }
    fn finish(&self, c: u32) -> Option<u32> {
        let mut mine = None;
        let mut others = vec![];
        for &d in &self.comps.dependents[c as usize] {
            if self.pending[d as usize].fetch_sub(1, Ordering::AcqRel) == 1 {
                others.extend(mine.replace(d));
            }
        }
        let done = self.left.fetch_sub(1, Ordering::AcqRel) == 1;
        if done {
            self.stop.store(true, Ordering::Release);
        }
        if done || !others.is_empty() {
            self.ready.lock().unwrap().extend(others);
            self.wake.notify_all();
        }
        mine
    }
}

struct Abandon<'a, 'b>(&'a Queue<'b>);
impl Drop for Abandon<'_, '_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.stop.store(true, Ordering::Release);
            drop(self.0.ready.lock());
            self.0.wake.notify_all();
        }
    }
}

pub fn bottom_up(comps: &Components, run: impl Fn(usize) + Sync) {
    let n = comps.len();
    if n == 0 {
        return;
    }
    let ready: Vec<u32> = (0..n as u32).rev().filter(|c| comps.pending[*c as usize] == 0).collect();
    let q = Queue { comps, pending: comps.pending.iter().map(|p| AtomicU32::new(*p)).collect(), left: AtomicUsize::new(n), stop: AtomicBool::new(false), ready: Mutex::new(ready), wake: Condvar::new() };
    par::par_for(par::threads().min(n), 1, |_| {
        let _guard = Abandon(&q);
        while let Some(mut c) = q.next() {
            loop {
                run(c as usize);
                match q.finish(c) {
                    Some(next) => c = next,
                    None => break,
                }
            }
        }
    });
}
