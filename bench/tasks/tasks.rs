use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::mpsc::{Sender, channel as line};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Instant;

const ROUNDS: usize = 2_000_000;

struct Loop { ready: Mutex<VecDeque<usize>>, thread: std::thread::Thread }
struct Named { id: usize, home: Arc<Loop> }
impl Wake for Named {
    fn wake(self: Arc<Self>) { self.wake_by_ref() }
    fn wake_by_ref(self: &Arc<Self>) {
        self.home.ready.lock().unwrap().push_back(self.id);
        if std::thread::current().id() != self.home.thread.id() { self.home.thread.unpark() }
    }
}
type Job = Pin<Box<dyn Future<Output = ()>>>;
struct Slot { job: Option<Job>, waker: Waker }
struct Executor { home: Arc<Loop>, slots: RefCell<Vec<Slot>>, free: RefCell<Vec<usize>>, alive: Cell<usize> }
impl Executor {
    fn new() -> Rc<Executor> {
        let home = Arc::new(Loop { ready: Mutex::default(), thread: std::thread::current() });
        Rc::new(Executor { home, slots: RefCell::default(), free: RefCell::default(), alive: Cell::new(0) })
    }
    fn spawn(&self, job: impl Future<Output = ()> + 'static) {
        let mut slots = self.slots.borrow_mut();
        let id = self.free.borrow_mut().pop().unwrap_or_else(|| {
            let id = slots.len();
            slots.push(Slot { job: None, waker: Waker::from(Arc::new(Named { id, home: self.home.clone() })) });
            id
        });
        slots[id].job = Some(Box::pin(job));
        self.alive.set(self.alive.get() + 1);
        self.home.ready.lock().unwrap().push_back(id);
    }
    fn run(&self) {
        while self.alive.get() > 0 {
            let Some(id) = self.home.ready.lock().unwrap().pop_front() else { std::thread::park(); continue };
            let (job, waker) = { let s = &mut self.slots.borrow_mut()[id]; (s.job.take(), s.waker.clone()) };
            let Some(mut job) = job else { continue };
            if job.as_mut().poll(&mut Context::from_waker(&waker)).is_pending() {
                self.slots.borrow_mut()[id].job = Some(job);
            } else {
                self.free.borrow_mut().push(id);
                self.alive.set(self.alive.get() - 1);
            }
        }
    }
}
async fn turn() {
    let mut done = false;
    poll_fn(|cx| if done { Poll::Ready(()) } else { done = true; cx.waker().wake_by_ref(); Poll::Pending }).await
}
struct Pipe<T> { items: VecDeque<T>, cap: usize, closed: bool, senders: VecDeque<Waker>, receivers: VecDeque<Waker> }
struct Channel<T>(Rc<RefCell<Pipe<T>>>);
impl<T> Clone for Channel<T> { fn clone(&self) -> Self { Channel(self.0.clone()) } }
impl<T> Channel<T> {
    fn new(cap: usize) -> Self { Channel(Rc::new(RefCell::new(Pipe { items: VecDeque::with_capacity(cap), cap, closed: false, senders: VecDeque::new(), receivers: VecDeque::new() }))) }
    async fn send(&self, x: T) {
        let mut x = Some(x);
        poll_fn(|cx| {
            let mut p = self.0.borrow_mut();
            if p.items.len() == p.cap { p.senders.push_back(cx.waker().clone()); return Poll::Pending }
            p.items.push_back(x.take().unwrap());
            if let Some(w) = p.receivers.pop_front() { w.wake() }
            Poll::Ready(())
        }).await
    }
    async fn receive(&self) -> Option<T> {
        poll_fn(|cx| {
            let mut p = self.0.borrow_mut();
            let Some(x) = p.items.pop_front() else {
                if p.closed { return Poll::Ready(None) }
                p.receivers.push_back(cx.waker().clone());
                return Poll::Pending;
            };
            if let Some(w) = p.senders.pop_front() { w.wake() }
            Poll::Ready(Some(x))
        }).await
    }
    fn close(&self) { let mut p = self.0.borrow_mut(); p.closed = true; p.receivers.drain(..).for_each(|w| w.wake()) }
}
struct Reply<T>(Rc<RefCell<(Option<T>, Option<Waker>)>>);
impl<T> Reply<T> {
    fn give(self, x: T) { let mut r = self.0.borrow_mut(); r.0 = Some(x); if let Some(w) = r.1.take() { w.wake() } }
}
fn report(name: &str, count: usize, start: Instant) { println!("{name:<28}{:>8.1} ns", start.elapsed().as_nanos() as f64 / count as f64) }

struct FarReply(Arc<Mutex<(Option<u64>, Option<Waker>)>>);
fn between_threads(name: &str, askers: usize) {
    let (to, from) = line::<(u64, FarReply)>();
    let start = Instant::now();
    let clerk = std::thread::spawn(move || {
        for (n, r) in from {
            let w = { let mut r = r.0.lock().unwrap(); r.0 = Some(n + 1); r.1.take() };
            if let Some(w) = w { w.wake() }
        }
    });
    let ex = Executor::new();
    for _ in 0..askers {
        let to: Sender<(u64, FarReply)> = to.clone();
        ex.spawn(async move {
            for i in 0..200_000 / askers {
                let r = Arc::new(Mutex::new((None, None)));
                to.send((i as u64, FarReply(r.clone()))).unwrap();
                poll_fn(|cx| { let mut r = r.lock().unwrap(); if r.0.is_some() { Poll::Ready(()) } else { r.1 = Some(cx.waker().clone()); Poll::Pending } }).await;
            }
        });
    }
    drop(to);
    ex.run();
    clerk.join().unwrap();
    report(name, 200_000, start);
}

fn main() {
    let ex = Executor::new();
    let start = Instant::now();
    for _ in 0..2 { ex.spawn(async { for _ in 0..ROUNDS { turn().await } }) }
    ex.run();
    report("switch", 2 * ROUNDS, start);

    let sum = Rc::new(Cell::new(0usize));
    let start = Instant::now();
    for i in 0..ROUNDS { let s = sum.clone(); ex.spawn(async move { s.set(s.get() + i) }); ex.run() }
    report("spawn and wait", ROUNDS, start);

    let start = Instant::now();
    for _ in 0..200 { for _ in 0..1000 { ex.spawn(turn()) } ex.run() }
    report("1000 tasks at once, each", 200_000, start);

    for cap in [1, 64] {
        let c = Channel::new(cap);
        let (a, b, s) = (c.clone(), c, sum.clone());
        let start = Instant::now();
        ex.spawn(async move { for i in 0..ROUNDS { a.send(i).await } a.close() });
        ex.spawn(async move { while let Some(x) = b.receive().await { s.set(s.get().wrapping_add(x)) } });
        ex.run();
        report(if cap == 1 { "channel, 1 place" } else { "channel, 64 places" }, ROUNDS, start);
    }

    let c: Channel<(u64, Reply<u64>)> = Channel::new(8);
    let (a, s) = (c.clone(), sum.clone());
    let start = Instant::now();
    ex.spawn(async move { while let Some((n, r)) = a.receive().await { r.give(n + 1) } });
    ex.spawn(async move {
        for i in 0..ROUNDS {
            let r = Rc::new(RefCell::new((None, None)));
            c.send((i as u64, Reply(r.clone()))).await;
            let x = poll_fn(|cx| { let mut r = r.borrow_mut(); match r.0.take() { Some(x) => Poll::Ready(x), None => { r.1 = Some(cx.waker().clone()); Poll::Pending } } }).await;
            s.set(s.get().wrapping_add(x as usize));
        }
        c.close();
    });
    ex.run();
    report("question and answer", ROUNDS, start);
    std::hint::black_box(sum.get());
    between_threads("answer, other thread, 1", 1);
    between_threads("answer, other thread, 64", 64);
}
