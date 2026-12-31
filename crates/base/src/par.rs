use std::any::Any;
use std::cell::Cell;
use std::collections::BinaryHeap;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub const STACK_SIZE: usize = 128 << 20;
const WORTH_SHARING: usize = 100_000;
const WORTH_A_THREAD: usize = 400_000;
const SHARE: usize = 40_000;
const DEAR: usize = 100_000;

type Run<'a> = dyn Fn(&Team) + Sync + 'a;

#[derive(Clone, Copy)]
struct Posted(*const Run<'static>);
unsafe impl Send for Posted {}

struct Crew {
    id: usize,
    run: Posted,
    inherited: usize,
    invited: usize,
    joined: usize,
    active: usize,
    failure: Option<Box<dyn Any + Send>>,
}

struct Pool {
    crews: Vec<Crew>,
    founded: usize,
    idle: usize,
    spawned: usize,
    started: usize,
    leaving: usize,
}
impl Pool {
    fn crew(&mut self, id: usize) -> Option<&mut Crew> {
        self.crews.iter_mut().find(|c| c.id == id)
    }
    fn short_of_helpers(&mut self) -> Option<&mut Crew> {
        self.crews.iter_mut().find(|c| c.joined < c.invited)
    }
}

static POOL: Mutex<Pool> = Mutex::new(Pool { crews: vec![], founded: 0, idle: 0, spawned: 0, started: 0, leaving: 0 });
static WAKE: Condvar = Condvar::new();
static DONE: Condvar = Condvar::new();
static STARTED: Condvar = Condvar::new();
static STAFFED: AtomicBool = AtomicBool::new(false);
static THREADS: AtomicUsize = AtomicUsize::new(0);
thread_local!(static IN_POOL: Cell<bool> = const { Cell::new(false) });
thread_local!(static INHERITED: Cell<usize> = const { Cell::new(0) });
thread_local!(static URGENCY: Cell<usize> = const { Cell::new(0) });
thread_local!(static HANDS: Cell<Option<&'static dyn Hands>> = const { Cell::new(None) });

pub fn inherited() -> usize {
    INHERITED.get()
}
pub fn set_inherited(v: usize) {
    INHERITED.set(v);
}

pub fn set_urgency(v: usize) {
    URGENCY.set(v);
}

pub fn set_threads(n: usize) {
    THREADS.store(n.max(1), Ordering::Relaxed);
}
pub const JOBS: &str = "DREAM_JOBS";

pub fn jobs_of_the_environment() -> Result<Option<usize>, String> {
    let Some(value) = std::env::var_os(JOBS).filter(|v| !v.is_empty()) else { return Ok(None) };
    let count = value.to_str().and_then(|v| v.parse().ok()).filter(|n| *n > 0);
    count.map(Some).ok_or_else(|| format!("`{JOBS}` needs a positive number, not `{}`", value.display()))
}

pub fn threads() -> usize {
    match THREADS.load(Ordering::Relaxed) {
        0 => {
            let n = jobs_of_the_environment().ok().flatten().unwrap_or_else(crate::system::processors);
            THREADS.store(n, Ordering::Relaxed);
            n
        }
        n => n,
    }
}

pub fn fork() -> i32 {
    let _held = STARTED.wait_while(POOL.lock().unwrap(), |p| p.started < p.spawned).unwrap();
    crate::progress::wait_for_the_writer();
    let child = crate::image::hold_spare(|| crate::system::fork());
    if child == 0 {
        crate::progress::leave_it_to_the_parent();
        set_threads(1);
    }
    child
}

pub fn fork_or_say() -> std::io::Result<i32> {
    let child = fork();
    if child < 0 { Err(std::io::Error::last_os_error()) } else { Ok(child) }
}

pub fn on_large_stack<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    let inherited = inherited();
    let run = move || {
        set_inherited(inherited);
        crate::alloc::stays_until_the_end();
        run()
    };
    crate::stack::on_a_thread("main", STACK_SIZE, run)
}

fn rouse_one() {
    let mut p = POOL.lock().unwrap();
    if p.short_of_helpers().is_none() {
        return;
    }
    if p.idle > 0 {
        drop(p);
        WAKE.notify_one();
    } else if p.spawned + 1 < threads() {
        p.spawned += 1;
        drop(p);
        if !STAFFED.swap(true, Ordering::Relaxed) {
            crate::system::share_one_heap();
        }
        if crate::stack::start(std::thread::Builder::new().stack_size(STACK_SIZE), help).is_err() {
            POOL.lock().unwrap().spawned -= 1;
            STARTED.notify_all();
        }
    }
}

pub fn with_the_room_of_helpers<T>(mut start: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    const PATIENCE: Duration = Duration::from_millis(500);
    let mut asked: Option<Instant> = None;
    loop {
        match start() {
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && asked.is_none_or(|at| at.elapsed() < PATIENCE) => {
                if asked.is_none() && !let_helpers_leave() {
                    return Err(e);
                }
                asked.get_or_insert_with(Instant::now);
                std::thread::sleep(Duration::from_millis(1));
            }
            other => return other,
        }
    }
}

fn let_helpers_leave() -> bool {
    let mut p = POOL.lock().unwrap();
    p.leaving = p.spawned;
    WAKE.notify_all();
    p.leaving > 0
}

fn help() {
    IN_POOL.set(true);
    crate::alloc::stays_until_the_end();
    let mut p = POOL.lock().unwrap();
    p.started += 1;
    STARTED.notify_all();
    loop {
        let Some(crew) = p.short_of_helpers() else {
            if p.leaving > 0 {
                p.leaving -= 1;
                p.spawned -= 1;
                p.started -= 1;
                return;
            }
            p.idle += 1;
            p = WAKE.wait(p).unwrap();
            p.idle -= 1;
            continue;
        };
        crew.joined += 1;
        crew.active += 1;
        let (id, posted) = (crew.id, crew.run);
        set_inherited(crew.inherited);
        drop(p);
        crate::alloc::follow();
        rouse_one();
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { (*posted.0)(&Team { leads: false, id }) }));
        p = POOL.lock().unwrap();
        let crew = p.crew(id).expect("a crew stays until its helpers are done");
        if let Err(why) = result {
            crew.failure = Some(why);
        }
        crew.active -= 1;
        if crew.active == 0 {
            DONE.notify_all();
        }
    }
}

fn invite(crew: usize, helpers: usize) {
    let helpers = helpers.min(threads() - 1);
    let mut p = POOL.lock().unwrap();
    let Some(crew) = p.crew(crew).filter(|c| c.invited < helpers) else { return };
    crew.invited = helpers;
    drop(p);
    rouse_one();
}

pub struct Team {
    pub leads: bool,
    id: usize,
}
impl Team {
    pub fn invite(&self, helpers: usize) {
        invite(self.id, helpers);
    }
}

pub fn team(run: impl Fn(&Team) + Sync) {
    if threads() == 1 || IN_POOL.get() {
        return run(&Team { leads: true, id: 0 });
    }
    let shared: &Run = &run;
    let posted = Posted(unsafe { std::mem::transmute::<*const Run<'_>, *const Run<'static>>(shared) });
    let id = {
        let mut p = POOL.lock().unwrap();
        p.founded += 1;
        let id = p.founded;
        p.crews.push(Crew { id, run: posted, inherited: inherited(), invited: 0, joined: 0, active: 0, failure: None });
        id
    };
    IN_POOL.set(true);
    let mine = catch_unwind(AssertUnwindSafe(|| run(&Team { leads: true, id })));
    IN_POOL.set(false);
    let mut p = POOL.lock().unwrap();
    p.crew(id).unwrap().invited = 0;
    while p.crew(id).unwrap().active != 0 {
        p = DONE.wait(p).unwrap();
    }
    let at = p.crews.iter().position(|c| c.id == id).unwrap();
    let theirs = p.crews.swap_remove(at).failure;
    drop(p);
    if let Err(why) = mine {
        resume_unwind(why);
    }
    if let Some(why) = theirs {
        let said = why.downcast_ref::<String>().map(String::as_str).or(why.downcast_ref::<&str>().copied());
        crate::progress::above_the_line(|| eprintln!("a thread that helped panicked: {}", said.unwrap_or("it does not say why")));
        resume_unwind(why);
    }
}

pub struct Aside {
    id: usize,
    _run: Box<Run<'static>>,
}
#[cfg(test)]
impl Aside {
    fn has_failed(&self) -> bool {
        POOL.lock().unwrap().crew(self.id).unwrap().failure.is_some()
    }
}
impl Drop for Aside {
    fn drop(&mut self) {
        let mut p = POOL.lock().unwrap();
        p.crew(self.id).unwrap().invited = 0;
        while p.crew(self.id).unwrap().active != 0 {
            p = DONE.wait(p).unwrap();
        }
        let at = p.crews.iter().position(|c| c.id == self.id).unwrap();
        let failure = p.crews.swap_remove(at).failure;
        drop(p);
        if let Some(why) = failure.filter(|_| !std::thread::panicking()) {
            resume_unwind(why);
        }
    }
}

#[must_use]
pub fn aside(tasks: usize, run: impl Fn(usize) + Sync + 'static) -> Option<Aside> {
    if tasks == 0 || threads() == 1 || IN_POOL.get() {
        return None;
    }
    let next = AtomicUsize::new(0);
    let run: Box<Run<'static>> = Box::new(move |_: &Team| {
        let _guard = Abandon(|| next.store(tasks, Ordering::Relaxed));
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= tasks {
                return;
            }
            run(i);
        }
    });
    Some(posted(run, tasks.min(threads() - 1)))
}
fn posted(run: Box<Run<'static>>, helpers: usize) -> Aside {
    let mut p = POOL.lock().unwrap();
    p.founded += 1;
    let id = p.founded;
    p.crews.push(Crew { id, run: Posted(&raw const *run), inherited: inherited(), invited: helpers, joined: 0, active: 0, failure: None });
    drop(p);
    rouse_one();
    Aside { id, _run: run }
}

pub fn both<A, B: Send>(here: impl FnOnce() -> A, beside: impl FnOnce() -> B + Send) -> (A, B) {
    if threads() == 1 || IN_POOL.get() {
        return (here(), beside());
    }
    let (job, result) = (Mutex::new(Some(beside)), Mutex::new(None));
    let run = |_: &Team| {
        let job = job.lock().unwrap().take();
        if let Some(job) = job {
            let done = job();
            *result.lock().unwrap() = Some(done);
        }
    };
    let shared: Box<Run<'_>> = Box::new(&run);
    let helper = posted(unsafe { std::mem::transmute::<Box<Run<'_>>, Box<Run<'static>>>(shared) }, 1);
    let mine = here();
    drop(helper);
    run(&Team { leads: true, id: 0 });
    let theirs = result.lock().unwrap().take();
    (mine, theirs.expect("whoever took the work has done it"))
}

type Job<'a> = dyn Fn() + Sync + 'a;
type Ended = (Mutex<Option<std::thread::Result<()>>>, Condvar);

#[derive(Clone)]
struct Offer {
    run: *const Job<'static>,
    inherited: usize,
    urgency: usize,
    within: crate::crash::Lent,
    ended: Arc<Ended>,
}
unsafe impl Send for Offer {}
impl Offer {
    fn accept(self) {
        let own = inherited();
        set_inherited(self.inherited);
        set_urgency(self.urgency);
        let result = self.within.within(|| catch_unwind(AssertUnwindSafe(|| unsafe { (*self.run)() })));
        set_inherited(own);
        *self.ended.0.lock().unwrap() = Some(result);
        self.ended.1.notify_all();
    }
    fn wait(&self) -> std::thread::Result<()> {
        let mut ended = self.ended.0.lock().unwrap();
        loop {
            match ended.take() {
                Some(result) => return result,
                None => ended = self.ended.1.wait(ended).unwrap(),
            }
        }
    }
}

trait Hands {
    fn offer(&self, offer: Offer);
    fn take_back(&self, offer: &Offer) -> bool;
}

struct Offered<'a> {
    hands: &'a dyn Hands,
    offer: Offer,
    is_open: bool,
}
impl Offered<'_> {
    fn was_accepted(mut self) -> bool {
        self.is_open = false;
        if self.hands.take_back(&self.offer) {
            return false;
        }
        self.offer.wait().unwrap_or_else(|why| resume_unwind(why));
        true
    }
}
impl Drop for Offered<'_> {
    fn drop(&mut self) {
        if self.is_open && !self.hands.take_back(&self.offer) {
            let _ = self.offer.wait();
        }
    }
}

pub fn beside<A, B: Send>(here: impl FnOnce() -> A, there: impl FnOnce() -> B + Send) -> (A, B) {
    let Some(hands) = HANDS.get() else { return (here(), there()) };
    let (job, result) = (Mutex::new(Some(there)), Mutex::new(None));
    let run = || {
        let job = job.lock().unwrap().take().expect("an offer is accepted once");
        let done = job();
        *result.lock().unwrap() = Some(done);
    };
    let shared: &Job<'_> = &run;
    let offer = Offer { run: unsafe { std::mem::transmute::<*const Job<'_>, *const Job<'static>>(shared) }, inherited: inherited(), urgency: URGENCY.get(), within: crate::crash::Lent::here(), ended: Arc::default() };
    hands.offer(offer.clone());
    let offered = Offered { hands, offer, is_open: true };
    let mine = here();
    if !offered.was_accepted() {
        run();
    }
    let theirs = result.lock().unwrap().take();
    (mine, theirs.expect("whoever took the work has done it"))
}

struct Helped;
impl Drop for Helped {
    fn drop(&mut self) {
        HANDS.set(None);
    }
}
fn helped_by(hands: &dyn Hands) -> Option<Helped> {
    if threads() == 1 || HANDS.get().is_some() {
        return None;
    }
    HANDS.set(Some(unsafe { std::mem::transmute::<&dyn Hands, &'static dyn Hands>(hands) }));
    Some(Helped)
}

struct Pace {
    start: Instant,
    done: u32,
}
impl Pace {
    fn new() -> Pace {
        Pace { start: Instant::now(), done: 0 }
    }
    fn helpers(&self, left: usize) -> usize {
        let ahead = self.start.elapsed().as_nanos() as usize / self.done as usize * left;
        let worth = if STAFFED.load(Ordering::Relaxed) { WORTH_SHARING } else { WORTH_A_THREAD };
        if ahead < worth { 0 } else { left.min(ahead / SHARE) }
    }
}

struct Abandon<F: Fn()>(F);
impl<F: Fn()> Drop for Abandon<F> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            (self.0)();
        }
    }
}

fn share(n: usize, tasks: usize, large: bool, items: impl Fn(usize) -> Range<usize> + Sync, run: impl Fn(usize) + Sync) {
    if tasks <= 1 {
        return (0..tasks).flat_map(items).for_each(run);
    }
    let next = AtomicUsize::new(0);
    team(|t| {
        let _guard = Abandon(|| next.store(tasks, Ordering::Relaxed));
        let mut alone = t.leads && threads() > 1;
        if alone && large {
            t.invite(tasks - 1);
            alone = false;
        }
        let mut pace = Pace::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= tasks {
                return;
            }
            let of_task = items(i);
            let last = of_task.end;
            for x in of_task {
                run(x);
                if alone {
                    pace.done += 1;
                    if pace.done.is_power_of_two() || x + 1 == last {
                        let helpers = pace.helpers(n - pace.done as usize).min(tasks - 1 - i);
                        if helpers > 0 {
                            t.invite(helpers);
                            alone = false;
                        }
                    }
                }
            }
        }
    });
}

fn in_grains(n: usize, grain: usize) -> impl Fn(usize) -> Range<usize> + Sync {
    move |t| t * grain..n.min((t + 1) * grain)
}

pub fn par_for(n: usize, grain: usize, f: impl Fn(usize) + Sync) {
    let grain = grain.max(1);
    share(n, n.div_ceil(grain), false, in_grains(n, grain), f);
}

pub fn par_map<T: Send>(n: usize, grain: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let grain = grain.max(1);
    collect(n, |put| share(n, n.div_ceil(grain), false, in_grains(n, grain), |i| put(i, f(i))))
}

pub fn par_map_large<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    collect(n, |put| share(n, n, true, in_grains(n, 1), |i| put(i, f(i))))
}

const HEAVY: usize = 128;
pub const WORTH_HELPERS: usize = 2000;

fn heavy_first(n: usize, threads: usize, weight: impl Fn(usize) -> usize) -> (Vec<usize>, usize, usize) {
    let all: usize = (0..n).map(&weight).sum();
    let (mut order, light): (Vec<usize>, Vec<usize>) = (0..n).partition(|i| weight(*i) * threads * HEAVY > all);
    order.sort_by_key(|i| std::cmp::Reverse(weight(*i)));
    let heavy = order.len();
    order.extend(light);
    (order, heavy, all)
}

pub fn par_map_heavy_first<T: Send>(n: usize, grain: usize, weight: impl Fn(usize) -> usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if n <= 1 || threads() == 1 {
        return par_map(n, grain, f);
    }
    let (order, heavy, all) = heavy_first(n, threads(), weight);
    let grain = grain.max(1);
    let of_task = |t: usize| if t < heavy { t..t + 1 } else { heavy + (t - heavy) * grain..n.min(heavy + (t - heavy + 1) * grain) };
    let tasks = heavy + (n - heavy).div_ceil(grain);
    collect(n, |put| share(n, tasks, heavy > 0 && all >= WORTH_HELPERS, of_task, |x| put(order[x], f(order[x]))))
}

pub fn par_convert<T: Send, U: Send>(items: Vec<T>, grain: usize, f: impl Fn(usize, T) -> U + Sync) -> Vec<U> {
    struct Taken<T>(*mut T);
    unsafe impl<T: Send> Sync for Taken<T> {}
    let mut items = items;
    let taken = Taken(items.as_mut_ptr());
    let t = &taken;
    let n = items.len();
    unsafe { items.set_len(0) };
    par_map(n, grain, |i| f(i, unsafe { t.0.add(i).read() }))
}

pub fn par_unzip<T: Send, A: Send, B: Send, C: Send>(items: Vec<T>, grain: usize, f: impl Fn(usize, T) -> (A, B, C) + Sync) -> (Vec<A>, Vec<B>, Vec<C>) {
    struct Taken<T>(*mut T);
    unsafe impl<T: Send> Sync for Taken<T> {}
    let mut items = items;
    let taken = Taken(items.as_mut_ptr());
    let t = &taken;
    let n = items.len();
    let (mut of_b, mut of_c) = (vec![], vec![]);
    unsafe { items.set_len(0) };
    let of_a = collect(n, |put_a| {
        of_b = collect(n, |put_b| {
            of_c = collect(n, |put_c| {
                par_for(n, grain, |i| {
                    let (a, b, c) = f(i, unsafe { t.0.add(i).read() });
                    put_a(i, a);
                    put_b(i, b);
                    put_c(i, c);
                })
            })
        })
    });
    (of_a, of_b, of_c)
}

fn collect<T: Send>(n: usize, fill: impl FnOnce(&(dyn Fn(usize, T) + Sync))) -> Vec<T> {
    struct Out<T>(*mut T);
    unsafe impl<T: Send> Sync for Out<T> {}
    let mut v: Vec<T> = Vec::with_capacity(n);
    let out = Out(v.as_mut_ptr());
    let o = &out;
    fill(&|i, x| unsafe { o.0.add(i).write(x) });
    unsafe { v.set_len(n) };
    v
}

pub struct Gather<T> {
    items: Vec<T>,
    at: *mut T,
    len: usize,
    filled: AtomicUsize,
}
unsafe impl<T: Send> Sync for Gather<T> {}
unsafe impl<T: Send> Send for Gather<T> {}
impl<T: Copy> Gather<T> {
    pub fn new(len: usize) -> Gather<T> {
        let mut items = Vec::with_capacity(len);
        Gather { at: items.as_mut_ptr(), items, len, filled: AtomicUsize::new(0) }
    }
    pub fn put(&self, first: usize, part: impl ExactSizeIterator<Item = T>) {
        let n = part.len();
        assert!(first + n <= self.len, "a part lies outside the whole");
        let mut written = 0;
        for x in part.take(n) {
            unsafe { self.at.add(first + written).write(x) };
            written += 1;
        }
        self.filled.fetch_add(written, Ordering::Release);
    }
    pub fn finish(mut self) -> Vec<T> {
        assert!(self.filled.into_inner() == self.len, "parts are missing");
        unsafe { self.items.set_len(self.len) };
        self.items
    }
}

pub struct Queue<T> {
    state: Mutex<Waiting<T>>,
    wake: Condvar,
}
struct Urgent<T>(usize, T);
impl<T> PartialEq for Urgent<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<T> Eq for Urgent<T> {}
impl<T> PartialOrd for Urgent<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl<T> Ord for Urgent<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}
struct Waiting<T> {
    urgent: BinaryHeap<Urgent<T>>,
    items: Vec<T>,
    offers: Vec<Offer>,
    active: usize,
    asleep: usize,
    stopped: bool,
    crew: usize,
    invited: usize,
}
impl<T> Waiting<T> {
    fn invites(&mut self) -> Option<(usize, usize)> {
        let waiting = self.items.len() + self.urgent.len();
        let worth = if STAFFED.load(Ordering::Relaxed) { WORTH_SHARING } else { WORTH_A_THREAD };
        let is_short = self.crew != 0 && self.asleep == 0 && waiting > self.invited && self.invited + 1 < threads();
        if !is_short || waiting * DEAR < worth {
            return None;
        }
        self.invited = waiting.min(threads() - 1);
        Some((self.crew, self.invited))
    }
}
impl<T> Default for Queue<T> {
    fn default() -> Queue<T> {
        Queue { state: Mutex::new(Waiting { urgent: BinaryHeap::new(), items: vec![], offers: vec![], active: 0, asleep: 0, stopped: false, crew: 0, invited: 0 }), wake: Condvar::new() }
    }
}
impl<T: Send> Hands for Queue<T> {
    fn offer(&self, offer: Offer) {
        let mut q = self.state.lock().unwrap();
        q.offers.push(offer);
        let asleep = q.asleep > 0;
        drop(q);
        if asleep {
            self.wake.notify_one();
        }
    }
    fn take_back(&self, offer: &Offer) -> bool {
        let mut q = self.state.lock().unwrap();
        let at = q.offers.iter().rposition(|o| Arc::ptr_eq(&o.ended, &offer.ended));
        at.map(|at| q.offers.remove(at)).is_some()
    }
}
impl<T: Send> Queue<T> {
    pub fn push(&self, item: T) {
        let mut q = self.state.lock().unwrap();
        q.items.push(item);
        let asleep = q.asleep > 0;
        let invited = q.invites();
        drop(q);
        if asleep {
            self.wake.notify_one();
        }
        if let Some((crew, helpers)) = invited {
            invite(crew, helpers);
        }
    }
    pub fn push_urgent(&self, weight: usize, item: T) {
        let mut q = self.state.lock().unwrap();
        q.urgent.push(Urgent(weight, item));
        let asleep = q.asleep > 0;
        let invited = q.invites();
        drop(q);
        if asleep {
            self.wake.notify_one();
        }
        if let Some((crew, helpers)) = invited {
            invite(crew, helpers);
        }
    }
    pub fn run<S: Send>(&self, make: impl Fn() -> S + Sync, work: impl Fn(&mut S, T) + Sync) -> Vec<S> {
        self.run_large(0, make, work)
    }
    pub fn run_dear<S: Send>(&self, make: impl Fn() -> S + Sync, work: impl Fn(&mut S, T) + Sync) -> Vec<S> {
        self.run_with(|t| {
            let mut q = self.state.lock().unwrap();
            q.crew = t.id;
            let invited = q.invites();
            drop(q);
            if let Some((crew, helpers)) = invited {
                invite(crew, helpers);
            }
        }, make, work)
    }
    pub fn run_large<S: Send>(&self, helpers: usize, make: impl Fn() -> S + Sync, work: impl Fn(&mut S, T) + Sync) -> Vec<S> {
        let begins = |t: &Team| {
            if helpers > 0 && threads() > 1 {
                t.invite(helpers);
            }
        };
        self.run_with(begins, make, work)
    }
    fn run_with<S: Send>(&self, begins: impl Fn(&Team) + Sync, make: impl Fn() -> S + Sync, work: impl Fn(&mut S, T) + Sync) -> Vec<S> {
        let finished = Mutex::new(vec![]);
        team(|t| {
            let _guard = Abandon(|| self.stop());
            let mut state = make();
            if t.leads {
                begins(t);
            }
            let _helped = helped_by(self);
            let mut pace = Pace::new();
            while let Some(item) = self.next() {
                work(&mut state, item);
                let backlog = self.finish();
                pace.done += 1;
                if backlog > 0 && threads() > 1 {
                    t.invite(pace.helpers(backlog));
                }
            }
            finished.lock().unwrap().push(state);
        });
        let mut q = self.state.lock().unwrap();
        q.stopped = false;
        (q.crew, q.invited) = (0, 0);
        q.items.clear();
        q.urgent.clear();
        drop(q);
        finished.into_inner().unwrap()
    }
    pub fn stop(&self) {
        self.state.lock().unwrap().stopped = true;
        self.wake.notify_all();
    }
    fn finish(&self) -> usize {
        let mut q = self.state.lock().unwrap();
        q.active -= 1;
        q.items.len() + q.urgent.len()
    }
    fn next(&self) -> Option<T> {
        let mut q = self.state.lock().unwrap();
        loop {
            if q.stopped {
                return None;
            }
            let best = (0..q.offers.len()).max_by_key(|i| q.offers[*i].urgency);
            if let Some(best) = best.filter(|i| q.urgent.peek().is_none_or(|u| u.0 <= q.offers[*i].urgency)) {
                let offer = q.offers.remove(best);
                drop(q);
                offer.accept();
                q = self.state.lock().unwrap();
                continue;
            }
            let urgent = q.urgent.pop();
            set_urgency(urgent.as_ref().map_or(0, |u| u.0));
            if let Some(item) = urgent.map(|u| u.1).or_else(|| q.items.pop()) {
                q.active += 1;
                return Some(item);
            }
            if q.active == 0 {
                if q.asleep > 0 {
                    self.wake.notify_all();
                }
                return None;
            }
            q.asleep += 1;
            q = self.wake.wait(q).unwrap();
            q.asleep -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_heavy_comes_first() {
        let weight = |i: usize| if i % 100 == 99 { 1000 + i } else { 1 };
        let (order, heavy, _) = heavy_first(300, 4, weight);
        assert_eq!((&order[..5], heavy, order.len()), (&[299, 199, 99, 0, 1][..], 3, 300));
        let v = par_map_heavy_first(1001, 4, weight, |i| i);
        assert!(v.iter().enumerate().all(|(i, x)| *x == i));
        let q = Queue::default();
        q.push(0);
        [3, 9, 5].into_iter().for_each(|w| q.push_urgent(w, w));
        assert_eq!([q.next(), q.next(), q.next(), q.next()], [Some(9), Some(5), Some(3), Some(0)]);
    }

    #[test]
    fn help_for_what_is_urgent_comes_before_what_is_less_urgent() {
        let q: Queue<usize> = Queue::default();
        let helped = AtomicUsize::new(0);
        let run = || _ = helped.fetch_add(1, Ordering::SeqCst);
        let shared: &Job<'_> = &run;
        let offer = |urgency: usize| q.offer(Offer { run: unsafe { std::mem::transmute::<*const Job<'_>, *const Job<'static>>(shared) }, inherited: 0, urgency, within: crate::crash::Lent::here(), ended: Arc::default() });
        [9, 3].into_iter().for_each(|w| q.push_urgent(w, w));
        [0, 5, 1].into_iter().for_each(&offer);
        let next = || (q.next(), helped.load(Ordering::SeqCst), URGENCY.get());
        assert_eq!([next(), next()], [(Some(9), 0, 9), (Some(3), 1, 3)]);
        q.push(1);
        assert_eq!(next(), (Some(1), 3, 0));
    }

    #[test]
    fn an_idle_thread_does_what_is_offered_to_it() {
        let q = Queue::default();
        (0..40).for_each(|i| q.push(i));
        let sums = q.run_large(7, || 0u64, |sum, i: u64| {
            let deep = |n: u64| beside(|| n, || beside(|| n + 1, || n + 2));
            let (a, (b, c)) = deep(i);
            assert_eq!((b, c), (a + 1, a + 2));
            *sum += a + b + c;
        });
        assert_eq!(sums.iter().sum::<u64>(), (0..40).map(|i| 3 * i + 3).sum::<u64>());
        assert_eq!(beside(|| 1, || 2), (1, 2));
        if threads() == 1 {
            return;
        }
        let q = Queue::default();
        q.push(0);
        let there = AtomicBool::new(false);
        q.run_large(1, || (), |_, _: u32| {
            let wait = || {
                let start = Instant::now();
                while !there.load(Ordering::SeqCst) {
                    assert!(start.elapsed().as_secs() < 60, "nobody came");
                    std::thread::yield_now();
                }
            };
            beside(wait, || there.store(true, Ordering::SeqCst));
        });
        for (here, away) in [(true, false), (false, true), (true, true)] {
            let q = Queue::default();
            q.push(0);
            let failed = catch_unwind(AssertUnwindSafe(|| q.run_large(3, || (), |_, _: u32| _ = beside(|| assert!(!here, "here"), || assert!(!away, "away")))));
            assert!(failed.is_err());
        }
    }

    #[test]
    fn help_is_called_in_the_middle_of_the_first_part() {
        if threads() == 1 {
            return;
        }
        const GRAIN: usize = 16;
        let second_has_begun = AtomicBool::new(false);
        par_for(2 * GRAIN, GRAIN, |i| {
            if i >= GRAIN {
                return second_has_begun.store(true, Ordering::SeqCst);
            }
            let start = Instant::now();
            if i < GRAIN - 1 {
                return while start.elapsed().as_millis() < 2 {};
            }
            while !second_has_begun.load(Ordering::SeqCst) {
                assert!(start.elapsed().as_secs() < 60, "nobody came");
                std::thread::yield_now();
            }
        });
    }

    #[test]
    fn who_orders_much_gets_help_before_it_is_done() {
        if threads() == 1 {
            return;
        }
        let q = Queue::default();
        let taken = AtomicUsize::new(0);
        q.push(0);
        let sums = q.run_dear(|| 0, |sum, item: usize| {
            *sum += item;
            if item > 0 {
                taken.fetch_add(1, Ordering::SeqCst);
                return;
            }
            (1..=9).for_each(|i| q.push(i));
            let start = Instant::now();
            while taken.load(Ordering::SeqCst) < 9 {
                assert!(start.elapsed().as_secs() < 600, "nobody came");
                std::thread::yield_now();
            }
        });
        assert_eq!((sums.iter().sum::<usize>(), taken.into_inner()), (45, 9));
    }

    #[test]
    fn both_are_done() {
        for i in 0..200 {
            let beside = i.to_string();
            assert_eq!(both(|| par_map(100, 3, |k| k + i).len(), || beside + "!"), (100, format!("{i}!")));
        }
        par_for(3, 1, |i| assert_eq!(both(|| i, || i + 1), (i, i + 1)));
        let stops = catch_unwind(|| both(|| 1, || -> u32 { panic!("on purpose") }));
        assert!(stops.is_err());
        assert_eq!(both(|| 1, || 2), (1, 2));
    }

    #[test]
    fn map() {
        for _ in 0..200 {
            let v = par_map(1000, 7, |i| i * 2);
            assert!(v.iter().enumerate().all(|(i, x)| *x == i * 2));
            assert_eq!(par_map_large(5, |i| i.to_string()), ["0", "1", "2", "3", "4"]);
        }
    }

    #[test]
    fn every_item_is_converted_once() {
        for n in [0, 1, 7, 1000] {
            let items: Vec<String> = (0..n).map(|i| i.to_string()).collect();
            let doubled = super::par_convert(items, 3, |i, s| (i, s.clone() + &s));
            assert!(doubled.len() == n && doubled.iter().enumerate().all(|(i, d)| *d == (i, format!("{i}{i}"))));
        }
    }

    #[test]
    fn every_item_gives_three() {
        for n in [0, 1, 7, 1000] {
            let items: Vec<String> = (0..n).map(|i| i.to_string()).collect();
            let (a, b, c) = super::par_unzip(items, 3, |i, s| (i, s.len(), s));
            assert!(a.len() == n && (0..n).all(|i| (a[i], b[i], &c[i]) == (i, i.to_string().len(), &i.to_string())));
        }
    }

    #[test]
    fn work_aside_is_over_when_it_is_dropped() {
        for tasks in [0, 1, 7, 300] {
            let done: std::sync::Arc<Vec<AtomicUsize>> = std::sync::Arc::new((0..tasks).map(|_| AtomicUsize::new(0)).collect());
            let theirs = done.clone();
            let beside = super::aside(tasks, move |i| {
                std::thread::sleep(std::time::Duration::from_micros(20));
                theirs[i].fetch_add(1, Ordering::Relaxed);
            });
            assert_eq!(beside.is_some(), tasks > 0 && threads() > 1);
            assert!(par_map(50, 1, |i| i + 1).iter().enumerate().all(|(i, x)| *x == i + 1));
            drop(beside);
            let before: Vec<usize> = done.iter().map(|n| n.load(Ordering::Relaxed)).collect();
            std::thread::sleep(std::time::Duration::from_millis(2));
            assert!(before.iter().all(|n| *n <= 1) && before.iter().enumerate().all(|(i, n)| *n == done[i].load(Ordering::Relaxed)));
        }
        let failing = super::aside(4, |_| panic!("on purpose")).map(|a| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            while !a.has_failed() {
                std::thread::yield_now();
            }
            drop(a)
        })));
        assert!(failing.is_none_or(|f| f.is_err()));
    }

    #[test]
    fn slow_work_is_shared() {
        let slow = |_| {
            std::thread::sleep(std::time::Duration::from_millis(1));
            std::thread::current().id()
        };
        let shared = || {
            let ids = par_map(20, 1, slow);
            ids.iter().any(|i| *i != ids[0])
        };
        assert!(threads() == 1 || (0..500).any(|_| shared()), "other tests may hold the pool, but not all the time");
    }

    #[cfg(unix)]
    #[test]
    fn a_forked_process_works_alone_whatever_other_threads_were_doing() {
        unsafe extern "C" {
            fn alarm(seconds: u32) -> u32;
            fn _exit(status: i32) -> !;
            fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
        }
        let over = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..3 {
                s.spawn(|| {
                    while over.load(Ordering::Relaxed) == 0 {
                        par_map_large(64, |i| i);
                    }
                });
            }
            let ends: Vec<i32> = (0..100).map(|_| {
                let child = fork();
                if child == 0 {
                    unsafe { alarm(10) };
                    let right = par_map_large(64, |i| i).iter().enumerate().all(|(i, x)| i == *x);
                    unsafe { _exit(!right as i32) };
                }
                let mut status = -1;
                unsafe { waitpid(child, &mut status, 0) };
                status
            }).take_while(|s| *s == 0).collect();
            over.store(1, Ordering::Relaxed);
            assert_eq!(ends.len(), 100, "a forked process hung or failed");
        });
    }

    #[cfg(unix)]
    #[test]
    fn a_forked_process_can_start_threads_whatever_helpers_were_starting() {
        unsafe extern "C" {
            fn alarm(seconds: u32) -> u32;
            fn _exit(status: i32) -> !;
            fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
        }
        let in_a_fork = |seconds: u32, run: &dyn Fn() -> i32| {
            let child = fork();
            if child == 0 {
                unsafe { alarm(seconds) };
                unsafe { _exit(run()) };
            }
            let mut status = -1;
            unsafe { waitpid(child, &mut status, 0) };
            (status != 0) as i32
        };
        let starts_helpers = |round: usize| {
            let mut p = POOL.lock().unwrap();
            (p.crews, p.idle, p.spawned, p.started) = (vec![], 0, 0, 0);
            drop(p);
            super::set_threads(8);
            par_map_large(16, |_| (0..round % 64 * 50).for_each(|_| std::hint::spin_loop()));
            in_a_fork(10, &|| std::thread::scope(|s| s.spawn(|| 0).join().unwrap()))
        };
        let without_the_threads_of_other_tests = in_a_fork(0, &|| (0..1500).any(|round| in_a_fork(10, &|| starts_helpers(round)) != 0) as i32);
        assert_eq!(without_the_threads_of_other_tests, 0, "a forked process hung or failed");
    }

    #[cfg(unix)]
    #[test]
    fn helpers_leave_when_a_process_finds_no_room() {
        unsafe extern "C" {
            fn alarm(seconds: u32) -> u32;
            fn _exit(status: i32) -> !;
            fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
        }
        let child = fork();
        if child == 0 {
            unsafe { alarm(20) };
            let mut p = POOL.lock().unwrap();
            (p.crews, p.idle, p.spawned, p.started, p.leaving) = (vec![], 0, 0, 0, 0);
            drop(p);
            super::set_threads(4);
            let refused = || Err::<(), _>(std::io::Error::from(std::io::ErrorKind::WouldBlock));
            let has_nobody = super::with_the_room_of_helpers(refused).is_err();
            let is_right = (0..50).all(|_| {
                while POOL.lock().unwrap().spawned == 0 {
                    par_map_large(16, |_| (0..20_000).for_each(|_| std::hint::spin_loop()));
                }
                let left = super::with_the_room_of_helpers(|| if POOL.lock().unwrap().spawned > 0 { Err(std::io::ErrorKind::WouldBlock.into()) } else { Ok(()) });
                left.is_ok() && par_map_large(16, |i| i) == (0..16).collect::<Vec<_>>()
            });
            unsafe { _exit(!(has_nobody && is_right) as i32) };
        }
        let mut status = -1;
        unsafe { waitpid(child, &mut status, 0) };
        assert_eq!(status, 0, "helpers stayed, or work got lost");
    }

    #[test]
    fn queues_run_what_their_work_adds() {
        for _ in 0..200 {
            let q = Queue::default();
            q.push(1u32);
            let sums = q.run(|| (0u64, 0u32), |s, n| {
                s.0 += n as u64;
                s.1 += 1;
                [2 * n, 2 * n + 1].into_iter().filter(|m| *m < 2048).for_each(|m| q.push(m));
            });
            assert_eq!(sums.iter().map(|s| s.0).sum::<u64>(), 2047 * 1024);
            assert_eq!(sums.iter().map(|s| s.1).sum::<u32>(), 2047);
        }
    }

    #[test]
    fn a_panic_reaches_the_caller_and_leaves_the_pool_usable() {
        let quiet = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        for bad in [0, 57, 299] {
            let r = catch_unwind(|| par_for(300, 1, |i| assert!(i != bad)));
            assert!(r.is_err());
            let q = Queue::default();
            (0..300).for_each(|i| q.push(i));
            assert!(catch_unwind(AssertUnwindSafe(|| q.run(|| (), |_, i| assert!(i != bad)))).is_err());
            assert_eq!(par_map(300, 1, |i| i).len(), 300);
        }
        std::panic::set_hook(quiet);
    }

    #[test]
    #[ignore = "the test below runs it and reads what it says"]
    fn a_helper_panics() {
        super::set_threads(2);
        let has_joined = std::sync::atomic::AtomicBool::new(false);
        super::team(|team| {
            if !team.leads {
                has_joined.store(true, Ordering::Relaxed);
                panic!("these words of number {}", 7);
            }
            team.invite(1);
            while !has_joined.load(Ordering::Relaxed) {
                std::thread::yield_now();
            }
        });
    }

    #[test]
    fn the_caller_says_what_a_helper_panicked_with() {
        let ran = std::process::Command::new(std::env::current_exe().unwrap()).args(["--exact", "par::tests::a_helper_panics", "--ignored"]).output().unwrap();
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(!ran.status.success() && said.contains("a thread that helped panicked: these words of number 7\n"), "{said}");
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

    #[test]
    fn one_thread_needs_nobody_who_may_hold_the_pool() {
        let before = threads();
        let held = POOL.lock().unwrap_or_else(|e| e.into_inner());
        set_threads(1);
        let (tell, told) = std::sync::mpsc::channel();
        std::thread::spawn(move || tell.send(par_map_large(16, |i| i)));
        let done = told.recv_timeout(std::time::Duration::from_secs(600));
        set_threads(before);
        drop(held);
        assert_eq!(done.unwrap(), (0..16).collect::<Vec<_>>());
    }
}
