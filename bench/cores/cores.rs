use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::*};
use std::time::{Duration, Instant};

const ROUNDS: usize = 10;
const CROWDS: usize = 50;
const CROWD: usize = 1000;
const TURNS: usize = 20_000;
const TRIPS: usize = 20_000;
const MIXED: usize = 5_000;
const NUMBERS: u64 = 2_000_000;

async fn measure<F: Future<Output = ()>>(name: &str, count: usize, mut body: impl FnMut() -> F) {
    let (mut first, mut best) = (Duration::ZERO, Duration::MAX);
    for round in 0..ROUNDS {
        let start = Instant::now();
        body().await;
        let d = start.elapsed();
        if round == 0 {
            first = d;
        }
        best = best.min(d);
    }
    let each = |d: Duration| d.as_nanos() as f64 / count as f64;
    println!("{name:<28}first {:>10.1}  best {:>10.1} ns", each(first), each(best));
}

#[inline(never)]
fn compute(rounds: u64) -> u64 {
    let mut x = rounds | 1;
    for _ in 0..rounds {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    }
    std::hint::black_box(x)
}

fn tree(depth: u32) -> std::pin::Pin<Box<dyn Future<Output = u64> + Send>> {
    Box::pin(async move {
        if depth == 0 {
            return 1;
        }
        let a = tokio::spawn(tree(depth - 1));
        let b = tree(depth - 1).await;
        a.await.unwrap() + b
    })
}

fn halves(from: u64, to: u64) -> std::pin::Pin<Box<dyn Future<Output = u64> + Send>> {
    Box::pin(async move {
        if to - from <= 64 {
            return (from..to).fold(0u64, |sum, i| sum.wrapping_mul(6364136223846793005).wrapping_add(i));
        }
        let middle = from + (to - from) / 2;
        let a = tokio::spawn(halves(from, middle));
        let b = halves(middle, to).await;
        a.await.unwrap().wrapping_add(b)
    })
}

fn main() {
    let cores = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let mut least = u128::MAX;
    for _ in 0..20 {
        let start = Instant::now();
        compute(1_000_000);
        least = least.min(start.elapsed().as_nanos());
    }
    let micro = (1_000_000_000 / least) as u64;
    let run = tokio::runtime::Builder::new_multi_thread().worker_threads(cores).enable_all().build().unwrap();
    run.block_on(async move { tokio::spawn(all(cores, micro)).await.unwrap() });
}

async fn crowds() {
    let mut set = Vec::with_capacity(CROWD);
    for _ in 0..CROWDS {
        for _ in 0..CROWD {
            set.push(tokio::spawn(async {}));
        }
        for t in set.drain(..) {
            t.await.unwrap();
        }
    }
}

async fn turns(cores: usize) {
    let mut set = Vec::new();
    for _ in 0..4 * cores {
        set.push(tokio::spawn(async {
            for _ in 0..TURNS {
                tokio::task::yield_now().await;
            }
        }));
    }
    for t in set {
        t.await.unwrap();
    }
}

async fn trip() {
    let (there, mut comes) = tokio::sync::mpsc::channel::<u64>(1);
    let (back, mut answers) = tokio::sync::mpsc::channel::<u64>(1);
    let other = tokio::spawn(async move {
        while let Some(x) = comes.recv().await {
            back.send(x).await.unwrap();
        }
    });
    for i in 0..TRIPS as u64 {
        there.send(i).await.unwrap();
        answers.recv().await.unwrap();
    }
    drop(there);
    other.await.unwrap();
}

async fn uneven(micro: u64) {
    let limit = Arc::new(tokio::sync::Semaphore::new(1000));
    let mut set = Vec::with_capacity(MIXED);
    for i in 0..MIXED {
        let may = limit.clone().acquire_owned().await.unwrap();
        set.push(tokio::spawn(async move {
            compute(if i % 100 == 0 { 2000 * micro } else { 5 * micro });
            drop(may);
        }));
    }
    for t in set {
        t.await.unwrap();
    }
}

async fn all(cores: usize, micro: u64) {
    let part = std::env::args().nth(2).unwrap_or_default();
    let wants = |name: &str| part.is_empty() || part == name;
    if wants("crowd") {
        measure("spawn from one task", CROWDS * CROWD, crowds).await;
    }
    if wants("tree") {
        measure("spawn as a tree", 1 << 16, || async { assert_eq!(tree(16).await, 1 << 16) }).await;
    }
    if wants("halves") {
        measure("halves down to 64 numbers", 1 << 15, || async { assert_ne!(halves(0, NUMBERS).await, 0) }).await;
    }
    if wants("switch") {
        measure("switch, times cores", 4 * TURNS, || turns(cores)).await;
    }
    if wants("trip") {
        measure("round trip of two tasks", TRIPS, trip).await;
    }
    if wants("mixed") {
        measure("few long and many short", 1000, || uneven(micro)).await;
    }
    if !wants("late") {
        return;
    }
    let mut set = Vec::new();
    let waited: Arc<Vec<AtomicU64>> = Arc::new((0..5000).map(|_| AtomicU64::new(0)).collect());
    let over = Arc::new(AtomicBool::new(false));
    for _ in 0..2 * cores {
        let over = over.clone();
        set.push(tokio::spawn(async move {
            while !over.load(Relaxed) {
                compute(3000 * micro);
                tokio::task::yield_now().await;
            }
        }));
    }
    for i in 0..waited.len() {
        tokio::time::sleep(Duration::from_micros(200)).await;
        let begun = Instant::now();
        let waited = waited.clone();
        set.push(tokio::spawn(async move { waited[i].store(begun.elapsed().as_nanos() as u64, Relaxed) }));
    }
    over.store(true, Relaxed);
    for t in set.drain(..) {
        t.await.unwrap();
    }
    let mut all: Vec<u64> = waited.iter().map(|w| w.load(Relaxed)).collect();
    all.sort();
    let at = |p: f64| all[(all.len() as f64 * p) as usize] as f64 / 1000.0;
    println!("{:<28}p50 {:.1}  p99 {:.1}  p99.9 {:.1} us", "begins beside long ones", at(0.5), at(0.99), at(0.999));
}
