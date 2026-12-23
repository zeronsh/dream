use rayon::prelude::*;
use std::sync::Mutex;
use std::time::Instant;

fn mix(mut x: u64, turns: usize) -> u64 {
    for _ in 0..turns {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        x ^= x >> 29;
    }
    x
}

fn collatz(mut x: u64) -> u64 {
    let mut steps = 0;
    while x != 1 {
        x = if x & 1 == 1 { 3 * x + 1 } else { x >> 1 };
        steps += 1;
    }
    steps
}

fn line(name: &str, count: f64, from: Instant, unit: &str) {
    println!("{name} {:.3} {unit}", from.elapsed().as_nanos() as f64 / count);
}

async fn alone(what: &str) {
    let from = Instant::now();
    let mut total = 0u64;
    match what {
        "spawn_and_wait" => {
            for i in 0..1_000_000u64 {
                total += tokio::spawn(async move { i }).await.unwrap();
            }
            line(what, 1e6, from, "ns");
        }
        "a_thousand_tasks" => {
            for _ in 0..200 {
                let mut all = tokio::task::JoinSet::new();
                for _ in 0..1000 {
                    all.spawn(tokio::task::yield_now());
                }
                while all.join_next().await.is_some() {}
            }
            line(what, 2e5, from, "ns");
        }
        _ => {
            let (send, mut receive) = tokio::sync::mpsc::channel(64);
            tokio::spawn(async move {
                for i in 0..2_000_000u64 {
                    send.send(i).await.unwrap();
                }
            });
            while let Some(x) = receive.recv().await {
                total += x;
            }
            line(what, 2e6, from, "ns");
        }
    }
    eprintln!("{total}");
}

fn spread(what: &str) {
    let n = if what == "spread_small" { 64 } else if what == "spread_big" { 16_000_000 } else { 2_000_000 };
    let mut items: Vec<u64> = (1..=n).collect();
    let mut total: u64 = items.par_iter().map(|&x| mix(x, 32)).reduce(|| 0, u64::wrapping_add);
    let turns = if n == 64 { 20000 } else { 5 };
    let from = Instant::now();
    for i in 0..turns {
        items[0] = i + 1;
        let sum = match n {
            64 => items.par_iter().map(|&x| mix(x, 32)).reduce(|| 0, u64::wrapping_add),
            16_000_000 => items.par_iter().map(|&x| mix(x, 4)).reduce(|| 0, u64::wrapping_add),
            _ => items.par_iter().map(|&x| collatz(x)).reduce(|| 0, u64::wrapping_add),
        };
        total = total.wrapping_add(sum);
    }
    if n == 64 { line(what, 2e7, from, "us") } else { line(what, 5e6, from, "ms") }
    eprintln!("{total}");
}

fn main() {
    let what = std::env::args().nth(1).unwrap_or_default();
    let from = Instant::now();
    match what.as_str() {
        "thread_start" => {
            for _ in 0..10000 {
                std::thread::spawn(|| {}).join().unwrap();
            }
            line(&what, 1e7, from, "us");
        }
        "spawn_and_wait" | "a_thousand_tasks" | "channel" => tokio::runtime::Builder::new_current_thread().build().unwrap().block_on(alone(&what)),
        "channel_of_threads" => {
            let (send, receive) = crossbeam_channel::bounded(64);
            let total: u64 = std::thread::scope(|s| {
                s.spawn(move || (0..1_000_000u64).for_each(|i| send.send(i).unwrap()));
                s.spawn(move || receive.iter().sum()).join().unwrap()
            });
            line(&what, 1e6, from, "ns");
            eprintln!("{total}");
        }
        "lock_alone" => {
            let count = Mutex::new(0u64);
            for _ in 0..20_000_000 {
                *count.lock().unwrap() += 1;
            }
            line(&what, 2e7, from, "ns");
            eprintln!("{count:?}");
        }
        "lock_crowd" => {
            let count = Mutex::new(0u64);
            std::thread::scope(|s| {
                for _ in 0..8 {
                    s.spawn(|| (0..500_000).for_each(|_| *count.lock().unwrap() += 1));
                }
            });
            line(&what, 4e6, from, "ns");
            eprintln!("{count:?}");
        }
        _ => spread(&what),
    }
}
