use std::collections::HashMap;
use std::time::{Duration, Instant};

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn roll(&mut self, sides: u64) -> u64 {
        (self.next() >> 33) % sides
    }
}

fn report(name: &str, mut each: Vec<u32>, from: Instant) {
    let total = from.elapsed().as_nanos() as f64;
    let n = each.len();
    each.sort_unstable();
    println!("{name}/mean {:.3} ns", total / n as f64);
    println!("{name}/one_in_1000 {} ns", each[n - 1 - n / 1000]);
    println!("{name}/one_in_1000000 {} ns", each[n - 1 - n / 1000000]);
    println!("{name}/worst {:.1} us", each[n - 1] as f64 / 1000.0);
}

fn timed(name: &str, n: usize, mut step: impl FnMut()) {
    let mut each = vec![1u32; n];
    let from = Instant::now();
    let mut before = from;
    for slot in &mut each {
        step();
        let now = Instant::now();
        *slot = (now - before).as_nanos() as u32;
        before = now;
    }
    report(name, each, from);
}

fn size(dice: &mut Dice) -> usize {
    if dice.roll(1000) == 0 {
        return (65536 + dice.roll(1 << 20)) as usize;
    }
    let kind = 16u64 << dice.roll(9);
    (kind + dice.roll(kind)) as usize
}

fn sleeps() {
    let mut each: Vec<i64> = (0..300)
        .map(|_| {
            let before = Instant::now();
            std::thread::sleep(Duration::from_millis(1));
            before.elapsed().as_nanos() as i64 - 1_000_000
        })
        .collect();
    each.sort();
    println!("sleep_late/typical {:.1} us", each[150] as f64 / 1000.0);
    println!("sleep_late/one_in_100 {:.1} us", each[297] as f64 / 1000.0);
}

fn block(dice: &mut Dice, round: u64) -> Vec<u8> {
    let kind = 16u64 << ((dice.roll(5) + round) % 7);
    vec![1; (kind + dice.roll(kind)) as usize]
}

fn resident(name: &str) {
    let text = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: f64 = text.split(' ').nth(1).unwrap().parse().unwrap();
    println!("{name} {:.1} MB", pages * 4096.0 / 1048576.0);
}

fn change() {
    let mut dice = Dice(5);
    let mut held: Vec<Vec<u8>> = (0..500_000).map(|_| block(&mut dice, 0)).collect();
    resident("filled");
    let from = Instant::now();
    for round in 1..=12 {
        for _ in 0..250_000 {
            let at = dice.roll(500_000) as usize;
            held[at] = block(&mut dice, round);
        }
    }
    println!("change_time {:.2} ns", from.elapsed().as_nanos() as f64 / 3e6);
    resident("after_change");
    for (i, one) in held.iter_mut().enumerate() {
        if i % 10 != 0 {
            *one = Vec::new();
        }
    }
    resident("a_tenth_kept");
    drop(held);
    std::thread::sleep(Duration::from_millis(300));
    resident("all_freed");
}

fn main() {
    match std::env::args().nth(1).unwrap_or_default().as_str() {
        "map" => {
            let (mut map, mut dice) = (HashMap::new(), Dice(1));
            timed("map_insert", 2_000_000, || {
                map.insert(dice.next() >> 20, 1u64);
            });
            assert!(!map.is_empty());
        }
        "list" => {
            let mut list = Vec::new();
            timed("list_push", 4_000_000, || list.push(list.len() as u64));
            assert!(!list.is_empty());
        }
        "alloc" => {
            let mut held: Vec<Vec<u8>> = vec![Vec::new(); 100_000];
            let mut dice = Dice(7);
            timed("allocate_and_free", 2_000_000, || {
                let at = dice.roll(100_000) as usize;
                let mut block = Vec::with_capacity(size(&mut dice));
                block.push(1);
                held[at] = block;
            });
        }
        "sleep" => sleeps(),
        "list_prepared" | "alloc_prepared" => {}
        _ => change(),
    }
}
