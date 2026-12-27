use std::collections::HashMap;

struct Dice(u64);

impl Dice {
    fn roll(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

fn name(n: u64) -> String {
    format!("user-{n}@{}.example.com", n % 97)
}

fn main() {
    let count = std::env::args().nth(1).map_or(1000000, |a| a.parse::<u64>().unwrap());
    let mut visits: HashMap<String, u32> = HashMap::new();
    let mut dice = Dice(1);
    let (mut hits, mut most, mut removed) = (0, 0, 0);
    for round in 0..3 {
        for _ in 0..count {
            *visits.entry(name(dice.roll() % (count * 2))).or_insert(0) += 1;
        }
        most = most.max(visits.len());
        for _ in 0..count {
            if visits.contains_key(&name(dice.roll() % (count * 4))) {
                hits += 1;
            }
        }
        for n in 0..count * 2 {
            if n % 8 != round && visits.remove(&name(n)).is_some() {
                removed += 1;
            }
        }
    }
    let sum: u64 = visits.values().map(|v| *v as u64).sum();
    println!("{} left, {most} at most, {hits} found, {removed} removed, {sum} visits", visits.len());
}
