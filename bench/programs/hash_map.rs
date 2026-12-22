use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct FastHasher(u64);

impl Hasher for FastHasher {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        let wide = (x ^ 0x9e3779b97f4a7c15) as u128 * 0x8bb84b93962eacc9;
        self.0 = wide as u64 ^ (wide >> 64) as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

struct Dice {
    state: u64,
}

impl Dice {
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.state >> 20
    }
}

fn main() {
    let count = std::env::args().nth(1).map_or(1000000, |a| a.parse::<usize>().unwrap());
    let mut map: HashMap<u64, u64, BuildHasherDefault<FastHasher>> = HashMap::default();
    let mut dice = Dice { state: 1 };
    for i in 0..count {
        map.insert(dice.next(), i as u64);
    }
    let (mut found, mut sum) = (0u64, 0u64);
    for round in 0..4 {
        dice = Dice { state: 1 + round % 2 };
        for _ in 0..count {
            if let Some(v) = map.get(&dice.next()) {
                found += 1;
                sum += v;
            }
        }
    }
    dice = Dice { state: 1 };
    for i in 0..count {
        let key = dice.next();
        if i % 2 == 0 {
            map.remove(&key);
        } else {
            *map.entry(key).or_insert(0) += 1;
        }
    }
    let left = map.iter().fold(0u64, |sum, (k, v)| sum.wrapping_add(k ^ v));
    println!("{found} {sum} {} {left}", map.len());
}
