struct Dice {
    state: u64,
}

impl Dice {
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.state ^ self.state >> 29
    }
}

fn digest(xs: &[i64]) -> u64 {
    xs.iter().fold(0, |h: u64, x| h.wrapping_mul(31).wrapping_add(*x as u64))
}

fn main() {
    let count = std::env::args().nth(1).map_or(1000000, |a| a.parse::<usize>().unwrap());
    let mut dice = Dice { state: 5 };
    let mut wide: Vec<i64> = (0..count).map(|_| dice.next() as i64).collect();
    let mut narrow: Vec<i64> = (0..count).map(|_| (dice.next() % 1000000) as i64).collect();
    let mut nearly: Vec<i64> = (0..count).map(|i| if i % 100 == 0 { (dice.next() % 1000000) as i64 } else { i as i64 }).collect();
    wide.sort_unstable_by(|a, b| a.cmp(b));
    narrow.sort_unstable_by(|a, b| a.cmp(b));
    nearly.sort_unstable_by(|a, b| a.cmp(b));
    println!("{} {} {}", digest(&wide), digest(&narrow), digest(&nearly));
}
