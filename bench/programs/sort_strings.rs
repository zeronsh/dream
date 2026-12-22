struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

fn main() {
    let count = std::env::args().nth(1).map_or(300000, |a| a.parse::<usize>().unwrap());
    let mut dice = Dice { state: 9 };
    let mut words: Vec<String> = vec![];
    for _ in 0..count {
        let mut w = String::new();
        for _ in 0..dice.roll(16) + 4 {
            w.push((b'a' + dice.roll(26) as u8) as char);
        }
        words.push(w);
    }
    words.sort();
    let h = words.iter().fold(0u64, |h, w| h.wrapping_mul(31).wrapping_add(w.as_bytes()[0] as u64 * 256 + w.as_bytes()[3] as u64).wrapping_add(w.len() as u64));
    println!("{} {} {} {h}", words[0], words[count / 2], words[count - 1]);
}
