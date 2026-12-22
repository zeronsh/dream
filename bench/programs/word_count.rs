use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

const SYLLABLES: [&str; 16] = ["ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl"];

struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

#[derive(Default)]
struct FastHasher(u64);

fn mix(a: u64, b: u64) -> u64 {
    let wide = a as u128 * b as u128;
    wide as u64 ^ (wide >> 64) as u64
}

impl Hasher for FastHasher {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for w in words {
            self.0 = mix(self.0 ^ u64::from_le_bytes(*w), 0x2d358dccaa6c78a5);
        }
        let mut last = bytes.len() as u64;
        for b in rest {
            last = last << 8 | *b as u64;
        }
        self.0 = mix(self.0 ^ last, 0x8bb84b93962eacc9);
    }
    fn write_u8(&mut self, _: u8) {}
    fn finish(&self) -> u64 {
        self.0
    }
}

fn write_text(size: usize) -> String {
    let mut dice = Dice { state: 42 };
    let mut text = String::with_capacity(size + 64);
    while text.len() < size {
        let rarity = dice.roll(4) + 1;
        for _ in 0..rarity {
            text.push_str(SYLLABLES[dice.roll(16) as usize]);
        }
        text.push(if dice.roll(12) == 0 { '\n' } else { ' ' });
    }
    text
}

fn count_words(text: &str) -> Vec<(&str, u32)> {
    let mut counts: HashMap<&str, u32, BuildHasherDefault<FastHasher>> = HashMap::default();
    for word in text.split_ascii_whitespace() {
        *counts.entry(word).or_insert(0) += 1;
    }
    let mut words: Vec<_> = counts.into_iter().collect();
    words.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    words
}

fn main() {
    let size = std::env::args().nth(1).map_or(16000000, |a| a.parse::<usize>().unwrap());
    let text = write_text(size);
    let words = count_words(&text);
    println!("{} different words", words.len());
    for (text, count) in words.iter().take(10) {
        println!("{count} {text}");
    }
}
