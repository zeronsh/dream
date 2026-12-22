use std::collections::HashMap;
use std::fmt::{Display, Formatter, Write};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default, Clone, Copy)]
struct Stats {
    count: u64,
    total_ms: u64,
    max_ms: u32,
    slow: u64,
}

impl Stats {
    fn add(&mut self, ms: u32) {
        self.count += 1;
        self.total_ms += ms as u64;
        self.max_ms = self.max_ms.max(ms);
        if ms >= 900 {
            self.slow += 1;
        }
    }
}

impl Display for Stats {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        write!(f, "{{\"count\":{},\"total_ms\":{},\"max_ms\":{},\"slow\":{}}}", self.count, self.total_ms, self.max_ms, self.slow)
    }
}

enum ParseError<'a> {
    Truncated,
    BadNumber { text: &'a str },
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

fn parse(line: &str) -> Result<(&str, u32), ParseError<'_>> {
    let mut parts = line.splitn(3, ' ');
    let (Some(_), Some(path), Some(ms)) = (parts.next(), parts.next(), parts.next()) else { return Err(ParseError::Truncated) };
    Ok((path, ms.parse().map_err(|_| ParseError::BadNumber { text: ms })?))
}

fn analyze(text: &str) -> (Stats, u64, Vec<(&str, Stats)>) {
    let mut all = Stats::default();
    let mut skipped = 0;
    let mut paths: HashMap<&str, Stats, BuildHasherDefault<FastHasher>> = HashMap::default();
    for line in text.split('\n') {
        match parse(line) {
            Ok((path, ms)) => {
                all.add(ms);
                paths.entry(path).or_default().add(ms);
            }
            Err(ParseError::BadNumber { text }) if text.is_empty() => {}
            Err(_) if line.is_empty() => {}
            Err(_) => skipped += 1,
        }
    }
    let mut sorted: Vec<_> = paths.into_iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    (all, skipped, sorted)
}

struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

fn write_log(lines: usize) -> String {
    let methods = ["GET", "POST", "PUT", "DELETE"];
    let parts = ["users", "orders", "cart", "search", "login", "items", "static", "health"];
    let mut dice = Dice { state: 7 };
    let mut text = String::new();
    for _ in 0..lines {
        text.push_str(methods[dice.roll(4) as usize]);
        text.push_str(" /");
        text.push_str(parts[dice.roll(8) as usize]);
        text.push('/');
        text.push_str(parts[dice.roll(8) as usize]);
        if dice.roll(100) == 0 {
            text.push_str(" broken\n");
        } else {
            writeln!(text, " {}", dice.roll(1000)).unwrap();
        }
    }
    text
}

fn main() {
    let lines = std::env::args().nth(1).map_or(1500000, |a| a.parse::<usize>().unwrap());
    let text = write_log(lines);
    let (all, skipped, paths) = analyze(&text);
    let mut out = format!("{{\"skipped\":{skipped},\"all\":{all},\"paths\":[");
    for (i, (path, stats)) in paths.iter().enumerate() {
        write!(out, "{}{{\"path\":\"{path}\",\"stats\":{stats}}}", if i > 0 { "," } else { "" }).unwrap();
    }
    println!("{out}]}}");
}
