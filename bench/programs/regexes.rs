struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

fn write_text(size: usize) -> String {
    let mut dice = Dice { state: 23 };
    let mut text = String::with_capacity(size + 64);
    while text.len() < size {
        for _ in 0..dice.roll(8) + 1 {
            text.push((b'a' + dice.roll(26) as u8) as char);
        }
        text.push_str(match dice.roll(40) {
            0 => "@example.com ",
            1 => "@example.org ",
            2 => "@nowhere ",
            3 => ".\n",
            _ => " ",
        });
    }
    text
}

fn find_email(text: &[u8], from: usize) -> Option<(usize, usize)> {
    let letters = |from: usize| from + text[from..].iter().take_while(|b| b.is_ascii_lowercase()).count();
    let mut i = from;
    while i < text.len() {
        let begin = i + text[i..].iter().position(|b| b.is_ascii_lowercase())?;
        i = letters(begin);
        if text.get(i) != Some(&b'@') {
            continue;
        }
        let end = letters(i + 1);
        if end > i + 1 && text[end..].starts_with(b".com") {
            return Some((begin, end + 4));
        }
    }
    None
}

fn main() {
    let size = std::env::args().nth(1).map_or(16000000, |a| a.parse::<usize>().unwrap());
    let text = write_text(size);
    let (mut count, mut length, mut h) = (0, 0, 0u64);
    for _ in 0..5 {
        let mut at = 0;
        while let Some((start, end)) = find_email(text.as_bytes(), at) {
            count += 1;
            length += end - start;
            h = h.wrapping_mul(31).wrapping_add(text.as_bytes()[start] as u64);
            at = end;
        }
    }
    println!("{count} {length} {h}");
}
