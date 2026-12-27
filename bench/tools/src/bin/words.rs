use std::collections::HashMap;

fn main() -> std::io::Result<()> {
    let path = std::env::args().nth(1).expect("usage: words FILE");
    let text = std::fs::read_to_string(path)?.to_ascii_lowercase();
    let mut counts: HashMap<&str, u32> = HashMap::new();
    for word in text.split(|c: char| !c.is_ascii_alphabetic()).filter(|w| !w.is_empty()) {
        *counts.entry(word).or_insert(0) += 1;
    }
    let mut words: Vec<_> = counts.into_iter().collect();
    words.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    println!("{} different words", words.len());
    for (text, count) in words.iter().take(20) {
        println!("{count:>8} {text}");
    }
    Ok(())
}
