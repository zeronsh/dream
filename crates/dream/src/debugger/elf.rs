use std::path::Path;

pub fn symbols(program: &Path) -> Option<Vec<(String, u64, u64)>> {
    let file = std::fs::read(program).ok()?;
    let number = |at: usize, n: usize| -> Option<u64> { Some(file.get(at..at + n)?.iter().rev().fold(0, |v, b| v << 8 | *b as u64)) };
    let sections = number(40, 8)? as usize;
    let count = number(60, 2)? as usize;
    const SYMBOLS: u64 = 2;
    let table = (0..count).map(|i| sections + i * 64).find(|s| number(s + 4, 4) == Some(SYMBOLS))?;
    let (at, size) = (number(table + 24, 8)? as usize, number(table + 32, 8)? as usize);
    let names = number(sections + number(table + 40, 4)? as usize * 64 + 24, 8)? as usize;
    let mut out = vec![];
    for s in (at..at + size).step_by(24) {
        let from = names + number(s, 4)? as usize;
        let len = file.get(from..)?.iter().position(|b| *b == 0)?;
        let name = String::from_utf8_lossy(&file[from..from + len]).into_owned();
        out.push((name, number(s + 8, 8)?, number(s + 16, 8)?));
    }
    Some(out)
}
