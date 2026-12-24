use crate::lexer::{self, Lexed};
use crate::parse_tokens;
use dream_ast::Ast;
use dream_base::FileId;
use dream_base::par::{par_map_large, threads};
use std::sync::atomic::{AtomicBool, Ordering};

const SMALLEST: usize = 32 << 10;
const PER_THREAD: usize = 4;

pub fn worth_making(len: usize) -> usize {
    match threads() {
        1 => 1,
        n => (len / SMALLEST).min(n * PER_THREAD),
    }
}

fn after_an_item(text: &str, from: usize) -> Option<usize> {
    let b = text.as_bytes();
    let mut at = from;
    loop {
        at += text.get(at..)?.find("\n}\n")? + 3;
        let next = at + b[at..].iter().position(|c| *c != b'\n')?;
        if b[next].is_ascii_lowercase() || matches!(b[next], b'@' | b'/') {
            return Some(next);
        }
        at = next - 1;
    }
}

fn cuts(text: &str, pieces: usize) -> Vec<usize> {
    let mut cuts = vec![0];
    for k in 1..pieces {
        let mut wanted = text.len() / pieces * k;
        while !text.is_char_boundary(wanted) {
            wanted += 1;
        }
        if wanted <= cuts[cuts.len() - 1] {
            continue;
        }
        match after_an_item(text, wanted) {
            Some(at) => cuts.push(at),
            None => break,
        }
    }
    cuts.push(text.len());
    cuts
}

pub fn parse(id: FileId, text: &str, base: u32, pieces: usize) -> Option<Ast> {
    if pieces < 2 {
        return None;
    }
    let cuts = cuts(text, pieces);
    if cuts.len() < 3 {
        return None;
    }
    let failed = AtomicBool::new(false);
    let parts = par_map_large(cuts.len() - 1, |i| {
        if failed.load(Ordering::Relaxed) {
            return None;
        }
        let (text, base) = (&text[cuts[i]..cuts[i + 1]], base + cuts[i] as u32);
        let lexed = Some(lexer::lex(text, base)).filter(Lexed::is_whole);
        let parsed = lexed.map(|l| parse_tokens(id, l, crate::Manner::Whole, (text, base))).filter(|p| p.1.is_empty() && (i == 0 || p.0.trusted.or(p.0.small).is_none()));
        if parsed.is_none() {
            failed.store(true, Ordering::Relaxed);
        }
        parsed.map(|p| p.0)
    });
    parts.into_iter().collect::<Option<Vec<Ast>>>().map(Ast::join)
}
