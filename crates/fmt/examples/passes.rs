use dream_base::{FileId, SourceMap};
use std::hint::black_box;
use std::time::Instant;

fn best(name: &str, rounds: usize, files: usize, mut work: impl FnMut(FileId) -> usize) {
    let (mut least, mut made) = (f64::MAX, 0);
    for _ in 0..rounds {
        let start = Instant::now();
        made = (0..files).map(|i| black_box(work(FileId(i as u32)))).sum();
        least = least.min(start.elapsed().as_secs_f64());
    }
    println!("{name:<7}{:>9.2} ms{made:>9}", least * 1e3);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rounds = args[0].parse().unwrap();
    dream_base::par::set_threads(1);
    let mut sources = SourceMap::default();
    for path in &args[1..] {
        sources.add(path, "", std::fs::read_to_string(path).unwrap());
    }
    let files = args.len() - 1;
    best("lex", rounds, files, |i| dream_parse::lexer::lex(&sources.file(i).text, sources.file(i).base).tokens.len());
    best("parse", rounds, files, |i| dream_parse::parse_file(i, sources.file(i)).0.exprs.len());
    best("format", rounds, files, |i| dream_fmt::format(i, sources.file(i)).map_or(0, |f| f.text.len()));
}
