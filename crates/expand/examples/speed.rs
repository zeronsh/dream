use dream_base::{FileId, SourceMap};
use std::fmt::Write;
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

fn main() {
    let count: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let mut text = String::from("fn main() {}\n");
    for i in 0..count {
        let _ = writeln!(text, "@derive(Eq, Ord, Hash, Debug, Clone, Default)\nstruct S{i} {{\n    a: u64\n    b: str\n    c: Vec<u32>\n    d: Option<i32> = None\n}}");
    }
    let mut sm = SourceMap::default();
    sm.add("main.dream", "main", text);
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std");
    let mut paths: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).collect();
    paths.sort();
    for p in paths {
        sm.add(&p, format!("std.{}", p.file_stem().unwrap().to_str().unwrap()), std::fs::read_to_string(&p).unwrap());
    }
    let asts: Vec<_> = (0..sm.files.len()).map(|i| dream_ast::Sheet::from(dream_parse::parse_file(FileId(i as u32), sm.file(FileId(i as u32))).0)).collect();
    let mut best = f64::MAX;
    let mut expansions = 0;
    let rounds = std::env::args().nth(2).and_then(|a| a.parse().ok()).unwrap_or(40_000 / (count * 6 + 200) + 1);
    let cpu = cpu_seconds();
    let mut cloning = 0.0;
    for _ in 0..rounds {
        let start = Instant::now();
        let mut copy = asts.clone();
        cloning += start.elapsed().as_secs_f64();
        let start = Instant::now();
        let out = dream_expand::expand_with(&mut copy, &mut sm.clone(), &Default::default(), Default::default());
        best = best.min(start.elapsed().as_secs_f64());
        assert!(out.diags.is_empty(), "{}", out.diags[0].render(&sm, false));
        expansions = out.count;
    }
    let cpu = (cpu_seconds() - cpu - cloning) / rounds as f64;
    println!("{expansions} expansions: {:.2} ms, cpu {:.2} ms, {:.2} us each", best * 1e3, cpu * 1e3, cpu * 1e6 / expansions as f64);
}

fn cpu_seconds() -> f64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let fields: Vec<&str> = stat.rsplit(')').next().unwrap().split_whitespace().collect();
    (fields[11].parse::<f64>().unwrap() + fields[12].parse::<f64>().unwrap()) / 100.0
}
