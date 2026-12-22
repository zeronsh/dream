use dream_interp::diff::*;
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::{FuncId, Function, Module};
use dream_opt::{Opts, loops, optimize, optimize_with, pipeline};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

const USAGE: &str = "usage: optfuzz whole|loops|passes|all programs|kernels|edges|laws|corners|mutants|all COUNT [FIRST]";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let word = |i: usize| args.get(i).map_or("all", |s| s.as_str());
    let number = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap_or_else(|_| usage()));
    let (count, first) = (number(2, 100_000), number(3, 0));
    let ways: Vec<Way> = WAYS.iter().copied().filter(|w| word(0) == "all" || w.name == word(0)).collect();
    let sources: Vec<_> = SOURCES.iter().filter(|s| word(1) == "all" || s.0 == word(1)).collect();
    if ways.is_empty() || sources.is_empty() {
        usage();
    }
    let known: Vec<Case> = programs_in(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness")).into_iter().map(|p| p.1).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let share = count.div_ceil((ways.len() * sources.len()) as u64);
    let (mut total, mut failed) = (0, 0);
    for (source, kind) in sources.iter().copied() {
        for way in &ways {
            let (start, defined) = (Instant::now(), AtomicU64::new(0));
            let mut bad = 0;
            let mut at = first;
            while at < first + share {
                let n = way.chunk.min(first + share - at);
                let c = Campaign { source: *kind, known: known.clone(), ..Campaign::new(at, n) };
                for f in c.run(&|c| test(*kind, way, at, c, &defined)) {
                    bad += 1;
                    println!("{} {source} culprit: {}\n{f}\n", way.name, culprit(*kind, way, at, &f.reduced));
                }
                at += n;
            }
            let s = start.elapsed().as_secs_f64();
            println!("{} {source}: {share} programs from {first}, {} well defined, {bad} failures, {s:.1}s, {:.0} programs/s", way.name, defined.into_inner(), share as f64 / s);
            total += share;
            failed += bad;
        }
    }
    println!("{total} programs, {failed} failures");
    std::process::exit((failed > 0) as i32)
}

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2)
}

const SOURCES: [(&str, Source); 6] =
    [("laws", Source::Laws), ("programs", Source::Programs), ("kernels", Source::Kernels), ("edges", Source::Edges), ("corners", Source::Corners), ("mutants", Source::Mutants)];

#[derive(Clone, Copy)]
struct Way {
    name: &'static str,
    chunk: u64,
    run: fn(&mut Module, u64, &Opts),
}
const WAYS: [Way; 3] = [
    Way { name: "whole", chunk: 200_000, run: |m, _, o| drop(optimize(m, o)) },
    Way { name: "loops", chunk: 200_000, run: |m, _, _| only_loops(m) },
    Way { name: "passes", chunk: 256, run: some_passes },
];

fn only_loops(m: &mut Module) {
    let before = m.clone();
    for id in before.bodies.ids() {
        let Some(mut f) = m.bodies[id].take() else { continue };
        for _ in 0..2 {
            loops::optimize(&mut f, &before);
            f.compact();
        }
        m.bodies[id] = Some(f);
    }
}

fn some_passes(m: &mut Module, seed: u64, opts: &Opts) {
    let mut r = Rng::new(seed);
    let passes: Vec<_> = (0..r.range(1, 6)).map(|_| r.pick(pipeline::ALL)).collect();
    optimize_with(m, opts, &passes);
}

fn test(source: Source, way: &Way, at: u64, c: &Case, defined: &AtomicU64) -> Result<(), String> {
    let Ok(before) = source.expected(c) else { return Ok(()) };
    defined.fetch_add(1, Ordering::Relaxed);
    let mut m = c.module.clone();
    (way.run)(&mut m, at, &Opts { verify: true, ..Opts::from_env() });
    dream_ir::verify::module(&m).map_err(|e| format!("the transformed module is malformed: {e}"))?;
    source.compare(&before, &run(&m, c.entry, &c.mem, FUZZ_LIMITS))
}

fn culprit(source: Source, way: &Way, at: u64, c: &Case) -> String {
    let step = |m: &Module, id: FuncId, _: &str, before: &Function, after: &Function| {
        let with = |f: &Function| {
            let mut m = m.clone();
            m.bodies[id] = Some(f.clone());
            run(&m, c.entry, &c.mem, FUZZ_LIMITS)
        };
        source.compare(&with(before), &with(after))
    };
    let opts = Opts { verify: true, validate: Some(&step), ..Opts::from_env() };
    match guarded("the optimizer", || (way.run)(&mut c.module.clone(), at, &opts)) {
        Err(e) => e.lines().next().unwrap_or_default().to_string(),
        Ok(()) => format!("no single pass of `{}`", way.name),
    }
}
