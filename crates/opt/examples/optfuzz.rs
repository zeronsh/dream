use dream_cpu::Cpu;
use dream_interp::diff::*;
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::{FuncId, Function, Inst, Mem, Module};
use dream_opt::{Opts, loops, optimize, optimize_with, pipeline};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

const USAGE: &str = "usage: optfuzz whole|loops|passes|all programs|kernels|edges|laws|rings|corners|mutants|all COUNT [FIRST]";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let narrow = std::env::var_os("NARROW").is_some();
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
                let n = (CHUNK - at % CHUNK).min(first + share - at);
                let c = Campaign { source: *kind, known: known.clone(), narrow, ..Campaign::new(at, n) };
                let turn = at / CHUNK;
                for f in c.run(&|c| test(*kind, way, turn, c, &defined)) {
                    bad += 1;
                    println!("{} {source} {} culprit: {}\n{f}\n", way.name, options(turn, narrow).cpu.name, culprit(*kind, way, turn, &f.reduced));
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

const SOURCES: [(&str, Source); 7] = [
    ("laws", Source::Laws),
    ("programs", Source::Programs),
    ("kernels", Source::Kernels),
    ("edges", Source::Edges),
    ("rings", Source::Rings),
    ("corners", Source::Corners),
    ("mutants", Source::Mutants),
];

#[derive(Clone, Copy)]
struct Way {
    name: &'static str,
    run: fn(&mut Module, u64, &Opts),
}
const CHUNK: u64 = 256;
const WAYS: [Way; 3] = [
    Way { name: "whole", run: whole },
    Way { name: "loops", run: |m, _, o| only_loops(m, o.cpu) },
    Way { name: "passes", run: some_passes },
];

fn options(turn: u64, narrow: bool) -> Opts<'static> {
    const WIDE: [&str; 8] = ["x86-64-v3", "znver5", "x86-64-v3", "apple-m1", "cortex-a72", "neoverse-v2", "rva23", "rv64gc"];
    const NARROW: [&str; 4] = ["wasm", "x86-64-v3", "wasm-relaxed", "wasm"];
    let cpus = if narrow { &NARROW[..] } else { &WIDE };
    let mut o = Opts { verify: true, small: turn % 5 == 2, ..Opts::from_env() };
    if std::env::var_os("DREAM_CPU").is_none() {
        o.cpu = Cpu::named(cpus[turn as usize % cpus.len()]).unwrap();
    }
    o
}

fn whole(m: &mut Module, turn: u64, o: &Opts) {
    if turn % 2 == 1 {
        dream_ir::blocks::share_all(m);
    }
    optimize(m, o);
}

fn only_loops(m: &mut Module, cpu: &Cpu) {
    let before = m.clone();
    for id in before.bodies.ids() {
        let Some(mut f) = m.bodies[id].take() else { continue };
        for _ in 0..2 {
            loops::optimize_for(&mut f, &before, cpu);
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

fn fitting(c: &Case, cpu: &Cpu) -> Option<Case> {
    if cpu.has_vectors() {
        return Some(c.clone());
    }
    let mut m = c.module.clone();
    for f in m.bodies.iter_mut().flatten() {
        for n in f.insts.iter_mut() {
            match &mut n.op {
                Inst::Digest(..) | Inst::Sha(..) => return None,
                Inst::Load(.., m) | Inst::Store(.., m) => m.flags &= !Mem::VOLATILE,
                _ => {}
            }
        }
    }
    m.without_vectors();
    dream_ir::verify::module(&m).ok()?;
    Some(Case { module: m, ..c.clone() })
}

fn test(source: Source, way: &Way, turn: u64, c: &Case, defined: &AtomicU64) -> Result<(), String> {
    let opts = options(turn, c.module.narrow);
    let Some(c) = &fitting(c, opts.cpu) else { return Ok(()) };
    let Ok(before) = source.expected(c) else { return Ok(()) };
    defined.fetch_add(1, Ordering::Relaxed);
    let mut m = c.module.clone();
    (way.run)(&mut m, turn, &opts);
    dream_ir::verify::module(&m).map_err(|e| format!("the transformed module is malformed: {e}"))?;
    source.compare(&before, &m, c)
}

fn culprit(source: Source, way: &Way, turn: u64, c: &Case) -> String {
    let Some(c) = &fitting(c, options(turn, c.module.narrow).cpu) else { return "none".into() };
    let step = |m: &Module, id: FuncId, _: &str, before: &Function, after: &Function| {
        let with = |f: &Function| {
            let mut m = m.clone();
            m.bodies[id] = Some(f.clone());
            m
        };
        source.compare(&run(&with(before), c.entry, &c.mem, FUZZ_LIMITS), &with(after), c)
    };
    let opts = Opts { validate: Some(&step), ..options(turn, c.module.narrow) };
    match guarded("the optimizer", || (way.run)(&mut c.module.clone(), turn, &opts)) {
        Err(e) => e.lines().next().unwrap_or_default().to_string(),
        Ok(()) => format!("no single pass of `{}`", way.name),
    }
}
