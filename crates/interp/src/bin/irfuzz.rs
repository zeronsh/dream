use dream_base::{FxHashMap, par};
use dream_interp::{Machine, Outcome, Val, Vm};
use dream_interp::diff::*;
use dream_interp::explore::test_refinement;
use dream_interp::fuzz::{Case, mutate};
use dream_interp::{mutate::mutate as change, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

const USAGE: &str = "usage: irfuzz gen SEED [SOURCE] | mutant SEED WAY [SOURCE] | run SEED | stats COUNT [FIRST] | self COUNT [FIRST] | fast COUNT [FIRST] | mutants COUNT [FIRST] | explore COUNT [FIRST] | prove COUNT [FIRST] [programs|kernels|edges|corners|native|tangles] [SECONDS] | bench FILE [N]";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap_or_else(|_| fail(&format!("not a number: {s}"))));
    let count = if args.first().is_some_and(|a| a == "bench") { 0 } else { num(1, 1000) };
    let campaign = Campaign::new(if matches!(args.first().map(|s| s.as_str()), Some("gen" | "mutant")) { 0 } else { num(2, 0) }, count);
    let start = Instant::now();
    match args.first().map(|s| s.as_str()) {
        Some("gen") => print!("{}", source(args.get(2), 0, 0).case(count).module),
        Some("mutant") => {
            print!("{}", broken(count, num(2, 0), &source(args.get(3), 0, 0).case(count).module));
        }
        Some("run") => {
            let c = campaign.case(count);
            let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
            println!("{:?} {} after {} steps", r.outcome, r.at, r.steps);
        }
        Some("stats") => stats(&campaign),
        Some("self") => report(&campaign, campaign.run(&|c| well_defined(c).map(|_| ())), start),
        Some("fast") => report(&campaign, campaign.run(&|c| check_native(c, &run_fast)), start),
        Some("explore") => explore(&campaign),
        Some("prove") => prove(&source(args.get(3), num(2, 0), count), num(4, u64::MAX)),
        Some("mutants") => report(&campaign, campaign.run(&mutant), start),
        Some("bench") => bench(args.get(1).unwrap_or_else(|| fail(USAGE)), num(2, 100)),
        _ => fail(USAGE),
    }
}

fn explore(c: &Campaign) {
    let (mut functions, mut idle, mut runs) = (0, 0, 0);
    let (mut broken, mut caught) = (0, 0);
    let start = Instant::now();
    for seed in c.first..c.first + c.count {
        let k = c.case(seed);
        let mut m = k.module.clone();
        mutate(seed, &mut m);
        for (id, f) in k.module.bodies.iter_enumerated() {
            let (f, g) = (f.as_ref().unwrap(), m.bodies[id].as_ref().unwrap());
            let n = test_refinement(&k.module, id, f, f, seed, 16).unwrap_or_else(|e| fail(&format!("seed {seed} {id}: {e}")));
            functions += 1;
            idle += (n == 0) as u32;
            runs += n;
            if verify::function(&k.module, g).is_ok() && f.insts.iter().zip(g.insts.iter()).any(|(a, b)| a.op != b.op) {
                broken += 1;
                caught += test_refinement(&k.module, id, f, g, seed, 16).is_err() as u32;
            }
        }
    }
    println!("{functions} functions, {idle} never ran, {:.1} runs each, {:.0}us per run", runs as f64 / functions as f64, start.elapsed().as_micros() as f64 / runs as f64 / 2.0);
    println!("{caught} of {broken} mutants caught");
}

fn source(name: Option<&String>, first: u64, count: u64) -> Campaign {
    match name.map(|s| s.as_str()) {
        None | Some("programs") => Campaign::new(first, count),
        Some("kernels") => Campaign::kernels(first, count),
        Some("edges") => Campaign::edges(first, count),
        Some("corners") => Campaign::corners(first, count),
        Some("native") => Campaign::native(first, count),
        Some("tangles") => Campaign::tangles(first, count),
        _ => fail(USAGE),
    }
}

const MUTANTS: u64 = 4;
const RUNS: u32 = 12;

fn broken(seed: u64, k: u64, m: &Module) -> Module {
    let mut m = m.clone();
    if k == 0 {
        mutate(seed, &mut m);
    } else {
        change(&mut m, &mut Rng::new(seed.wrapping_mul(MUTANTS) + k), k as usize);
    }
    m
}

fn prove(c: &Campaign, seconds: u64) {
    let tally = Mutex::new([0u64; 5]);
    let reasons: Mutex<FxHashMap<String, (u64, String)>> = Mutex::default();
    let start = Instant::now();
    let over = AtomicBool::new(false);
    par::par_for(c.count as usize, 4, |i| {
        if over.load(Relaxed) {
            return;
        }
        if start.elapsed().as_secs() >= seconds {
            over.store(true, Relaxed);
        }
        let seed = c.first + i as u64;
        let k = c.case(seed);
        let mut n = [0; 5];
        for (id, f) in k.module.bodies.iter_enumerated().filter(|_| seed % 16 == 0) {
            let f = f.as_ref().unwrap();
            let mut same = f.clone();
            same.compact();
            let r = dream_interp::validate::prove(&k.module, f, &same);
            n[0] += 1;
            n[1] += r.is_ok() as u64;
            if let Err(e) = r {
                let kind = failure_kind(&e);
                reasons.lock().unwrap().entry(kind).or_insert((0, format!("seed {seed} {id}: {e}"))).0 += 1;
            }
        }
        for way in 0..MUTANTS {
            let m = broken(seed, way, &k.module);
            for (id, f) in k.module.bodies.iter_enumerated() {
                let (f, g) = (f.as_ref().unwrap(), m.bodies[id].as_ref().unwrap());
                if f.sig != g.sig || f == g || verify::function(&k.module, g).is_err() {
                    continue;
                }
                n[2] += 1;
                let Err(e) = test_refinement(&k.module, id, f, g, seed, RUNS) else { continue };
                n[3] += 1;
                if dream_interp::validate::prove(&k.module, f, g).is_ok() {
                    n[4] += 1;
                    println!("UNSOUND seed {seed} mutant {way} {id}: {e}");
                }
            }
        }
        tally.lock().unwrap().iter_mut().zip(n).for_each(|(a, b)| *a += b);
    });
    let [all, proven, mutants, refuted, wrong] = tally.into_inner().unwrap();
    println!("{proven} of {all} unchanged functions proven, {refuted} of {mutants} mutants are wrong, {wrong} of them proven, {:.1}s", start.elapsed().as_secs_f64());
    let mut v: Vec<_> = reasons.into_inner().unwrap().into_values().collect();
    v.sort_by_key(|r| std::cmp::Reverse(r.0));
    for (n, e) in v.iter().take(12) {
        println!("{n:>6}  {}", e.chars().take(400).collect::<String>());
    }
    std::process::exit((wrong != 0) as i32);
}

fn mutant(c: &Case) -> Result<(), String> {
    let mut k = c.clone();
    mutate(c.mem.iter().fold(0, |h: u64, b| h.wrapping_mul(31).wrapping_add(*b as u64)), &mut k.module);
    if verify::module(&k.module).is_err() {
        return Ok(());
    }
    run_fast_with(&k.module, k.entry, &mut k.mem.clone(), 1_000_000);
    check_native(&k, &run_fast).or_else(|e| if run(&k.module, k.entry, &k.mem, FUZZ_LIMITS).loaded_undefined { Ok(()) } else { Err(e) })
}

fn bench(path: &str, n: u64) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    let m = parse_module(&text).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    verify::module(&m).unwrap_or_else(|e| fail(&e));
    let f = m.find("main").unwrap_or_else(|| fail("no @main"));
    let steps = |n: u64| {
        let mut k = Machine::new(&m);
        let t = Instant::now();
        let o = k.call(f, &[Val::i64(n as i64)]);
        (k.limits.fuel - k.fuel, t.elapsed().as_secs_f64(), o)
    };
    let (small, large) = (n / 100, n / 100 * 2);
    let ((a, _, _), (b, slow, _)) = (steps(small), steps(large));
    let total = a as f64 + (b - a) as f64 * (n - small) as f64 / (large - small) as f64;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let mut vm = Vm::new(&m);
        let t = Instant::now();
        let o = vm.call(f, &[Val::i64(n as i64)]);
        best = best.min(t.elapsed().as_secs_f64());
        if !matches!(o, Outcome::Returned(_)) {
            fail(&format!("{o:?}"));
        }
    }
    println!("{path}: fast {:.0}M instructions/s, checked {:.0}M instructions/s", total / best / 1e6, b as f64 / slow / 1e6);
}

fn fail(m: &str) -> ! {
    eprintln!("{m}");
    std::process::exit(2)
}

fn report(c: &Campaign, f: Vec<Failure>, start: Instant) {
    for x in &f {
        println!("{x}\n");
    }
    let s = start.elapsed().as_secs_f64();
    println!("{} programs, {} failures, {:.1}s, {:.0} programs/s", c.count, f.len(), s, c.count as f64 / s);
    std::process::exit(!f.is_empty() as i32)
}

fn stats(c: &Campaign) {
    let mut outcomes: FxHashMap<String, u64> = FxHashMap::default();
    let mut ops: FxHashMap<String, u64> = FxHashMap::default();
    let (mut steps, mut insts) = (0, 0);
    let start = Instant::now();
    for seed in c.first..c.first + c.count {
        let k = c.case(seed);
        let r = run(&k.module, k.entry, &k.mem, FUZZ_LIMITS);
        let o = match &r.outcome {
            Outcome::Returned(_) => "returned".into(),
            Outcome::Trapped(c, _) => format!("trap {c}"),
            Outcome::UndefinedBehaviour(_) => "ub".into(),
            o => format!("{o:?}"),
        };
        *outcomes.entry(o).or_default() += 1;
        steps += r.steps;
        for f in k.module.bodies.iter().flatten() {
            for b in f.blocks.iter() {
                insts += b.insts.len() + 1;
                for i in &b.insts {
                    let s = format!("{:?}", f.insts[*i].op);
                    *ops.entry(s.split(['(', ' ']).next().unwrap().into()).or_default() += 1;
                }
                let s = format!("{:?}", b.term);
                *ops.entry(s.split(['(', ' ']).next().unwrap().into()).or_default() += 1;
            }
        }
    }
    let per = |x: u64| x as f64 / c.count as f64;
    println!("{:.1} instructions and {:.1} steps per program, {:.1}us each", per(insts as u64), per(steps), start.elapsed().as_micros() as f64 / c.count as f64);
    for t in [outcomes, ops] {
        let mut v: Vec<_> = t.into_iter().collect();
        v.sort_by_key(|(k, n)| (std::cmp::Reverse(*n), k.clone()));
        println!("{}", v.iter().map(|(k, n)| format!("{k} {:.2}", per(*n))).collect::<Vec<_>>().join(", "));
    }
}
