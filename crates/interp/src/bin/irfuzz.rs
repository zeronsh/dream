use dream_base::FxHashMap;
use dream_interp::Outcome;
use dream_interp::diff::*;
use std::time::Instant;

const USAGE: &str = "usage: irfuzz gen SEED | run SEED | stats COUNT [FIRST] | self COUNT [FIRST]";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap_or_else(|_| fail(&format!("not a number: {s}"))));
    let count = num(1, 1000);
    let campaign = Campaign::new(num(2, 0), count);
    let start = Instant::now();
    match args.first().map(|s| s.as_str()) {
        Some("gen") => print!("{}", campaign.case(count).module),
        Some("run") => {
            let c = campaign.case(count);
            let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
            println!("{:?} {} after {} steps", r.outcome, r.at, r.steps);
        }
        Some("stats") => stats(&campaign),
        Some("self") => report(&campaign, campaign.run(&|c| well_defined(c).map(|_| ())), start),
        _ => fail(USAGE),
    }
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
