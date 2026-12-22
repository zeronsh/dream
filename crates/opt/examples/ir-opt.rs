use dream_opt::{Opts, optimize};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let quiet = args.iter().any(|a| a == "-q");
    let repeat: usize = args.iter().find_map(|a| a.strip_prefix("-n")).map_or(1, |n| n.parse().expect("-nCOUNT"));
    let path = args.iter().find(|a| !a.starts_with('-')).expect("usage: ir-opt [-q] [-nCOUNT] file.ir");
    let text = std::fs::read_to_string(path).expect("cannot read the input");
    let module = dream_ir::parse::parse_module(&text).unwrap_or_else(|e| panic!("{e}"));
    dream_ir::verify::module(&module).unwrap_or_else(|e| panic!("{e}"));
    let insts: usize = module.bodies.iter().flatten().map(|f| f.live_insts()).sum();
    let opts = Opts::from_env();
    let mut best = f64::INFINITY;
    let mut out = None;
    for _ in 0..repeat {
        let mut m = module.clone();
        let t = Instant::now();
        let stats = optimize(&mut m, &opts);
        best = best.min(t.elapsed().as_secs_f64());
        out = Some((m, stats));
    }
    let (m, stats) = out.unwrap();
    if opts.time {
        eprint!("{}", stats.timing);
    }
    eprintln!("{insts} instructions in {:.3} ms, {:.2} M/s", best * 1e3, insts as f64 / best / 1e6);
    if !quiet {
        print!("{m}");
    }
}
