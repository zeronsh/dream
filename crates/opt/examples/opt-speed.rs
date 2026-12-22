use dream_interp::diff::Campaign;
use dream_ir::Module;
use dream_opt::{Opts, Timing, optimize};
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

fn measure(name: &str, modules: &[Module], rounds: u64, opts: &Opts) {
    let count = |m: &[Module]| m.iter().flat_map(|m| m.bodies.iter().flatten()).map(|f| f.live_insts()).sum::<usize>();
    let insts = count(modules);
    let mut best = f64::INFINITY;
    let mut timing = Timing::default();
    let mut out = 0;
    for round in 0..rounds {
        let mut work = modules.to_vec();
        let t = Instant::now();
        for m in &mut work {
            let stats = optimize(m, opts);
            if round == 0 {
                timing.merge(&stats.timing);
            }
        }
        best = best.min(t.elapsed().as_secs_f64());
        out = count(&work);
    }
    if opts.time {
        print!("{timing}");
    }
    println!("{name}: {insts} instructions in, {out} out, {:.1} ms, {:.2} M/s", best * 1e3, insts as f64 / best / 1e6);
}

fn main() {
    dream_base::par::set_threads(1);
    let opts = Opts::from_env();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let numbers: Vec<u64> = args.iter().filter_map(|a| a.parse().ok()).collect();
    let files: Vec<Module> = args.iter().filter(|a| a.ends_with(".ir")).map(|a| dream_ir::parse::parse_module(&std::fs::read_to_string(a).unwrap()).unwrap()).collect();
    if !files.is_empty() {
        measure("files", &files, numbers.first().copied().unwrap_or(5), &opts);
        return;
    }
    let (programs, rounds) = (numbers.first().copied().unwrap_or(2000), numbers.get(1).copied().unwrap_or(5));
    for (name, c) in [("programs", Campaign::new(0, programs)), ("kernels", Campaign::kernels(0, programs))] {
        measure(name, &(0..programs).map(|s| c.case(s).module).collect::<Vec<_>>(), rounds, &opts);
    }
}
