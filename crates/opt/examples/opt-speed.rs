use dream_interp::diff::Campaign;
use dream_ir::Module;
use dream_opt::{Opts, Timing, optimize};
use std::time::Instant;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

fn main() {
    let arg = |k: usize, default: u64| std::env::args().nth(k).map_or(default, |s| s.parse().expect("usage: opt-speed [programs] [rounds]"));
    let (programs, rounds) = (arg(1, 2000), arg(2, 5));
    dream_base::par::set_threads(1);
    let opts = Opts::from_env();
    for (name, c) in [("programs", Campaign::new(0, programs)), ("kernels", Campaign::kernels(0, programs))] {
        let modules: Vec<Module> = (0..programs).map(|s| c.case(s).module).collect();
        let count = |m: &[Module]| m.iter().flat_map(|m| m.bodies.iter().flatten()).map(|f| f.live_insts()).sum::<usize>();
        let insts = count(&modules);
        let mut best = f64::INFINITY;
        let mut timing = Timing::default();
        let mut out = 0;
        for round in 0..rounds {
            let mut work = modules.clone();
            let t = Instant::now();
            for m in &mut work {
                let stats = optimize(m, &opts);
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
}
