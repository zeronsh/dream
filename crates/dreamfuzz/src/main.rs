mod behaviour;
mod interpret;
mod native;
mod pipeline;
mod system;

use dream::cli::Engine;
use dream_base::alloc::ThreadHeap;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

fn main() {
    dream_base::par::set_threads(1);
    for file in std::env::args().skip(1) {
        let text = std::fs::read_to_string(&file).unwrap();
        let t = std::time::Instant::now();
        let mut lap = { let mut last = t; move || { let n = std::time::Instant::now(); let d = n - last; last = n; d.as_secs_f64() * 1e3 } };
        let mut c = match pipeline::check(&text) {
            Ok(c) => c,
            Err(r) => { println!("{file}: {} {}", r.phase, r.render()); continue }
        };
        let check = lap();
        let (d, r) = match (c.lower(false), c.lower(true)) { (Ok(d), Ok(r)) => (d, r), (Err(r), _) | (_, Err(r)) => { println!("{file}: {} {}", r.phase, r.render()); continue } };
        let lower = lap();
        let i = pipeline::run_interpreted(&r, 1 << 28);
        let interp = lap();
        let f = pipeline::run_native(&d, Engine::Fast);
        let fast = lap();
        let o = pipeline::optimized(&r, &[]);
        let opt = lap();
        let n = pipeline::run_native(&o, Engine::Optimizing);
        let gen_ = lap();
        println!("{file}: check {check:.1} lower {lower:.1} interp {interp:.1} fast {fast:.1} opt {opt:.1} codegen {gen_:.1} {:?} {:?} {:?}", i.difference(&f), i.difference(&n), i.end);
        if i.difference(&f).is_some() && i.difference(&n).is_some() { print!("{}", i.describe()); }
    }
}
