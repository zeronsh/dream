#[path = "../../tests/common/mod.rs"]
mod common;
#[path = "../measure/mod.rs"]
mod measure;

use dream_codegen::{Ctx, estimate_loops};
use dream_cpu::Cpu;
use dream_fast::jit::Jit;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;
use measure::Cycles;

const VECTOR_ITERATIONS: i64 = 192;
const SCALAR_ITERATIONS: i64 = 1024;
const CALLS: i64 = 4;
const ROUNDS: usize = 200;
const CELLS: usize = 1536;
const APART: usize = 72;

#[repr(align(4096))]
struct Memory([f64; CELLS]);

fn iterations(name: &str) -> i64 {
    if name.starts_with("vec_") { VECTOR_ITERATIONS } else { SCALAR_ITERATIONS }
}

pub fn main() {
    let cpu = Cpu::named(&std::env::var("DREAM_CPU").unwrap_or("native".into())).expect("DREAM_CPU names a known CPU");
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/kernels/loops.ir");
    let m = parse_module(&std::fs::read_to_string(source).unwrap()).unwrap();
    dream_ir::verify::module(&m).unwrap();
    let code = common::compile_all(&m, cpu, 0);
    let jit = Jit::link(&m, &code);
    let filled = || Box::new(Memory(std::array::from_fn(|i| 1.0 + (i % 37) as f64 / 8.0)));
    let (input, mut output) = (filled(), filled());
    let mut counter = Cycles::open();
    let kernels: Vec<_> = m.bodies.iter().enumerate().map(|(i, body)| (FuncId(i as u32), body.as_ref().unwrap())).collect();
    let mut fewest = vec![[u64::MAX; 2]; kernels.len()];
    for _ in 0..ROUNDS {
        for ((id, _), best) in kernels.iter().zip(&mut fewest) {
            let run: extern "C" fn(*const f64, *mut f64, i64) -> i64 = unsafe { std::mem::transmute(jit.address(*id) as usize) };
            let n = iterations(&m.decls[*id].name);
            for (best, iterations) in best.iter_mut().zip([n, n / 4]) {
                *best = counter.fewest(8, || {
                    for _ in 0..CALLS {
                        std::hint::black_box(run(input.0.as_ptr(), output.0[APART..].as_mut_ptr(), iterations));
                    }
                }).min(*best);
            }
        }
    }
    println!("{:22} {:>9} {:>9} {:>7}   on {}", "loop", "predicted", "measured", "error", cpu.name);
    let (mut sum, mut worst) = (0.0f64, 0.0f64);
    for ((id, body), [long, short]) in kernels.iter().zip(fewest) {
        let loops = estimate_loops(&m, body, &Ctx { cpu, ..Ctx::default() });
        let [estimate] = &loops[..] else { panic!("one loop per kernel") };
        let n = iterations(&m.decls[*id].name);
        let measured = (long - short) as f64 / (CALLS * (n - n / 4)) as f64;
        let error = estimate.cycles / measured - 1.0;
        sum += error.abs();
        worst = worst.max(error.abs());
        println!("{:22} {:9.2} {:9.2} {:6.1}%", m.decls[*id].name, estimate.cycles, measured, error * 100.0);
    }
    println!("{} loops, mean error {:.1}%, largest {:.1}%", kernels.len(), sum / kernels.len() as f64 * 100.0, worst * 100.0);
}
