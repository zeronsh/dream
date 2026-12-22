#[cfg_attr(target_arch = "aarch64", path = "measure/a64.rs")]
#[cfg_attr(target_arch = "x86_64", path = "measure/x64.rs")]
mod instructions;
mod measure;

use dream_cpu::{Cpu, Kind, Pressure, Width};
use measure::Cycles;

const COPIES: usize = 48;
const ROUNDS: i64 = 20000;

struct Timing {
    kind: Kind,
    width: Width,
    latency: f64,
    rate: f64,
    chains: usize,
}

fn main() {
    let cpu = Cpu::native().expect("this machine cannot run the generated code");
    println!("{:14} {:>5} {:>9} {:>9} {:>9} {:>9}", cpu.name, "width", "latency", "measured", "1/rate", "measured");
    let timings = instructions::timings(&mut Cycles::open());
    let mut off = 0;
    for t in &timings {
        let c = cpu.cost(t.kind, t.width);
        let mut p = Pressure::default();
        p.add(&c, 1.0);
        let bound = p.cycles(cpu).max(c.latency as f64 / t.chains as f64);
        let wrong = (t.latency - c.latency as f64).abs() > 0.3 + 0.1 * c.latency as f64 || (t.rate - bound).abs() > 0.12 + 0.12 * bound;
        off += wrong as u32;
        println!("{:14} {:>5} {:9} {:9.2} {:9.2} {:9.2}{}", format!("{:?}", t.kind), if t.width == Width::B32 { 32 } else { 16 }, c.latency, t.latency, bound, t.rate, if wrong { "  differs" } else { "" });
    }
    println!("{} checked, {off} differ", timings.len());
}
