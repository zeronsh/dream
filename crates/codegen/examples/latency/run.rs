#[cfg_attr(target_arch = "aarch64", path = "../measure/a64.rs")]
#[cfg_attr(target_arch = "x86_64", path = "../measure/x64.rs")]
mod instructions;
#[path = "../measure/mod.rs"]
mod measure;

use dream_cpu::{Cpu, Kind, Pressure, Width};
use measure::Cycles;

const COPIES: usize = 48;
const ROUNDS: i64 = 20000;

struct Timing {
    kinds: Vec<Kind>,
    width: Width,
    latency: Option<f64>,
    rate: f64,
    chains: usize,
}

pub fn main() {
    let cpu = Cpu::native().expect("this machine cannot run the generated code");
    println!("{:25} {:>5} {:>9} {:>9} {:>9} {:>9}", cpu.name, "width", "latency", "measured", "1/rate", "measured");
    let timings = instructions::timings(&mut Cycles::open());
    let mut off = 0;
    for t in &timings {
        let latency: f64 = t.kinds.iter().map(|k| cpu.cost(*k, t.width).latency as f64).sum();
        let mut p = Pressure::default();
        t.kinds.iter().for_each(|k| p.add(&cpu.cost(*k, t.width), 1.0));
        let bound = p.cycles(cpu).max(t.latency.map_or(0.0, |_| latency / t.chains as f64));
        let slow = t.latency.is_some_and(|l| (l - latency).abs() > 0.3 + 0.1 * latency);
        let wrong = slow || (t.rate - bound).abs() > 0.12 + 0.12 * bound;
        off += wrong as u32;
        let name = t.kinds.iter().map(|k| format!("{k:?}")).collect::<Vec<_>>().join("+");
        let measured = t.latency.map_or("-".into(), |l| format!("{l:.2}"));
        println!("{name:25} {:>5} {latency:9} {measured:>9} {bound:9.2} {:9.2}{}", if t.width == Width::B32 { 32 } else { 16 }, t.rate, if wrong { "  differs" } else { "" });
    }
    println!("{} checked, {off} differ", timings.len());
}
