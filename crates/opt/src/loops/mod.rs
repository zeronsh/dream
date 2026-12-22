pub mod alias;
pub mod bounds;
pub mod canon;
pub mod checks;
pub mod edit;
pub mod forms;
pub mod ivs;
pub mod licm;
pub mod poly;
pub mod scev;
pub mod small;
pub mod unroll;
pub mod unswitch;

use crate::pm::{Body, Change, Pass};
use dream_base::FxHashSet;
use dream_cpu::Cpu;
use dream_ir::{Block, Function, Module};

pub const EARLY: Pass = Pass { name: "loops-early", run: |b| if has_loops(b) { Change::cfg(early(&mut b.f, b.cx.m)) } else { Change::None } };
pub const MAIN: Pass = Pass { name: "loops", run: |b| if has_loops(b) { Change::cfg(main(&mut b.f, b.cx.m, b.cx.opts.cpu)) } else { Change::None } };

fn has_loops(b: &mut Body) -> bool {
    !b.loops().loops.is_empty()
}

pub fn early(f: &mut Function, m: &Module) -> bool {
    let mut c = canon::run(f);
    c |= ivs::run(f);
    c |= licm::run(f, m);
    c
}

pub fn main(f: &mut Function, m: &Module, cpu: &Cpu) -> bool {
    let mut c = canon::run(f);
    c |= small::run(f);
    c |= bounds::hoist(f);
    c |= forms::run(f, m);
    c |= unswitch::run(f);
    c |= crate::vec::open_nests(f, m, cpu);
    let v = crate::vec::run(f, m, cpu);
    let mut done: FxHashSet<Block> = v.remainders.into_iter().chain(v.vector_headers).collect();
    c |= !done.is_empty();
    c |= canon::simplify(f);
    if bounds::split(f, &mut done, cpu) {
        c = true;
        canon::simplify(f);
    }
    if unroll::full(f) {
        c = true;
        canon::run(f);
        licm::run(f, m);
    }
    c
}

pub fn optimize(f: &mut Function, m: &Module) -> bool {
    early(f, m) | main(f, m, Cpu::baseline())
}
