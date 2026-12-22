pub mod alias;
pub mod canon;
pub mod checks;
pub mod edit;
pub mod licm;
pub mod poly;
pub mod scev;

use crate::pm::{Body, Change, Pass};
use dream_ir::{Function, Module};

pub const CANON: Pass = Pass { name: "loop-canon", run: |b| if has_loops(b) { Change::cfg(canon::run(&mut b.f)) } else { Change::None } };
pub const LICM: Pass = Pass { name: "licm", run: |b| if has_loops(b) { Change::cfg(licm::run(&mut b.f, b.cx.m)) } else { Change::None } };

fn has_loops(b: &mut Body) -> bool {
    !b.loops().loops.is_empty()
}

pub fn early(f: &mut Function, m: &Module) -> bool {
    let mut c = canon::run(f);
    c |= licm::run(f, m);
    c
}

pub fn optimize(f: &mut Function, m: &Module) -> bool {
    let mut c = early(f, m);
    c |= canon::simplify(f);
    let v = crate::vec::run(f, m);
    c |= !v.vector_headers.is_empty();
    c |= canon::simplify(f);
    c
}
