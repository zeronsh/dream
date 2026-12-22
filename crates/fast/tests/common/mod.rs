#![allow(dead_code)]
#[cfg_attr(target_arch = "aarch64", path = "a64.rs")]
#[cfg_attr(target_arch = "x86_64", path = "x64.rs")]
mod machine;

use dream_fast::jit::{Edge, Exit, Jit, between_guard_pages};
use dream_interp::diff::{Execute, FUZZ_LIMITS, Native, check_native, run, well_defined};
use dream_interp::fuzz::{Case, MEM_ALIGN};
use dream_ir::{FuncId, Module};
use dream_obj::{Code, Target};
use dream_validate::Report;
use std::time::Duration;

#[allow(unused_imports)]
pub use machine::*;

pub const BACKEND: &str = "fast";
const LIMIT: Duration = Duration::from_millis(if cfg!(all(target_arch = "aarch64", target_os = "linux")) { 2000 } else { 20 });
pub const BACKENDS: &[Execute<'static>] = &[&execute];

fn compile_all(m: &Module) -> Vec<Option<Code>> {
    m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile_for(Target::host(), m, i, b))).collect()
}
pub fn validate(m: &Module, report: &Report) -> Result<(), String> {
    check_debug_code(m, &compile_all(m), report)
}

pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let size: usize = m.bodies.iter().flatten().map(|b| b.insts.len()).sum();
    let edge = if size % 4 == 0 || !mem.len().is_multiple_of(MEM_ALIGN as usize) { Edge::Start } else { Edge::End };
    execute_at(m, f, mem, edge)
}

pub fn execute_at(m: &Module, f: FuncId, mem: &mut [u8], edge: Edge) -> Native {
    let jit = Jit::link(m, &compile_all(m));
    match between_guard_pages(mem, edge, |p| unsafe { jit.call(m, f, &[[p as u64, 0, 0, 0]], Some(LIMIT)) }) {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |v| v[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
        Exit::Left(status) => Native::Crashed(format!("the program left with {status}")),
    }
}

pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    let c = Case { module, entry, mem };
    if let Err(e) = check_native(&c, &execute) {
        let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
        panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], r.mem.get(256..352));
    }
    well_defined(&c).map(|_| ())
}

pub fn valid(m: &Module) {
    if let Err(e) = validate(m, &Report::default()) {
        panic!("{m}\n{e}");
    }
}
