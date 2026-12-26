#![allow(dead_code)]
#[cfg_attr(target_arch = "aarch64", path = "a64.rs")]
#[cfg_attr(target_arch = "riscv64", path = "rv64.rs")]
#[cfg_attr(target_arch = "x86_64", path = "x64.rs")]
mod machine;

use dream_fast::jit::{Edge, Exit, Jit, between_guard_pages};
use dream_interp::diff::{Execute, Native, check_native_of, well_defined};
use dream_interp::fuzz::{Case, MEM_ALIGN};
use dream_ir::{FuncId, Module};
use dream_obj::{Code, Target};
use dream_validate::Report;
use std::cell::OnceCell;
use std::sync::Barrier;
use std::time::Duration;

#[allow(unused_imports)]
pub use machine::*;

pub const BACKEND: &str = "fast";
const LIMIT: Duration = Duration::from_millis(if cfg!(all(any(target_arch = "aarch64", target_arch = "riscv64"), target_os = "linux")) { 2000 } else if cfg!(target_os = "freebsd") { 200 } else { 20 });
pub const RANDOMS: u64 = 20000;
pub const TANGLES: u64 = 1500;
pub const BACKENDS: &[Execute<'static>] = &[&execute];

fn compile_all(m: &Module) -> Vec<Option<Code>> {
    m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile_for(Target::host(), m, i, b))).collect()
}
pub fn options() -> dream_opt::Opts<'static> {
    dream_opt::Opts { cpu: Target::host().baseline(), ..Default::default() }
}
pub fn frame_sizes(m: &Module) -> Vec<u32> {
    compile_all(m).iter().flatten().map(|c| c.frame_size).collect()
}
pub fn validate(m: &Module, report: &Report) -> Result<(), String> {
    let mut in_order = m.clone();
    in_order.decls.iter_mut().for_each(|d| d.given.clear());
    check_debug_code(&in_order, &compile_all(&in_order), report)
}
pub fn validate_every_way(m: &Module, report: &Report) -> Result<(), String> {
    validate(m, report)
}

fn edge(m: &Module, mem: &[u8]) -> Edge {
    let size: usize = m.bodies.iter().flatten().map(|b| b.insts.len()).sum();
    if size.is_multiple_of(4) || !mem.len().is_multiple_of(MEM_ALIGN as usize) { Edge::Start } else { Edge::End }
}
pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    execute_at(m, f, mem, edge(m, mem))
}
pub fn execute_at(m: &Module, f: FuncId, mem: &mut [u8], edge: Edge) -> Native {
    run_code(m, &compile_all(m), f, mem, edge)
}
fn run_code(m: &Module, code: &[Option<Code>], f: FuncId, mem: &mut [u8], edge: Edge) -> Native {
    let jit = Jit::link(m, code);
    match between_guard_pages(mem, edge, |p| unsafe { jit.call(m, f, &[[p as u64, 0, 0, 0]], Some(LIMIT)) }) {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |v| v[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
        Exit::Left(status) => Native::Crashed(format!("the program left with {status}")),
    }
}

pub fn on_threads(m: &Module, f: FuncId, threads: usize, words: usize, check: &dyn Fn(&[u64], &[i64])) {
    let jit = Jit::link(m, &compile_all(m));
    let mut shared = vec![0u64; words];
    let results = run_on_threads(&jit, m, f, threads, &mut shared);
    check(&shared, &results);
}
pub fn run_on_threads(jit: &Jit, m: &Module, f: FuncId, threads: usize, shared: &mut [u64]) -> Vec<i64> {
    let start = Barrier::new(threads);
    let at = shared.as_mut_ptr() as u64;
    let one = |k: usize| {
        start.wait();
        match unsafe { jit.call(m, f, &[[at, 0, 0, 0], [k as u64, 0, 0, 0]], None) } {
            Exit::Returned(v) => v[0][0] as i64,
            _ => panic!("a thread did not return"),
        }
    };
    std::thread::scope(|s| {
        let all: Vec<_> = (0..threads).map(|k| s.spawn({ let one = &one; move || one(k) })).collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    agree_on(module, entry, [mem])
}

pub fn agree_on_all(programs: Vec<(Module, FuncId, Vec<Vec<u8>>)>) -> usize {
    programs.into_iter().map(|(module, entry, memories)| agree_on_each(module, entry, memories).into_iter().filter(|r| r.is_ok()).count()).sum()
}

pub fn agree_on(module: Module, entry: FuncId, memories: impl IntoIterator<Item = Vec<u8>>) -> Result<(), String> {
    agree_on_each(module, entry, memories).into_iter().collect()
}

fn agree_on_each(module: Module, entry: FuncId, memories: impl IntoIterator<Item = Vec<u8>>) -> Vec<Result<(), String>> {
    let compiled: OnceCell<Vec<Option<Code>>> = OnceCell::new();
    let mut c = Case { module, entry, mem: vec![] };
    let one = |mem| {
        c.mem = mem;
        let want = well_defined(&c)?;
        if let Err(e) = check_native_of(&c, &want, &|m, f, mem| run_code(m, compiled.get_or_init(|| compile_all(m)), f, mem, edge(m, mem))) {
            panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], want.mem.get(256..352));
        }
        Ok(())
    };
    memories.into_iter().map(one).collect()
}

pub fn valid(m: &Module) {
    if let Err(e) = validate(m, &Report::default()) {
        panic!("{m}\n{e}");
    }
}
