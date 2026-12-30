#![allow(dead_code)]
#[cfg_attr(target_arch = "aarch64", path = "../../../fast/tests/common/a64.rs")]
#[cfg_attr(target_arch = "riscv64", path = "../../../fast/tests/common/rv64.rs")]
#[cfg_attr(target_arch = "x86_64", path = "../../../fast/tests/common/x64.rs")]
mod machine;

use dream_codegen::{Ctx, ahead, compile_begun, features_used};
use dream_cpu::{Arch, Cpu, Features};
use dream_fast::jit::{Edge, Exit, Jit, between_guard_pages};
use dream_interp::diff::{Execute, Native, check_native_of, well_defined};
use dream_interp::fuzz::{Case, MEM_ALIGN};
use dream_ir::{DigestOp, FuncId, Inst, Module, Sig, Type};
use dream_opt::ipo::CallGraph;
use dream_obj::{Code, Target};
use dream_validate::Report;
use std::cell::OnceCell;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Barrier, LazyLock};
use std::time::Duration;

#[allow(unused_imports)]
pub use machine::*;

pub const BACKEND: &str = "optimizing";
const LIMIT: Duration = Duration::from_millis(if cfg!(all(any(target_arch = "aarch64", target_arch = "riscv64"), target_os = "linux")) { 2000 } else if cfg!(target_os = "freebsd") { 200 } else { 20 });
pub const RANDOMS: u64 = 10000;
pub const TANGLES: u64 = 400;
pub const BACKENDS: &[Execute<'static>] = &[&execute, &execute_mixed];

fn asked() -> impl Iterator<Item = &'static Cpu> {
    let only = std::env::var("FUZZ_CPU").ok();
    Cpu::all(Target::host().arch).filter(move |c| only.as_ref().is_none_or(|o| *o == c.name))
}
pub fn runnable() -> Vec<&'static Cpu> {
    static FOUND: LazyLock<Vec<&'static Cpu>> = LazyLock::new(|| {
        let have = Features::of_this_machine();
        asked().filter(|c| features_used(c.arch, c.features).minus(have).is_empty()).collect()
    });
    FOUND.clone()
}

pub fn options() -> dream_opt::Opts<'static> {
    let chosen = std::env::var("FUZZ_CPU").ok().and_then(|n| Cpu::named(&n));
    dream_opt::Opts { cpu: chosen.unwrap_or(Target::host().baseline()), ..Default::default() }
}

pub fn compile_all(m: &Module, cpu: &Cpu, withheld_registers: u32) -> Vec<Option<Code>> {
    compile_mixed(m, cpu, withheld_registers, &|_| false)
}

pub fn compile_mixed(m: &Module, cpu: &Cpu, withheld_registers: u32, debug: &dyn Fn(FuncId) -> bool) -> Vec<Option<Code>> {
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let mut in_order = None;
    if m.bodies.ids().any(debug) && m.decls.iter().any(|d| !d.given.is_empty()) {
        in_order.insert(m.clone()).decls.iter_mut().for_each(|d| d.given.clear());
    }
    let m = in_order.as_ref().unwrap_or(m);
    let target = Target::host();
    let scalar_calls = cfg!(target_arch = "riscv64") && m.bodies.ids().any(debug);
    let components = CallGraph::build(m).components();
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map(|c| c.clobbers);
        let body = m.bodies[id].as_ref().unwrap();
        let code = if debug(id) {
            dream_fast::compile_on(target, cpu.arch == Arch::X64 && !cpu.has_avx(), m, id, body)
        } else {
            let told = AtomicU64::new(0);
            let cx = Ctx { small: id.0 % 4 == 3, check: true, cpu, withheld_registers, target, scalar_calls, ..Ctx::default() };
            let begun = if id.0 % 2 == 1 { ahead(m, id, body, &cx) } else { None };
            let code = compile_begun(m, id, body, &Ctx { clobbers: &clobbers, tell: &|c| told.store(c, Relaxed), ..cx }, begun);
            assert!([0, code.clobbers].contains(&told.into_inner()));
            code
        };
        done[id.0 as usize] = Some(code);
    }
    let told = follow(m, &done, cpu, m.bodies.ids().any(debug));
    assert!(told.wrong.is_empty(), "@{}: {}{}", m.decls[told.wrong[0].0].name, told.wrong[0].1, dream_follow::known_limit(&told.wrong[0].1));
    done
}
pub fn follow(m: &Module, code: &[Option<Code>], cpu: &Cpu, some_debug: bool) -> dream_follow::Told {
    dream_follow::program(m, code, Target::host(), dream_follow::Vectors::passed_by(Target::host(), cpu, some_debug), true)
}
pub fn varied_code(m: &Module, mixed: bool) -> (Vec<Option<Code>>, &'static Cpu) {
    let cpu = one_of(asked().collect(), m, mixed as usize);
    (if mixed { compile_mixed(m, cpu, withheld(m), &|f| is_debug(m, f)) } else { compile_all(m, cpu, withheld(m)) }, cpu)
}
fn is_debug(m: &Module, f: FuncId) -> bool {
    size(m).wrapping_add(f.0).wrapping_mul(0x9e37_79b9) >> 31 == 0
}

fn size(m: &Module) -> u32 {
    m.bodies.iter().flatten().map(|b| b.insts.len()).sum::<usize>() as u32
}
const HALVES_IN_RESULTS: u32 = 13;
const HALVES_IN_RESULTS_OF_C: u32 = 2;

pub fn fits(cpu: &Cpu, m: &Module) -> bool {
    let is_newer = |i: &Inst| matches!(i, Inst::Fma(..) | Inst::Digest(DigestOp::MulLow52 | DigestOp::MulHigh52 | DigestOp::ExtractBits | DigestOp::DepositBits, ..));
    let halves = |tys: &[Type]| tys.iter().filter(|t| !t.is_gpr()).map(|t| t.bytes().div_ceil(16)).sum::<u32>();
    let returns = |s: &Sig| halves(&s.rets).max(s.errs.as_deref().map_or(0, halves)) <= if s.conv.is_own() { HALVES_IN_RESULTS } else { HALVES_IN_RESULTS_OF_C };
    cpu.arch != Arch::X64 || cpu.has_avx() || m.decls.iter().map(|d| &d.sig).chain(m.sigs.iter()).all(returns) && !m.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| is_newer(&i.op)))
}
fn varied_cpu(m: &Module, turn: usize) -> &'static Cpu {
    one_of(runnable(), m, turn)
}
fn one_of(all: Vec<&'static Cpu>, m: &Module, turn: usize) -> &'static Cpu {
    let cpus: Vec<_> = all.into_iter().filter(|c| fits(c, m)).collect();
    if cpus.is_empty() { Target::host().baseline() } else { cpus[(size(m) as usize / 7 + turn) % cpus.len()] }
}
fn withheld(m: &Module) -> u32 {
    let size = size(m);
    if size % 3 == 0 { size / 3 % MOST_WITHHELD } else { 0 }
}
#[cfg(target_arch = "x86_64")]
const MOST_WITHHELD: u32 = 7;
#[cfg(target_arch = "x86_64")]
fn check_code(m: &Module, code: &[Option<Code>], cpu: &'static Cpu, report: &Report) -> Result<(), String> {
    let halved = (!cpu.has_avx()).then(|| m.halved_to(16));
    dream_validate::Machine { m, code, helpers: &[], expand: Some(&|f| dream_codegen::expand(f, &Ctx { cpu, ..Ctx::default() })), system: dream_obj::Target::host().os, halved: halved.as_ref() }.check_all(report, BACKEND)
}
#[cfg(target_arch = "aarch64")]
const MOST_WITHHELD: u32 = 19;
#[cfg(target_arch = "riscv64")]
const MOST_WITHHELD: u32 = 14;
#[cfg(any(target_arch = "aarch64", target_arch = "riscv64"))]
fn check_code(m: &Module, code: &[Option<Code>], _: &'static Cpu, report: &Report) -> Result<(), String> {
    check_debug_code(m, code, report)
}
pub fn frame_sizes(m: &Module) -> Vec<u32> {
    compile_all(m, Target::host().baseline(), 0).iter().flatten().map(|c| c.frame_size).collect()
}
pub fn validate(m: &Module, report: &Report) -> Result<(), String> {
    let cpu = one_of(asked().collect(), m, 0);
    let code = compile_all(m, cpu, withheld(m));
    check_code(m, &code, cpu, report)
}
pub fn validate_every_way(m: &Module, report: &Report) -> Result<(), String> {
    asked().filter(|c| fits(c, m)).flat_map(|cpu| (0..MOST_WITHHELD).map(move |n| (cpu, n))).try_for_each(|(cpu, n)| check_code(m, &compile_all(m, cpu, n), cpu, report).map_err(|e| format!("{} without {n} registers: {e}", cpu.name)))
}

pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    execute_on(varied_cpu(m, 0), m, f, mem)
}
pub fn execute_on(cpu: &Cpu, m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_mixed(cpu, m, f, mem, &|_| false)
}
pub fn execute_mixed(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_mixed(varied_cpu(m, 3), m, f, mem, &|f| is_debug(m, f))
}
pub fn execute_debug(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_mixed(Target::host().baseline(), m, f, mem, &|_| true)
}
pub fn execute_at(m: &Module, f: FuncId, mem: &mut [u8], edge: Edge) -> Native {
    run_code(m, &compile_all(m, varied_cpu(m, 0), 0), f, mem, edge)
}

fn run_mixed(cpu: &Cpu, m: &Module, f: FuncId, mem: &mut [u8], debug: &dyn Fn(FuncId) -> bool) -> Native {
    run_code(m, &compile_mixed(m, cpu, withheld(m), debug), f, mem, edge(m, mem))
}
fn edge(m: &Module, mem: &[u8]) -> Edge {
    if size(m).is_multiple_of(4) || !mem.len().is_multiple_of(MEM_ALIGN as usize) { Edge::Start } else { Edge::End }
}
pub fn run_code(m: &Module, code: &[Option<Code>], f: FuncId, mem: &mut [u8], edge: Edge) -> Native {
    let jit = Jit::link(m, code);
    match between_guard_pages(mem, edge, |p| unsafe { jit.call(m, f, &[[p as u64, 0, 0, 0]], Some(LIMIT)) }) {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |w| w[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
        Exit::Left(status) => Native::Crashed(format!("the program left with {status}")),
    }
}

pub fn on_threads(m: &Module, f: FuncId, threads: usize, words: usize, check: &dyn Fn(&[u64], &[i64])) {
    for cpu in runnable() {
        let jit = Jit::link(m, &compile_all(m, cpu, 0));
        let mut shared = vec![0u64; words];
        let results = run_on_threads(&jit, m, f, threads, &mut shared);
        check(&shared, &results);
    }
}
fn run_on_threads(jit: &Jit, m: &Module, f: FuncId, threads: usize, shared: &mut [u64]) -> Vec<i64> {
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
    let compiled: Vec<(&Cpu, OnceCell<Vec<Option<Code>>>)> = runnable().into_iter().filter(|cpu| fits(cpu, &module)).map(|cpu| (cpu, OnceCell::new())).collect();
    let mut c = Case { module, entry, mem: vec![] };
    let one = |mem| {
        c.mem = mem;
        let want = well_defined(&c)?;
        let on = |(cpu, code): &(&Cpu, OnceCell<Vec<Option<Code>>>)| {
            let run = |m: &Module, f: FuncId, mem: &mut [u8]| run_code(m, code.get_or_init(|| compile_all(m, cpu, withheld(m))), f, mem, edge(m, mem));
            check_native_of(&c, &want, &run).map_err(|e| format!("{}: {e}", cpu.name))
        };
        if let Err(e) = compiled.iter().try_for_each(on) {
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
