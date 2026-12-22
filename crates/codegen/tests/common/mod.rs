#![allow(dead_code)]
use dream_codegen::{Ctx, compile};
use dream_cpu::{Cpu, Features};
use dream_fast::jit::{Exit, Jit};
use dream_interp::diff::{FUZZ_LIMITS, Native, check_native, run, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::{FuncId, Module};
use dream_opt::ipo::CallGraph;
use dream_x64::abi::CALLER_SAVED;
use dream_x64::obj::Code;
use std::time::Duration;

const LIMIT: Duration = Duration::from_millis(20);

pub fn runnable() -> Vec<&'static Cpu> {
    let have = Features::of_this_machine();
    Cpu::names().filter_map(Cpu::named).filter(|c| c.features.minus(have).is_empty()).collect()
}

pub fn compile_all(m: &Module, cpu: &Cpu, withheld_registers: u32) -> Vec<Option<Code>> {
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let components = CallGraph::build(m).components(m);
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(CALLER_SAVED, |c| c.clobbers);
        let code = compile(m, id, m.bodies[id].as_ref().unwrap(), &Ctx { clobbers: &clobbers, check: true, cpu, withheld_registers });
        done[id.0 as usize] = Some(code);
    }
    done
}

pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let cpus = runnable();
    execute_on(cpus[size(m) as usize / 7 % cpus.len()], m, f, mem)
}
fn size(m: &Module) -> u32 {
    m.bodies.iter().flatten().map(|b| b.insts.len()).sum::<usize>() as u32
}
pub fn execute_on(cpu: &Cpu, m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let size = size(m);
    let withheld_registers = if size % 3 == 0 { size / 3 % 7 } else { 0 };
    let jit = Jit::link(m, &compile_all(m, cpu, withheld_registers));
    match unsafe { jit.call(m, f, &[[mem.as_mut_ptr() as u64, 0, 0, 0]], Some(LIMIT)) } {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |w| w[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
        Exit::Left(status) => Native::Crashed(format!("the program left with {status}")),
    }
}

pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    let c = Case { module, entry, mem };
    let every = runnable().into_iter().try_for_each(|cpu| check_native(&c, &|m, f, mem| execute_on(cpu, m, f, mem)).map_err(|e| format!("{}: {e}", cpu.name)));
    if let Err(e) = every {
        let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
        panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], r.mem.get(256..352));
    }
    well_defined(&c).map(|_| ())
}
