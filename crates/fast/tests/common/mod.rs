use dream_fast::jit::{Exit, Jit};
use dream_interp::diff::{FUZZ_LIMITS, Native, check_native, run, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::{FuncId, Module};
use std::time::Duration;

const LIMIT: Duration = Duration::from_millis(20);

pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let code: Vec<_> = m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile(m, i, b))).collect();
    let jit = Jit::link(m, &code);
    match unsafe { jit.call(m, f, &[[mem.as_mut_ptr() as u64, 0, 0, 0]], Some(LIMIT)) } {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |v| v[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
        Exit::Left(status) => Native::Crashed(format!("the program left with {status}")),
    }
}

#[allow(dead_code)]
pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    let c = Case { module, entry, mem };
    if let Err(e) = check_native(&c, &execute) {
        let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
        panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], r.mem.get(256..352));
    }
    well_defined(&c).map(|_| ())
}
