#![allow(dead_code)]
use dream_codegen::{Ctx, compile};
use dream_fast::jit::{Exit, Jit};
use dream_interp::diff::{FUZZ_LIMITS, Native, check_native, run, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::{FuncId, Module};
use dream_x64::obj::Code;
use std::time::Duration;

const LIMIT: Duration = Duration::from_millis(20);

pub fn compile_all(m: &Module) -> Vec<Option<Code>> {
    let cx = Ctx { check: true, ..Ctx::default() };
    m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| compile(m, i, b, &cx))).collect()
}

pub fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let jit = Jit::link(m, &compile_all(m));
    match unsafe { jit.call(m, f, &[[mem.as_mut_ptr() as u64, 0, 0, 0]], Some(LIMIT)) } {
        Exit::Returned(v) => Native::Returned(v.first().map_or(0, |w| w[0] as i64)),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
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
