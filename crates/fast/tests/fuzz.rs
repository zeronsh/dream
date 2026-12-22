use dream_fast::jit::{Exit, Jit};
use dream_interp::diff::{Campaign, Native, check_native};
use dream_ir::{FuncId, Module};
use std::time::Duration;

const LIMIT: Duration = Duration::from_millis(10);

fn execute(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let code: Vec<_> = m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile(m, i, b))).collect();
    let jit = Jit::link(m, &code);
    match unsafe { jit.call(m, f, &[[mem.as_mut_ptr() as u64, 0, 0, 0]], Some(LIMIT)) } {
        Exit::Returned(v) => Native::Returned(v[0][0] as i64),
        Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
        Exit::Trapped(c) => Native::Trapped(Some(c)),
        Exit::TimedOut => Native::Crashed("the program did not finish".into()),
        Exit::Crashed(s) => Native::Crashed(s),
    }
}

#[test]
fn random_programs_agree_with_the_interpreter() {
    let number = |name: &str, default: u64| std::env::var(name).map_or(default, |s| s.parse().unwrap());
    let c = Campaign::new(number("FUZZ_FIRST", 0), number("FUZZ_COUNT", 20000));
    c.expect_clean(&|c| check_native(c, &execute));
}
