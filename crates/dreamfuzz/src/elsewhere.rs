use crate::behaviour::{Behaviour, End};
use dream_ir::Module;
use dream_x64::obj::Code;

pub fn hosted(module: &Module) -> Module {
    module.clone()
}

pub fn run(_: &Module, _: &[Option<Code>]) -> Behaviour {
    Behaviour { stdout: vec![], stderr: vec![], end: End::Crash("this fuzzer runs programs on x86-64 Linux only".into()) }
}
