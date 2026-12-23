use crate::behaviour::Behaviour;

pub const PROCESSOR_TIME: u64 = 60;
pub const PROCESSOR_TIME_TO_COMPARE: u64 = PROCESSOR_TIME;

pub fn run(_: &[u8], _: u64) -> Behaviour {
    eprintln!("this fuzzer does not run programs of Windows");
    std::process::exit(2)
}
