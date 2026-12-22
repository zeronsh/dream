use std::fs::File;
use std::time::Duration;

pub const PROCESSOR_TIME: u64 = 20;
pub const SIGXFSZ: i32 = 25;
pub const LIMIT_CPU: i32 = 0;
pub const LIMIT_FILE: i32 = 1;

pub struct Limit {
    pub soft: u64,
    pub hard: u64,
}

pub enum Ending {
    Done(String),
    Panicked(String),
    Crashed(String),
    Hung,
}

fn refuse() -> ! {
    eprintln!("this fuzzer runs on Linux only");
    std::process::exit(2)
}

pub unsafe fn prlimit(_: i32, _: i32, _: *const Limit, _: *mut Limit) -> i32 {
    refuse()
}
pub fn memory_file() -> File {
    refuse()
}
pub fn ends_within(_: u32, _: Duration) -> bool {
    refuse()
}
pub fn prepare() {
    refuse()
}
pub fn run(_: impl FnOnce() -> String) -> Ending {
    refuse()
}
pub fn say(line: &str) {
    println!("{line}");
}
