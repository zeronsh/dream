use std::sync::atomic::{AtomicU64, Ordering};

const USAGE_VERSION: i32 = 4;
const CYCLES: usize = 32;
static KEPT: AtomicU64 = AtomicU64::new(0);

unsafe extern "C" {
    fn proc_pid_rusage(process: i32, version: i32, usage: *mut u64) -> i32;
}

pub struct Cycles;
impl Cycles {
    pub fn open() -> Cycles {
        Cycles
    }
    pub fn read(&mut self) -> u64 {
        let mut usage = [0u64; 40];
        assert_eq!(unsafe { proc_pid_rusage(std::process::id() as i32, USAGE_VERSION, usage.as_mut_ptr()) }, 0);
        KEPT.store(usage[0], Ordering::Relaxed);
        usage[CYCLES]
    }
}
