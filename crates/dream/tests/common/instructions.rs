#[cfg(target_os = "linux")]
mod counting {
    use std::fs::File;
    use std::io::Read;

    const PERF_EVENT_OPEN: i64 = 298;
    const INSTRUCTIONS: u64 = 1;
    const WITH_ITS_TIMES: u64 = 3;
    const ATTEMPTS: usize = 50;
    const DISABLED: u64 = 1;
    const INHERIT: u64 = 1 << 1;
    const EXCLUDE_KERNEL: u64 = 1 << 5;
    const EXCLUDE_HYPERVISOR: u64 = 1 << 6;
    const ENABLE_ON_EXEC: u64 = 1 << 12;
    const CLOSE_ON_EXEC: u64 = 1 << 3;

    unsafe extern "C" {
        fn syscall(number: i64, ...) -> i64;
    }

    #[repr(C)]
    struct Event {
        kind: u32,
        size: u32,
        config: u64,
        period: u64,
        sample: u64,
        read: u64,
        flags: u64,
        rest: [u64; 10],
    }

    fn counter() -> Option<File> {
        let flags = DISABLED | INHERIT | EXCLUDE_KERNEL | EXCLUDE_HYPERVISOR | ENABLE_ON_EXEC;
        let event = Event { kind: 0, size: size_of::<Event>() as u32, config: INSTRUCTIONS, period: 0, sample: 0, read: WITH_ITS_TIMES, flags, rest: [0; 10] };
        let file = unsafe { syscall(PERF_EVENT_OPEN, &event, 0i64, -1i64, -1i64, CLOSE_ON_EXEC) };
        (file >= 0).then(|| unsafe { std::os::fd::FromRawFd::from_raw_fd(file as i32) })
    }

    pub fn counted<T>(mut run: impl FnMut() -> T) -> (T, Option<u64>) {
        for _ in 0..ATTEMPTS {
            let counter = counter();
            let result = run();
            let Some(mut counter) = counter else { return (result, None) };
            let mut read = [0; 24];
            counter.read_exact(&mut read).unwrap();
            let [instructions, enabled, counting] = [0, 8, 16].map(|at| u64::from_le_bytes(read[at..at + 8].try_into().unwrap()));
            if instructions > 0 && counting == enabled {
                return (result, Some(instructions));
            }
        }
        panic!("others use the counters of this processor all the time");
    }
}
#[cfg(target_os = "linux")]
pub use counting::counted;

#[cfg(not(target_os = "linux"))]
pub fn counted<T>(mut run: impl FnMut() -> T) -> (T, Option<u64>) {
    (run(), None)
}
