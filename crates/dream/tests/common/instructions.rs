#[cfg(target_os = "linux")]
mod counting {
    use std::fs::File;
    use std::io::Read;

    const PERF_EVENT_OPEN: i64 = 298;
    const INSTRUCTIONS: u64 = 1;
    const ATTEMPTS: usize = 50;
    const DISABLED: u64 = 1;
    const INHERIT: u64 = 1 << 1;
    const EXCLUDE_KERNEL: u64 = 1 << 5;
    const EXCLUDE_HYPERVISOR: u64 = 1 << 6;
    const ENABLE_ON_EXEC: u64 = 1 << 12;
    const CLOSE_ON_EXEC: u64 = 1 << 3;
    const CLOSE_FILE_ON_EXEC: i64 = 0x8_0000;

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
        let event = Event { kind: 0, size: size_of::<Event>() as u32, config: INSTRUCTIONS, period: 0, sample: 0, read: 0, flags, rest: [0; 10] };
        let file = unsafe { syscall(PERF_EVENT_OPEN, &event, 0i64, -1i64, -1i64, CLOSE_ON_EXEC) };
        (file >= 0).then(|| unsafe { std::os::fd::FromRawFd::from_raw_fd(file as i32) })
    }

    #[allow(dead_code)]
    pub fn are_counted() -> bool {
        counter().is_some()
    }

    #[allow(dead_code)]
    pub fn memory_can_be_filled_on_demand() -> bool {
        const USERFAULTFD: i64 = if cfg!(target_arch = "x86_64") { 323 } else { 282 };
        const USER_MODE_ONLY: i64 = 1;
        let file = unsafe { syscall(USERFAULTFD, CLOSE_FILE_ON_EXEC | USER_MODE_ONLY) };
        (file >= 0).then(|| unsafe { <File as std::os::fd::FromRawFd>::from_raw_fd(file as i32) }).is_some()
    }

    #[allow(dead_code)]
    pub fn counted<T>(run: impl FnMut() -> T) -> (T, Option<u64>) {
        counted_within(0..0, run)
    }

    #[allow(dead_code)]
    pub fn counted_within<T>(expected: std::ops::Range<u64>, mut run: impl FnMut() -> T) -> (T, Option<u64>) {
        let mut counts: Vec<u64> = vec![];
        for _ in 0..ATTEMPTS {
            let counter = counter();
            let result = run();
            let Some(mut counter) = counter else {
                super::tell_that_nothing_counts();
                return (result, None);
            };
            let mut read = [0; 8];
            counter.read_exact(&mut read).unwrap();
            let count = u64::from_le_bytes(read);
            if expected.contains(&count) || count > 0 && counts.iter().any(|c| c.abs_diff(count) <= count / 100) {
                return (result, Some(count));
            }
            counts.push(count);
        }
        panic!("no two counts of the same work agree: {counts:?}");
    }
}
#[cfg(target_os = "linux")]
#[allow(unused_imports)]
pub use counting::{are_counted, counted, counted_within, memory_can_be_filled_on_demand};

#[cfg(not(target_os = "linux"))]
#[allow(dead_code)]
pub fn are_counted() -> bool {
    false
}

#[cfg(not(target_os = "linux"))]
#[allow(dead_code)]
pub fn memory_can_be_filled_on_demand() -> bool {
    true
}

#[cfg(not(target_os = "linux"))]
#[allow(dead_code)]
pub fn counted<T>(run: impl FnMut() -> T) -> (T, Option<u64>) {
    counted_within(0..0, run)
}

#[cfg(not(target_os = "linux"))]
#[allow(dead_code)]
pub fn counted_within<T>(_: std::ops::Range<u64>, mut run: impl FnMut() -> T) -> (T, Option<u64>) {
    tell_that_nothing_counts();
    (run(), None)
}

fn tell_that_nothing_counts() {
    static TELL: std::sync::Once = std::sync::Once::new();
    TELL.call_once(|| {
        let line = format!("\nNOT MEASURED: {} passes without a check of its instructions, this machine does not count them\n", env!("CARGO_CRATE_NAME"));
        _ = std::io::Write::write_all(&mut std::io::stderr(), line.as_bytes());
    });
}
