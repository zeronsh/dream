#[cfg(target_os = "linux")]
mod counting {
    use std::fs::File;

    const PERF_EVENT_OPEN: i64 = 298;
    const INSTRUCTIONS: u64 = 1;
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

    pub fn open() -> Option<File> {
        let flags = DISABLED | INHERIT | EXCLUDE_KERNEL | EXCLUDE_HYPERVISOR | ENABLE_ON_EXEC;
        let event = Event { kind: 0, size: size_of::<Event>() as u32, config: INSTRUCTIONS, period: 0, sample: 0, read: 0, flags, rest: [0; 10] };
        let file = unsafe { syscall(PERF_EVENT_OPEN, &event, 0i64, -1i64, -1i64, CLOSE_ON_EXEC) };
        (file >= 0).then(|| unsafe { std::os::fd::FromRawFd::from_raw_fd(file as i32) })
    }
}
#[cfg(target_os = "linux")]
use counting::open;

#[cfg(not(target_os = "linux"))]
fn open() -> Option<std::fs::File> {
    None
}

pub fn counter() -> Option<std::fs::File> {
    static TELL: std::sync::Once = std::sync::Once::new();
    let file = open();
    if file.is_none() {
        TELL.call_once(|| {
            let line = format!("\nNOT MEASURED: {} passes without a check of its instructions, this machine does not count them\n", env!("CARGO_CRATE_NAME"));
            _ = std::io::Write::write_all(&mut std::io::stderr(), line.as_bytes());
        });
    }
    file
}
