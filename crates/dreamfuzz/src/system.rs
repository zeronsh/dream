const fn by_processor(x64: i64, a64: i64) -> i64 {
    if cfg!(target_arch = "aarch64") { a64 } else { x64 }
}

pub const READ: i64 = by_processor(0, 63);
pub const WRITE: i64 = by_processor(1, 64);
pub const CLOSE: i64 = by_processor(3, 57);
pub const MMAP: i64 = by_processor(9, 222);
pub const MPROTECT: i64 = by_processor(10, 226);
pub const MUNMAP: i64 = by_processor(11, 215);
pub const MREMAP: i64 = by_processor(25, 216);
pub const MADVISE: i64 = by_processor(28, 233);
pub const EXIT: i64 = by_processor(60, 93);
pub const SCHED_GETAFFINITY: i64 = by_processor(204, 123);
pub const CLOCK_GETTIME: i64 = by_processor(228, 113);
pub const EXIT_GROUP: i64 = by_processor(231, 94);
pub const EPOLL_CREATE: i64 = by_processor(291, 20);
pub const IO_URING_SETUP: i64 = 425;
pub const EPOLL_PWAIT2: i64 = 441;
pub const BAD_FILE: i64 = -9;
pub const NOT_AVAILABLE: i64 = -38;
