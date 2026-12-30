use dream_obj::Arch;

pub const READ: i64 = 0;
pub const WRITE: i64 = 1;
pub const CLOSE: i64 = 3;
pub const MMAP: i64 = 9;
pub const MPROTECT: i64 = 10;
pub const MUNMAP: i64 = 11;
pub const MREMAP: i64 = 25;
pub const MINCORE: i64 = 27;
pub const MADVISE: i64 = 28;
pub const DONTNEED: u64 = 4;
pub const INSTALLS_A_GUARD: u64 = 102;
pub const MOVES_AND_LEAVES: u64 = 5;
pub const PROCESS_MADVISE: i64 = 440;
pub const EXIT: i64 = 60;
pub const SCHED_GETAFFINITY: i64 = 204;
pub const FUTEX: i64 = 202;
pub const CLOCK_GETTIME: i64 = 228;
pub const EXIT_GROUP: i64 = 231;
pub const EPOLL_CREATE: i64 = 291;
pub const IO_URING_SETUP: i64 = 425;
pub const EPOLL_PWAIT2: i64 = 441;
pub const BAD_FILE: i64 = -9;
pub const TIME_IS_UP: i64 = -110;
pub const NOT_AVAILABLE: i64 = -38;

const IN_THE_COMMON_TABLE: [(i64, i64); 18] = [(98, FUTEX), (63, READ), (64, WRITE), (57, CLOSE), (222, MMAP), (226, MPROTECT), (215, MUNMAP), (216, MREMAP), (232, MINCORE), (233, MADVISE), (93, EXIT), (123, SCHED_GETAFFINITY), (113, CLOCK_GETTIME), (94, EXIT_GROUP), (20, EPOLL_CREATE), (425, IO_URING_SETUP), (441, EPOLL_PWAIT2), (440, PROCESS_MADVISE)];

pub fn on_x64(number: i64, arch: Arch) -> i64 {
    if arch == Arch::X64 { number } else { IN_THE_COMMON_TABLE.iter().find(|(common, _)| *common == number).map_or(-number, |(_, own)| *own) }
}
