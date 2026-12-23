use std::arch::asm;

const ARM: bool = cfg!(target_arch = "aarch64");
const PERF_EVENT_OPEN: usize = if ARM { 241 } else { 298 };
const MMAP: usize = if ARM { 222 } else { 9 };
const HARDWARE: u32 = 0;
const USER_ONLY: u64 = 1 << 5 | 1 << 6;

unsafe fn syscall(n: usize, a: [usize; 6]) -> isize {
    let r: isize;
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("svc #0", in("x8") n, inlateout("x0") a[0] as isize => r, in("x1") a[1], in("x2") a[2], in("x3") a[3], in("x4") a[4], in("x5") a[5]);
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("syscall", inlateout("rax") n as isize => r, in("rdi") a[0], in("rsi") a[1], in("rdx") a[2], in("r10") a[3], in("r8") a[4], in("r9") a[5], lateout("rcx") _, lateout("r11") _);
    }
    r
}

pub struct Cycles {
    file: std::fs::File,
}
impl Cycles {
    pub fn open() -> Cycles {
        use std::os::fd::FromRawFd;
        let mut attr = [0u64; 16];
        attr[0] = HARDWARE as u64 | 128 << 32;
        attr[5] = USER_ONLY;
        let fd = unsafe { syscall(PERF_EVENT_OPEN, [attr.as_ptr() as usize, 0, usize::MAX, usize::MAX, 0, 0]) };
        assert!(fd >= 0, "cycle counters are not available: set kernel.perf_event_paranoid to 1");
        Cycles { file: unsafe { std::fs::File::from_raw_fd(fd as i32) } }
    }
    pub fn read(&mut self) -> u64 {
        use std::io::Read;
        let mut b = [0u8; 8];
        self.file.read_exact(&mut b).unwrap();
        u64::from_le_bytes(b)
    }
}

#[allow(dead_code)]
pub fn executable(code: &[u8]) -> *const u8 {
    let size = code.len().next_multiple_of(4096);
    let at = unsafe { syscall(MMAP, [0, size, 7, 0x22, usize::MAX, 0]) } as *mut u8;
    assert!(at as isize > 0);
    unsafe { std::ptr::copy_nonoverlapping(code.as_ptr(), at, code.len()) };
    at
}
