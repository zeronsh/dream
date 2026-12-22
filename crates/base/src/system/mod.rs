#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
pub use linux::*;
#[cfg(target_os = "macos")]
mod macos;
#[cfg(target_os = "macos")]
pub use macos::*;

pub fn give_way() {
    const THIS_PROCESS: i32 = 0;
    const LEAST: i32 = 19;
    unsafe { setpriority(THIS_PROCESS, 0, LEAST) };
}

unsafe extern "C" {
    fn setpriority(which: i32, who: u32, priority: i32) -> i32;
    pub(crate) fn mmap(at: *mut u8, len: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    pub(crate) fn munmap(at: *mut u8, len: usize) -> i32;
}
pub(crate) const READ: i32 = 1;
pub(crate) const READ_WRITE: i32 = 3;
pub(crate) const SHARED: i32 = 0x1;
pub(crate) const PRIVATE: i32 = 0x2;
pub(crate) const FIXED: i32 = 0x10;
