#[cfg(unix)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::io::Write as _;

#[cfg(not(target_os = "linux"))]
mod compared;
#[cfg(target_os = "freebsd")]
mod freebsd;
#[cfg(target_os = "freebsd")]
pub use freebsd::*;
#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
pub use linux::*;
#[cfg(target_os = "macos")]
mod macos;
#[cfg(target_os = "macos")]
pub use macos::*;
#[cfg(unix)]
mod unix;
#[cfg(unix)]
pub use unix::*;
#[cfg(windows)]
mod windows;
#[cfg(windows)]
pub use windows::*;
#[cfg(any(target_os = "macos", target_os = "freebsd"))]
mod without_faults;
#[cfg(unix)]
#[path = "terminal_unix.rs"]
pub mod terminal;
#[cfg(windows)]
#[path = "terminal_windows.rs"]
pub mod terminal;

#[cfg(unix)]
pub(crate) unsafe fn zeroed_when_touched(layout: Layout) -> *mut u8 {
    unsafe { System.alloc_zeroed(layout) }
}
#[cfg(unix)]
pub(crate) unsafe fn give_back(start: *mut u8, layout: Layout) {
    unsafe { System.dealloc(start, layout) }
}
#[cfg(unix)]
pub(crate) unsafe fn resize(start: *mut u8, layout: Layout, size: usize) -> *mut u8 {
    unsafe { System.realloc(start, layout, size) }
}

pub fn leave(status: i32) -> ! {
    let _ = std::io::stdout().flush();
    terminal::put_back();
    leave_at_once(status)
}

pub fn processors() -> usize {
    let limit = if cfg!(target_os = "linux") { None } else { std::env::var("DREAM_CPUS").ok().and_then(|n| n.parse().ok()).filter(|n| *n > 0) };
    limit.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub is_file: bool,
    pub is_folder: bool,
    pub device: u64,
    pub inode: u64,
    pub links: u64,
    pub size: u64,
    pub modified: (i64, i64),
    pub changed: (i64, i64),
}
