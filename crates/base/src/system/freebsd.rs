use std::ffi::{CStr, c_char, c_int};
use std::fs::File;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::Command;
use std::ptr::null;
use std::sync::atomic::{AtomicU32, Ordering};

pub(crate) use super::compared::Original;
pub(crate) use super::without_faults::{Faults, allow, watch};

pub const PAGE: usize = 4096;
const STARTED_AGAIN: &str = "DREAM_STARTED_AGAIN";
const MOST_STARTS: u32 = 8;
pub(crate) const ANONYMOUS: i32 = 0x1000;
pub(crate) const NORESERVE: i32 = 0;
pub(crate) const POPULATE: i32 = 0x4_0000;
pub(crate) const FIXED_IF_FREE: i32 = 0x4010;
pub(crate) const WITHOUT_LINKS_OR_WAITING: i32 = 0x104;

unsafe extern "C" {
    fn sysctlbyname(name: *const c_char, value: *mut u8, len: *mut usize, new: *const u8, new_len: usize) -> c_int;
    fn close_range(first: u32, last: u32, flags: c_int) -> c_int;
    fn fstatvfs(file: c_int, space: *mut Space) -> c_int;
}

pub(crate) fn prefer_huge_pages(_: usize, _: usize) {}

pub(crate) fn fill(_: usize, _: usize) {}

pub fn share_one_heap() {}

pub fn grow_heaps_in_large_steps() {}

pub unsafe fn close_files_from(first: i32) {
    unsafe { close_range(first as u32, u32::MAX, 0) };
}

pub fn own_executable() -> Result<PathBuf> {
    std::env::current_exe()
}

pub fn has_fixed_addresses() -> bool {
    true
}
static STARTS: AtomicU32 = AtomicU32::new(0);

pub fn note_whether_it_was_started_again() {
    if let Some(starts) = std::env::var_os(STARTED_AGAIN) {
        unsafe { std::env::remove_var(STARTED_AGAIN) };
        STARTS.store(starts.to_str().and_then(|v| v.parse().ok()).unwrap_or(MOST_STARTS), Ordering::Relaxed);
    }
}

pub fn start_again_at_fixed_addresses() {
    let before = STARTS.swap(MOST_STARTS, Ordering::Relaxed);
    if before >= MOST_STARTS || crate::image::zones_are_free() {
        return;
    }
    crate::progress::wipe();
    let mut args = std::env::args_os();
    if let (Ok(program), Some(name)) = (own_executable(), args.next()) {
        let _ = Command::new(program).arg0(name).args(args).env(STARTED_AGAIN, (before + 1).to_string()).exec();
    }
}

pub(crate) fn boot() -> Vec<u8> {
    let mut started = vec![0; 16];
    let mut len = started.len();
    let name: &CStr = c"kern.boottime";
    let found = unsafe { sysctlbyname(name.as_ptr(), started.as_mut_ptr(), &mut len, null(), 0) } == 0;
    started.truncate(if found { len.min(8) } else { 0 });
    started
}

#[repr(C)]
struct Space {
    available: u64,
    counts: [u64; 7],
    fragment: u64,
    rest: [u64; 8],
}
pub(crate) fn free_space(file: &File) -> Result<u64> {
    let mut space = Space { available: 0, counts: [0; 7], fragment: 0, rest: [0; 8] };
    if unsafe { fstatvfs(file.as_raw_fd(), &mut space) } != 0 {
        return Err(Error::last_os_error());
    }
    Ok(space.fragment.saturating_mul(space.available))
}
