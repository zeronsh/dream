use std::ffi::{CStr, CString, OsString, c_char, c_int, c_void};
use std::fs::File;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, Ordering};

pub(crate) use super::compared::Original;
pub(crate) use super::without_faults::{Faults, allow, watch};

pub const PAGE: usize = 16 << 10;
pub(crate) const ANONYMOUS: i32 = 0x1000;
pub(crate) const NORESERVE: i32 = 0x40;
pub(crate) const POPULATE: i32 = 0;
pub(crate) const FIXED_IF_FREE: i32 = 0;
pub(crate) const WITHOUT_LINKS_OR_WAITING: i32 = 0x104;
const REPLACE_THIS_PROCESS: i16 = 0x40;
const WITHOUT_ADDRESS_RANDOMIZATION: i16 = 0x100;
const STARTED_AGAIN: &str = "DREAM_FIXED_ADDRESSES";

unsafe extern "C" {
    fn _dyld_get_image_vmaddr_slide(image: u32) -> isize;
    fn posix_spawnattr_init(attributes: *mut *mut c_void) -> c_int;
    fn posix_spawnattr_setflags(attributes: *mut *mut c_void, flags: i16) -> c_int;
    fn posix_spawn(process: *mut c_int, path: *const c_char, actions: *const c_void, attributes: *const *mut c_void, args: *const *const c_char, environment: *const *const c_char) -> c_int;
    fn _NSGetArgv() -> *const *const *const c_char;
    fn sysctlbyname(name: *const c_char, value: *mut u8, len: *mut usize, new: *const u8, new_len: usize) -> c_int;
    fn close(file: c_int) -> c_int;
    fn fstatvfs(file: c_int, space: *mut Space) -> c_int;
}

pub(crate) fn prefer_huge_pages(_: usize, _: usize) {}

pub(crate) fn fill(_: usize, _: usize) {}

pub fn share_one_heap() {}

pub fn grow_heaps_in_large_steps() {}

pub unsafe fn close_files_from(first: i32) {
    let open: Vec<i32> = std::fs::read_dir("/dev/fd").into_iter().flatten().flatten().filter_map(|e| e.file_name().to_str()?.parse().ok()).collect();
    open.into_iter().filter(|f| *f >= first).for_each(|f| _ = unsafe { close(f) });
}

pub fn own_executable() -> Result<PathBuf> {
    std::env::current_exe()
}

pub fn has_fixed_addresses() -> bool {
    unsafe { _dyld_get_image_vmaddr_slide(0) == 0 }
}
static MAY_START_AGAIN: AtomicBool = AtomicBool::new(true);

pub fn note_whether_it_was_started_again() {
    if std::env::var_os(STARTED_AGAIN).is_some() {
        unsafe { std::env::remove_var(STARTED_AGAIN) };
        MAY_START_AGAIN.store(false, Ordering::Relaxed);
    }
}

pub fn start_again_at_fixed_addresses() {
    if has_fixed_addresses() || !MAY_START_AGAIN.swap(false, Ordering::Relaxed) {
        return;
    }
    let Some(path) = own_executable().ok().and_then(|p| CString::new(p.as_os_str().as_bytes()).ok()) else { return };
    let variable = |(name, value): (OsString, OsString)| CString::new([name.as_bytes(), b"=", value.as_bytes()].concat()).ok();
    let variables: Vec<CString> = std::env::vars_os().chain([(STARTED_AGAIN.into(), "1".into())]).filter_map(variable).collect();
    let environment: Vec<*const c_char> = variables.iter().map(|v| v.as_ptr()).chain([null()]).collect();
    crate::progress::wipe();
    unsafe {
        let mut attributes = null_mut();
        posix_spawnattr_init(&mut attributes);
        posix_spawnattr_setflags(&mut attributes, REPLACE_THIS_PROCESS | WITHOUT_ADDRESS_RANDOMIZATION);
        posix_spawn(null_mut(), path.as_ptr(), null(), &attributes, *_NSGetArgv(), environment.as_ptr());
    }
}

pub(crate) fn boot() -> Vec<u8> {
    let mut id = vec![0; 64];
    let mut len = id.len();
    let name: &CStr = c"kern.bootsessionuuid";
    let found = unsafe { sysctlbyname(name.as_ptr(), id.as_mut_ptr(), &mut len, null(), 0) } == 0;
    id.truncate(if found { len } else { 0 });
    id
}

#[repr(C)]
struct Space {
    block: u64,
    fragment: u64,
    counts: [u32; 3],
    rest: [u64; 16],
}
pub(crate) fn free_space(file: &File) -> Result<u64> {
    let mut space = Space { block: 0, fragment: 0, counts: [0; 3], rest: [0; 16] };
    if unsafe { fstatvfs(file.as_raw_fd(), &mut space) } != 0 {
        return Err(Error::last_os_error());
    }
    Ok(space.fragment.saturating_mul(space.counts[2] as u64))
}
