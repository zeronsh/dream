use crate::Mapping;
use std::ffi::{CStr, c_char, c_int, c_void};
use std::fs::File;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::ptr::{null, null_mut};

pub const PAGE: usize = 16 << 10;
pub(crate) const ANONYMOUS: i32 = 0x1000;
pub(crate) const NORESERVE: i32 = 0x40;
pub(crate) const POPULATE: i32 = 0;
pub(crate) const FIXED_IF_FREE: i32 = 0;
const REPLACE_THIS_PROCESS: i16 = 0x40;
const WITHOUT_ADDRESS_RANDOMIZATION: i16 = 0x100;
const STARTED_AGAIN: &str = "DREAM_FIXED_ADDRESSES";

unsafe extern "C" {
    fn _dyld_get_image_vmaddr_slide(image: u32) -> isize;
    fn posix_spawnattr_init(attributes: *mut *mut c_void) -> c_int;
    fn posix_spawnattr_setflags(attributes: *mut *mut c_void, flags: i16) -> c_int;
    fn posix_spawn(process: *mut c_int, path: *const c_char, actions: *const c_void, attributes: *const *mut c_void, args: *const *const c_char, environment: *const *const c_char) -> c_int;
    fn _NSGetArgv() -> *const *const *const c_char;
    fn _NSGetEnviron() -> *const *const *const c_char;
    fn sysctlbyname(name: *const c_char, value: *mut u8, len: *mut usize, new: *const u8, new_len: usize) -> c_int;
    fn close(file: c_int) -> c_int;
    fn fstatvfs(file: c_int, space: *mut Space) -> c_int;
}

pub(crate) fn prefer_huge_pages(_: usize, _: usize) {}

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
pub fn start_again_at_fixed_addresses() {
    let started_again = std::env::var_os(STARTED_AGAIN).is_some();
    unsafe { std::env::remove_var(STARTED_AGAIN) };
    if has_fixed_addresses() || started_again {
        return;
    }
    let Some(path) = own_executable().ok().and_then(|p| std::ffi::CString::new(p.as_os_str().as_bytes()).ok()) else { return };
    unsafe {
        std::env::set_var(STARTED_AGAIN, "1");
        let mut attributes = null_mut();
        posix_spawnattr_init(&mut attributes);
        posix_spawnattr_setflags(&mut attributes, REPLACE_THIS_PROCESS | WITHOUT_ADDRESS_RANDOMIZATION);
        posix_spawn(null_mut(), path.as_ptr(), null(), &attributes, *_NSGetArgv(), *_NSGetEnviron());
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

pub(crate) fn watch(_: &[(usize, usize)]) -> bool {
    false
}
pub(crate) fn allow(_: usize, _: usize) -> bool {
    false
}

pub(crate) struct Faults;
impl Faults {
    pub fn within(_: &[(usize, usize)]) -> Option<Faults> {
        None
    }
    pub fn fill(&self, _: *mut u8, _: &[u8]) -> bool {
        false
    }
}

pub(crate) struct Original(Mapping);
impl Original {
    pub fn of(file: &File, len: usize) -> Result<Original> {
        Mapping::lazy(file, len).map(Original)
    }
    pub fn changed_pages(&self, start: usize, pages: usize) -> Result<Vec<u64>> {
        let now = unsafe { std::slice::from_raw_parts(start as *const u8, pages * PAGE) };
        let pages = now.chunks_exact(PAGE).zip(self.0.chunks_exact(PAGE)).enumerate();
        Ok(pages.filter(|(_, (now, before))| now != before).map(|(i, _)| i as u64).collect())
    }
}
