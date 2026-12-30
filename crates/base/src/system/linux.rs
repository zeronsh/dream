use super::READ_WRITE;
use super::terminal::{Action, NO_ACTION, sigaction};
use crate::Mapping;
use crate::packed::BLOCK;
use std::cell::UnsafeCell;
use std::fs::File;
use std::io::{Error, ErrorKind, Result};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::ptr::null_mut;

pub const PAGE: usize = 4096;
pub(crate) const ANONYMOUS: i32 = 0x20;
pub(crate) const NORESERVE: i32 = 0x4000;
pub(crate) const POPULATE: i32 = 0x8000;
pub(crate) const FIXED_IF_FREE: i32 = 0x10_0000;
pub(crate) const WITHOUT_LINKS_OR_WAITING: i32 = if cfg!(target_arch = "aarch64") { 0o104000 } else { 0o404000 };
const HUGE_PAGES: i32 = 14;
const FILL: i32 = 23;
const PAGE_SIZE: i32 = 30;
const M_TRIM_THRESHOLD: i32 = -1;
const M_TOP_PAD: i32 = -2;
const M_MMAP_THRESHOLD: i32 = -3;
const M_ARENA_MAX: i32 = -8;
const HEAP_GROWTH: i32 = 4 << 20;
const SEPARATELY_MAPPED: i32 = 16 << 20;

unsafe extern "C" {
    fn madvise(at: *mut u8, len: usize, advice: i32) -> i32;
    fn mprotect(at: *mut u8, len: usize, protection: i32) -> i32;
    #[cfg(target_env = "gnu")]
    fn mallopt(parameter: i32, value: i32) -> i32;
    fn sysconf(name: i32) -> i64;
    fn close_range(first: u32, last: u32, flags: u32) -> i32;
    fn fstatvfs(file: i32, space: *mut Space) -> i32;
    fn syscall(number: i64, ...) -> i64;
    fn ioctl(file: i32, request: u64, ...) -> i32;
    fn __errno_location() -> *mut i32;
}

#[cfg(target_env = "gnu")]
mod in_its_folder {
    unsafe extern "C" {
        fn posix_spawn_file_actions_addchdir_np(actions: *mut u8, path: *const u8) -> i32;
    }
    #[used]
    static KEPT_IN_A_STATIC_PROGRAM: unsafe extern "C" fn(*mut u8, *const u8) -> i32 = posix_spawn_file_actions_addchdir_np;
}

#[cfg(not(target_env = "gnu"))]
unsafe fn mallopt(_: i32, _: i32) -> i32 {
    0
}

pub(crate) fn prefer_huge_pages(at: usize, len: usize) {
    unsafe { madvise(at as *mut u8, len, HUGE_PAGES) };
}

pub(crate) fn fill(at: usize, len: usize) {
    let first = at.next_multiple_of(PAGE);
    unsafe { madvise(first as *mut u8, (at + len).saturating_sub(first), FILL) };
}

pub fn share_one_heap() {
    unsafe { mallopt(M_ARENA_MAX, 1) };
}

pub fn grow_heaps_in_large_steps() {
    unsafe {
        mallopt(M_TOP_PAD, HEAP_GROWTH);
        mallopt(M_TRIM_THRESHOLD, i32::MAX);
        mallopt(M_MMAP_THRESHOLD, SEPARATELY_MAPPED);
    }
}

pub unsafe fn close_files_from(first: i32) {
    unsafe { close_range(first as u32, u32::MAX, 0) };
}

pub fn own_executable() -> Result<PathBuf> {
    Ok("/proc/self/exe".into())
}

pub fn has_fixed_addresses() -> bool {
    true
}
pub fn start_again_at_fixed_addresses() {}
pub fn has_to_start_again() -> bool {
    false
}

pub(crate) fn boot() -> Vec<u8> {
    std::fs::read("/proc/sys/kernel/random/boot_id").unwrap_or_default()
}

#[repr(C)]
struct Space {
    block: u64,
    fragment: u64,
    counts: [u64; 3],
    rest: [u64; 16],
}
pub(crate) fn free_space(file: &File) -> Result<u64> {
    let mut space = Space { block: 0, fragment: 0, counts: [0; 3], rest: [0; 16] };
    if unsafe { fstatvfs(file.as_raw_fd(), &mut space) } != 0 {
        return Err(Error::last_os_error());
    }
    Ok(space.fragment.saturating_mul(space.counts[2]))
}

const SIGBUS: i32 = 7;
const SIGSEGV: i32 = 11;
const NO_ACCESS: i32 = 0;
const WITH_ADDRESS: i32 = 4;
const ON_OTHER_STACK: i32 = 0x0800_0000;
const AGAIN_WITHIN: i32 = 0x4000_0000;

struct Before(UnsafeCell<Action>);
unsafe impl Sync for Before {}
static BEFORE: Before = Before(UnsafeCell::new(NO_ACTION));

unsafe extern "C" fn on_signal(signal: i32, info: *const usize, _: *const u8) {
    unsafe {
        let error = *__errno_location();
        let at = *info.add(2);
        let is_handled = if signal == SIGBUS { crate::kept::on_fault(at) } else { crate::kept::on_forbidden(at) };
        if !is_handled {
            sigaction(signal, BEFORE.0.get(), null_mut());
        }
        *__errno_location() = error;
    }
}
unsafe fn handle(signal: i32) -> bool {
    let action = Action { handler: on_signal as *const () as usize, flags: WITH_ADDRESS | ON_OTHER_STACK | AGAIN_WITHIN, ..NO_ACTION };
    unsafe { sigaction(signal, &action, BEFORE.0.get()) == 0 }
}

pub(crate) fn watch(regions: &[(usize, usize)]) -> bool {
    unsafe { handle(SIGSEGV) && regions.iter().all(|r| mprotect(r.0 as *mut u8, r.1, NO_ACCESS) == 0) }
}
pub(crate) fn allow(start: usize, len: usize) -> bool {
    unsafe { mprotect(start as *mut u8, len, READ_WRITE) == 0 }
}

#[cfg(target_arch = "x86_64")]
const USERFAULTFD: i64 = 323;
#[cfg(not(target_arch = "x86_64"))]
const USERFAULTFD: i64 = 282;
const CLOSE_ON_EXEC: i32 = 0x8_0000;
const USER_MODE_ONLY: i32 = 1;
const API: u64 = 0xaa;
const BUS_ERROR_WHEN_MISSING: u64 = 1 << 7;
const FOR_MISSING: u64 = 1;
const SET_API: u64 = 0xc018_aa3f;
const REGISTER: u64 = 0xc020_aa00;
const COPY: u64 = 0xc028_aa03;
const DO_NOT_FORK: i32 = 10;
const DO_FORK: i32 = 11;

pub(crate) struct Faults(File);

impl Faults {
    pub fn within(regions: &[(usize, usize)]) -> Option<Faults> {
        unsafe {
            let file = syscall(USERFAULTFD, CLOSE_ON_EXEC | USER_MODE_ONLY) as i32;
            if file < 0 {
                return None;
            }
            let file = File::from_raw_fd(file);
            let mut api = [API, BUS_ERROR_WHEN_MISSING, 0];
            let register = |(start, len): &(usize, usize)| madvise(*start as *mut u8, *len, DO_NOT_FORK) == 0 && ioctl(file.as_raw_fd(), REGISTER, [*start as u64, *len as u64, FOR_MISSING, 0].as_mut_ptr()) == 0;
            let works = ioctl(file.as_raw_fd(), SET_API, api.as_mut_ptr()) == 0 && handle(SIGBUS) && regions.iter().all(register);
            works.then_some(Faults(file))
        }
    }
    pub fn hand_down(regions: &[(usize, usize)]) -> bool {
        regions.iter().all(|r| unsafe { madvise(r.0 as *mut u8, r.1, DO_FORK) == 0 })
    }
    pub fn fill(&self, at: *mut u8, bytes: &[u8]) -> bool {
        let mut done = 0;
        while done < bytes.len() {
            let mut copy = [at as u64 + done as u64, bytes.as_ptr() as u64 + done as u64, (bytes.len() - done) as u64, 0, 0];
            if unsafe { ioctl(self.0.as_raw_fd(), COPY, copy.as_mut_ptr()) } == 0 {
                return true;
            }
            let interrupted = Error::last_os_error().kind() == ErrorKind::WouldBlock;
            if !interrupted {
                return false;
            }
            done += (copy[4] as i64).max(0) as usize;
        }
        true
    }
}

pub(crate) struct Original(Mapping);
impl Original {
    pub fn of(file: &File, len: usize) -> Result<Original> {
        Mapping::lazy(file, len).map(Original)
    }
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
    pub fn changed_pages(&self, start: usize, pages: usize) -> Result<Vec<u64>> {
        const PRESENT: u64 = 1 << 63;
        const SWAPPED: u64 = 1 << 62;
        const OF_FILE: u64 = 1 << 61;
        let of_kernel = unsafe { sysconf(PAGE_SIZE) } as usize;
        if !(PAGE..=BLOCK).contains(&of_kernel) {
            return Err(Error::other("the pages of this system are larger than the blocks of a state"));
        }
        let mut entries = vec![0u64; (pages * PAGE).div_ceil(of_kernel)];
        let raw = unsafe { std::slice::from_raw_parts_mut(entries.as_mut_ptr().cast::<u8>(), entries.len() * 8) };
        File::open("/proc/self/pagemap")?.read_exact_at(raw, (start / of_kernel * 8) as u64)?;
        let is_changed = |page: &u64| {
            let entry = entries[*page as usize * PAGE / of_kernel];
            entry & (PRESENT | SWAPPED) != 0 && entry & OF_FILE == 0
        };
        Ok((0..pages as u64).filter(is_changed).collect())
    }
}
