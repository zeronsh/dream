use std::fs::File;
use std::io::Result;
use std::os::unix::fs::FileExt;
use std::path::PathBuf;

pub const PAGE: usize = 4096;
pub(crate) const ANONYMOUS: i32 = 0x20;
pub(crate) const NORESERVE: i32 = 0x4000;
pub(crate) const POPULATE: i32 = 0x8000;
pub(crate) const FIXED_IF_FREE: i32 = 0x10_0000;
const HUGE_PAGES: i32 = 14;
const M_TRIM_THRESHOLD: i32 = -1;
const M_TOP_PAD: i32 = -2;
const M_MMAP_THRESHOLD: i32 = -3;
const M_ARENA_MAX: i32 = -8;
const HEAP_GROWTH: i32 = 4 << 20;
const SEPARATELY_MAPPED: i32 = 16 << 20;

unsafe extern "C" {
    fn madvise(at: *mut u8, len: usize, advice: i32) -> i32;
    fn mallopt(parameter: i32, value: i32) -> i32;
    fn close_range(first: u32, last: u32, flags: u32) -> i32;
}

pub(crate) fn prefer_huge_pages(at: usize, len: usize) {
    unsafe { madvise(at as *mut u8, len, HUGE_PAGES) };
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

pub(crate) fn boot() -> Vec<u8> {
    std::fs::read("/proc/sys/kernel/random/boot_id").unwrap_or_default()
}

pub(crate) struct Original;
impl Original {
    pub fn of(_: &File, _: usize) -> Result<Original> {
        Ok(Original)
    }
    pub fn changed_pages(&self, start: usize, pages: usize) -> Result<Vec<u64>> {
        const PRESENT: u64 = 1 << 63;
        const SWAPPED: u64 = 1 << 62;
        const OF_FILE: u64 = 1 << 61;
        let mut entries = vec![0u64; pages];
        let raw = unsafe { std::slice::from_raw_parts_mut(entries.as_mut_ptr().cast::<u8>(), pages * 8) };
        File::open("/proc/self/pagemap")?.read_exact_at(raw, (start / PAGE * 8) as u64)?;
        Ok((0..pages as u64).filter(|p| entries[*p as usize] & (PRESENT | SWAPPED) != 0 && entries[*p as usize] & OF_FILE == 0).collect())
    }
}
