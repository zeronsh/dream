use std::fs::File;
use std::io::{Error, Result};
use std::ops::Deref;
use std::os::fd::AsRawFd;

unsafe extern "C" {
    fn mmap(address: *mut u8, len: usize, protection: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(address: *mut u8, len: usize) -> i32;
}

const PROT_READ: i32 = 1;
const MAP_SHARED: i32 = 1;
const MAP_POPULATE: i32 = 0x8000;

pub struct Mapping {
    start: *const u8,
    len: usize,
}
unsafe impl Send for Mapping {}
unsafe impl Sync for Mapping {}

impl Mapping {
    pub fn lazy(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, MAP_SHARED)
    }
    pub fn populated(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, MAP_SHARED | MAP_POPULATE)
    }
    fn with(file: &File, len: usize, flags: i32) -> Result<Mapping> {
        if len == 0 {
            return Ok(Mapping { start: std::ptr::dangling(), len });
        }
        let start = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, flags, file.as_raw_fd(), 0) };
        if start as isize == -1 { Err(Error::last_os_error()) } else { Ok(Mapping { start, len }) }
    }
}
impl Deref for Mapping {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.start, self.len) }
    }
}
impl Drop for Mapping {
    fn drop(&mut self) {
        if self.len > 0 {
            unsafe { munmap(self.start as *mut u8, self.len) };
        }
    }
}
