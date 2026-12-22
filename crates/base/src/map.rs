use std::fs::File;
use std::io::{Error, Result};
use std::ops::Deref;
use std::os::fd::AsRawFd;
use crate::system::{POPULATE, READ, SHARED, mmap, munmap};

pub struct Mapping {
    start: *const u8,
    len: usize,
}
unsafe impl Send for Mapping {}
unsafe impl Sync for Mapping {}

impl Mapping {
    pub fn lazy(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, SHARED)
    }
    pub fn populated(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, SHARED | POPULATE)
    }
    fn with(file: &File, len: usize, flags: i32) -> Result<Mapping> {
        if len == 0 {
            return Ok(Mapping { start: std::ptr::dangling(), len });
        }
        let start = unsafe { mmap(std::ptr::null_mut(), len, READ, flags, file.as_raw_fd(), 0) };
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
