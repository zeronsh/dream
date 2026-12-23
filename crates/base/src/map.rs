use std::fs::File;
use std::io::Result;
use std::ops::Deref;
use crate::system::{map_shared, unmap_shared};

pub struct Mapping {
    start: *const u8,
    len: usize,
}
unsafe impl Send for Mapping {}
unsafe impl Sync for Mapping {}

impl Mapping {
    pub fn lazy(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, false)
    }
    pub fn populated(file: &File, len: usize) -> Result<Mapping> {
        Mapping::with(file, len, true)
    }
    fn with(file: &File, len: usize, at_once: bool) -> Result<Mapping> {
        if len == 0 {
            return Ok(Mapping { start: std::ptr::dangling(), len });
        }
        map_shared(file, len, at_once).map(|start| Mapping { start, len })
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
            unsafe { unmap_shared(self.start, self.len) };
        }
    }
}
