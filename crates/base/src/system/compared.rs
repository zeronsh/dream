use super::PAGE;
use crate::Mapping;
use std::fs::File;
use std::io::Result;

pub(crate) struct Original(Mapping);
impl Original {
    pub fn of(file: &File, len: usize) -> Result<Original> {
        Mapping::lazy(file, len).map(Original)
    }
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
    pub fn changed_pages(&self, start: usize, pages: usize) -> Result<Vec<u64>> {
        let now = unsafe { std::slice::from_raw_parts(start as *const u8, pages * PAGE) };
        let pages = now.chunks_exact(PAGE).zip(self.0.chunks_exact(PAGE)).enumerate();
        Ok(pages.filter(|(_, (now, before))| now != before).map(|(i, _)| i as u64).collect())
    }
}
