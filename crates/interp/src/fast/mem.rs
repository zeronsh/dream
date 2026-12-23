use crate::memory::{HostMem, Kind};
use crate::val::*;
use dream_base::alloc::Transient;

#[derive(Clone, Copy)]
pub struct Region {
    pub ptr: *mut u8,
    pub len: u64,
    pub writable_len: u64,
}
const DEAD: Region = Region { ptr: std::ptr::null_mut(), len: 0, writable_len: 0 };

pub struct FastMem {
    pub regions: Vec<Region>,
    pub kinds: Vec<Kind>,
    blocks: Vec<Option<Transient>>,
    used: u64,
    limit: u64,
}

impl FastMem {
    pub fn new(limit: u64) -> FastMem {
        FastMem { regions: vec![DEAD], kinds: vec![Kind::Host], blocks: vec![None], used: 0, limit }
    }
    pub fn allocate(&mut self, kind: Kind, size: u64, writable: bool) -> Res<u64> {
        let charge = if kind == Kind::Slot { 0 } else { size + 64 };
        if size >= 1 << 31 || self.used + charge > self.limit || self.regions.len() >= 1 << 31 {
            return Err(Stop::Memory);
        }
        self.used += charge;
        let block = Transient::zeroed(size as usize);
        let id = self.regions.len() as u64;
        self.regions.push(Region { ptr: block.start(), len: size, writable_len: if writable { size } else { 0 } });
        self.kinds.push(kind);
        self.blocks.push(Some(block));
        Ok(id << 32)
    }
    #[inline(always)]
    pub fn at(&self, addr: u64, len: u64, write: bool) -> Option<*mut u8> {
        let r = self.regions.get((addr >> 32) as usize)?;
        let off = addr & 0xffff_ffff;
        let have = if write { r.writable_len } else { r.len };
        if off + len <= have { Some(unsafe { r.ptr.add(off as usize) }) } else { None }
    }
    pub fn slice(&self, addr: u64, len: u64) -> Res<&[u8]> {
        if len == 0 {
            return Ok(&[]);
        }
        if len >= 1 << 32 {
            return self.fault(addr, len, false);
        }
        match self.at(addr, len, false) {
            Some(p) => Ok(unsafe { std::slice::from_raw_parts(p, len as usize) }),
            None => self.fault(addr, len, false),
        }
    }
    pub fn slice_mut(&mut self, addr: u64, len: u64) -> Res<&mut [u8]> {
        if len == 0 {
            return Ok(&mut []);
        }
        if len >= 1 << 32 {
            return self.fault(addr, len, true);
        }
        match self.at(addr, len, true) {
            Some(p) => Ok(unsafe { std::slice::from_raw_parts_mut(p, len as usize) }),
            None => self.fault(addr, len, true),
        }
    }
    #[cold]
    pub fn fault<T>(&self, addr: u64, len: u64, write: bool) -> Res<T> {
        let id = (addr >> 32) as usize;
        ub(match self.regions.get(id) {
            _ if addr < 1 << 32 => format!("access through null or a non-pointer ({addr:#x})"),
            None => format!("access through an address that is not data ({addr:#x})"),
            Some(r) if r.ptr.is_null() => "access to freed memory".into(),
            Some(r) if write && (addr & 0xffff_ffff) + len <= r.len => "write to read-only memory".into(),
            Some(r) => format!("out-of-bounds access: {len} bytes at offset {} of a {}-byte allocation ({:?})", addr & 0xffff_ffff, r.len, self.kinds[id]),
        })
    }
    pub fn release(&mut self, addr: u64) -> Res<()> {
        let id = (addr >> 32) as usize;
        let live = self.regions.get(id).is_some_and(|r| !r.ptr.is_null() && self.kinds[id] == Kind::Heap);
        if !live || addr as u32 != 0 {
            return ub("freeing memory that is not a live allocation");
        }
        self.used -= self.regions[id].len + 64;
        self.blocks[id] = None;
        self.regions[id] = DEAD;
        Ok(())
    }
    pub fn seal(&mut self, addr: u64) {
        self.regions[(addr >> 32) as usize].writable_len = 0;
    }
}
impl HostMem for FastMem {
    fn alloc(&mut self, size: u64, _align: u64) -> Res<u64> {
        self.allocate(Kind::Heap, size, true)
    }
    fn free(&mut self, addr: u64) -> Res<()> {
        self.release(addr)
    }
    fn allocation(&self, addr: u64) -> Option<(u64, u64)> {
        self.regions.get((addr >> 32) as usize).filter(|r| !r.ptr.is_null()).map(|r| (addr >> 32 << 32, r.len))
    }
    fn cut(&mut self, addr: u64, size: u64) -> Res<()> {
        let r = &mut self.regions[(addr >> 32) as usize];
        self.used -= r.len - size;
        r.len = size;
        r.writable_len = r.writable_len.min(size);
        Ok(())
    }
    fn read(&mut self, addr: u64, len: u64) -> Res<Vec<u8>> {
        Ok(self.slice(addr, len)?.to_vec())
    }
    fn write(&mut self, addr: u64, bytes: &[u8]) -> Res<()> {
        self.slice_mut(addr, bytes.len() as u64)?.copy_from_slice(bytes);
        Ok(())
    }
}
