use crate::memory::{HostMem, Kind, NARROW_CONTS, NARROW_DATA};
use crate::val::*;
use dream_base::FxHashMap;
use dream_base::alloc::Transient;

#[derive(Clone, Copy)]
pub struct Region {
    pub ptr: *mut u8,
    pub len: u64,
    pub writable_len: u64,
}
const DEAD: Region = Region { ptr: std::ptr::null_mut(), len: 0, writable_len: 0 };

const NARROW_PAGE: u32 = 12;

pub struct FastMem {
    pub narrow: bool,
    page: u32,
    space: u64,
    regions: Vec<Region>,
    kinds: Vec<Kind>,
    firsts: Vec<u32>,
    blocks: FxHashMap<u32, Transient>,
    used: u64,
    limit: u64,
    fronts: FxHashMap<u32, u64>,
}

impl FastMem {
    pub fn new(limit: u64, narrow: bool) -> FastMem {
        let (page, space, first) = if narrow { (NARROW_PAGE, u32::MAX as u64, (NARROW_DATA >> NARROW_PAGE) as usize) } else { (32, u64::MAX, 1) };
        let firsts = if narrow { vec![0; first] } else { vec![] };
        FastMem { narrow, page, space, regions: vec![DEAD; first], kinds: vec![Kind::Host; first], firsts, blocks: FxHashMap::default(), used: 0, limit, fronts: FxHashMap::default() }
    }
    pub fn leave_out(&mut self, places: usize) {
        let first = self.regions.len();
        self.regions.resize(first + places, DEAD);
        self.kinds.resize(first + places, Kind::Host);
        if self.narrow {
            self.firsts.resize(first + places, 0);
        }
    }
    pub fn allocate(&mut self, kind: Kind, size: u64, writable: bool) -> Res<u64> {
        let charge = if kind == Kind::Slot { 0 } else { size + 64 };
        let first = self.regions.len();
        let pages = if self.narrow { (size >> self.page) as usize + 1 } else { 1 };
        let most = if self.narrow { NARROW_CONTS as usize >> self.page } else { 1 << 31 };
        if size >= 1 << 31 || self.used + charge > self.limit || first + pages > most {
            return Err(Stop::Memory);
        }
        self.used += charge;
        let block = Transient::zeroed(size as usize);
        for k in 0..pages {
            let before = (k as u64) << (self.page & 31);
            let len = size - before;
            self.regions.push(Region { ptr: unsafe { block.start().add(before as usize) }, len, writable_len: if writable { len } else { 0 } });
            self.kinds.push(kind);
        }
        if self.narrow {
            self.firsts.resize(first + pages, first as u32);
        }
        self.blocks.insert(first as u32, block);
        Ok(self.join(first as u32, 0))
    }
    pub fn split(&self, addr: u64) -> (u32, u64) {
        let page = ((addr & self.space) >> self.page) as usize;
        let offset = addr & ((1 << self.page) - 1);
        match self.firsts.get(page) {
            Some(first) => (*first, offset + ((page as u64 - *first as u64) << self.page)),
            None => (page as u32, offset),
        }
    }
    pub fn join(&self, region: u32, offset: u64) -> u64 {
        ((region as u64) << self.page) + offset
    }
    pub fn kind(&self, region: u32) -> Option<Kind> {
        self.kinds.get(region as usize).copied()
    }
    pub fn len(&self, region: u32) -> u64 {
        self.regions.get(region as usize).map_or(0, |r| r.len)
    }
    pub fn is_sealed(&self, addr: u64) -> bool {
        self.regions[self.split(addr).0 as usize].writable_len == 0
    }
    pub fn word(&self) -> u64 {
        if self.narrow { 4 } else { 8 }
    }
    pub fn read_word(&self, addr: u64) -> Res<u64> {
        let mut w = [0; 8];
        let n = self.word();
        w[..n as usize].copy_from_slice(self.slice(addr, n)?);
        Ok(u64::from_le_bytes(w))
    }
    pub fn write_word(&mut self, addr: u64, v: u64) -> Res<()> {
        let n = self.word();
        self.slice_mut(addr, n)?.copy_from_slice(&v.to_le_bytes()[..n as usize]);
        Ok(())
    }
    #[inline(always)]
    pub fn at(&self, addr: u64, len: u64, write: bool) -> Option<*mut u8> {
        let r = self.regions.get(((addr & self.space) >> (self.page & 63)) as usize)?;
        let off = addr & ((1 << (self.page & 63)) - 1);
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
        let (id, offset) = self.split(addr);
        ub(match self.regions.get(id as usize) {
            _ if id == 0 => format!("access through null or a non-pointer ({addr:#x})"),
            None => format!("access through an address that is not data ({addr:#x})"),
            Some(r) if r.ptr.is_null() => "access to freed memory".into(),
            Some(r) if write && offset + len <= r.len => "write to read-only memory".into(),
            Some(r) => format!("out-of-bounds access: {len} bytes at offset {offset} of a {}-byte allocation ({:?})", r.len, self.kinds[id as usize]),
        })
    }
    fn pages(&self, first: u32) -> std::ops::Range<usize> {
        let first = first as usize;
        first..first + self.firsts.get(first..).map_or(1, |f| f.iter().take_while(|p| **p as usize == first).count())
    }
    pub fn release(&mut self, addr: u64) -> Res<()> {
        let (id, offset) = self.split(addr);
        let live = self.regions.get(id as usize).is_some_and(|r| !r.ptr.is_null() && self.kinds[id as usize] == Kind::Heap);
        if !live || offset != self.front(id) {
            return ub("freeing memory that is not a live allocation");
        }
        self.used -= self.regions[id as usize].len - offset + 64;
        self.fronts.remove(&id);
        self.blocks.remove(&id);
        let pages = self.pages(id);
        self.regions[pages].fill(DEAD);
        Ok(())
    }
    fn front(&self, id: u32) -> u64 {
        self.fronts.get(&id).copied().unwrap_or(0)
    }
    pub fn seal(&mut self, addr: u64) {
        let pages = self.pages(self.split(addr).0);
        self.regions[pages].iter_mut().for_each(|r| r.writable_len = 0);
    }
}
impl HostMem for FastMem {
    fn alloc(&mut self, size: u64, align: u64) -> Res<u64> {
        while self.narrow && !self.join(self.regions.len() as u32, 0).is_multiple_of(align) {
            self.firsts.push(self.regions.len() as u32);
            self.regions.push(DEAD);
            self.kinds.push(Kind::Host);
        }
        self.allocate(Kind::Heap, size, true)
    }
    fn free(&mut self, addr: u64) -> Res<()> {
        self.release(addr)
    }
    fn allocation(&self, addr: u64) -> Option<(u64, u64)> {
        self.regions.get((addr >> 32) as usize).filter(|r| !r.ptr.is_null()).map(|r| ((addr >> 32 << 32) + self.front((addr >> 32) as u32), r.len - self.front((addr >> 32) as u32)))
    }
    fn cut(&mut self, addr: u64, size: u64) -> Res<()> {
        let size = self.front((addr >> 32) as u32) + size;
        let r = &mut self.regions[(addr >> 32) as usize];
        self.used -= r.len - size;
        r.len = size;
        r.writable_len = r.writable_len.min(size);
        Ok(())
    }
    fn cut_front(&mut self, addr: u64, size: u64) -> Res<()> {
        *self.fronts.entry((addr >> 32) as u32).or_default() += size;
        self.used -= size;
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
