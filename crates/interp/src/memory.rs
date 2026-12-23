use crate::val::*;
use dream_base::FxHashMap;
use dream_ir::{FuncId, GlobalId, Param, Type};
use std::collections::BTreeMap;
use std::ops::Range;

pub const INPUT_BASE: u32 = 0x4000_0000;
pub const FUNC_BASE: u32 = 0x8000_0000;
pub const CONT_BASE: u32 = 0xc000_0000;

pub(crate) fn scratch_size(limit: u64) -> u64 {
    (limit / 16).clamp(1 << 20, 1 << 28)
}
pub const NARROW_DATA: u32 = 0x0010_0000;
pub const NARROW_INPUTS: u32 = 0x8000_0000;
pub const NARROW_CONTS: u32 = 0xe000_0000;
const NARROW_GAP: u32 = 16;

pub fn func_addr(narrow: bool, f: FuncId) -> u64 {
    if narrow { f.0 as u64 + 1 } else { ((FUNC_BASE | f.0) as u64) << 32 }
}
pub fn addr_func(narrow: bool, a: u64) -> Option<FuncId> {
    if narrow {
        return (1..NARROW_DATA as u64).contains(&a).then(|| FuncId(a as u32 - 1));
    }
    let hi = (a >> 32) as u32;
    (a as u32 == 0 && (FUNC_BASE..CONT_BASE).contains(&hi)).then_some(FuncId(hi & !FUNC_BASE))
}
pub fn cont_addr(narrow: bool, n: u32) -> u64 {
    if narrow { NARROW_CONTS as u64 + n as u64 * 16 } else { ((CONT_BASE | n) as u64) << 32 }
}
pub fn addr_cont(narrow: bool, a: u64) -> Option<u32> {
    if narrow {
        return (a >= NARROW_CONTS as u64).then(|| (a as u32 - NARROW_CONTS) / 16);
    }
    let hi = (a >> 32) as u32;
    (a as u32 == 0 && hi >= CONT_BASE).then_some(hi & !CONT_BASE)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Global(GlobalId),
    Slot,
    Host,
    Heap,
    Thread,
}

pub trait HostMem {
    fn alloc(&mut self, size: u64, align: u64) -> Res<u64>;
    fn free(&mut self, addr: u64) -> Res<()>;
    fn allocation(&self, addr: u64) -> Option<(u64, u64)>;
    fn cut(&mut self, addr: u64, size: u64) -> Res<()>;
    fn unmap(&mut self, addr: u64, len: u64) -> Res<()> {
        match self.allocation(addr) {
            Some((start, size)) if addr == start && len >= size => self.free(start),
            Some((start, size)) if addr > start && addr < start + size && addr + len >= start + size => self.cut(start, addr - start),
            Some(_) => ub("unmapping pages in front of others that stay"),
            None => ub("unmapping memory that is not mapped"),
        }
    }
    fn read(&mut self, addr: u64, len: u64) -> Res<Vec<u8>>;
    fn write(&mut self, addr: u64, bytes: &[u8]) -> Res<()>;
    fn carry(&mut self, from: u64, to: u64, len: u64) -> Res<()> {
        let bytes = self.read(from, len)?;
        self.write(to, &bytes)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuardKind {
    NoAlias,
    Exclusive,
    Context,
    ReadOnly,
    Invariant,
}
struct Guard {
    frame: u64,
    fiber: usize,
    kept: FxHashMap<usize, u8>,
    tag: u32,
    kind: GuardKind,
    base: usize,
    state: Vec<u8>,
    claimed: Range<usize>,
}
const CHILD_READ: u8 = 1;
const CHILD_WRITE: u8 = 2;
const FOREIGN_READ: u8 = 4;
const FOREIGN_WRITE: u8 = 8;

impl Guard {
    fn window(&mut self, at: usize, len: usize) -> &mut [u8] {
        if self.state.is_empty() {
            self.base = at;
        }
        if at < self.base {
            self.state.splice(0..0, std::iter::repeat_n(0, self.base - at));
            self.base = at;
        }
        let from = at - self.base;
        if self.state.len() < from + len {
            self.state.resize(from + len, 0);
        }
        &mut self.state[from..from + len]
    }
    fn has_claimed(&self, at: usize, len: usize) -> bool {
        self.claimed.start <= at && at + len <= self.claimed.end
    }
    fn remember_claimed(&mut self, at: usize, len: usize) {
        if at <= self.claimed.end && self.claimed.start <= at + len {
            self.claimed = self.claimed.start.min(at)..self.claimed.end.max(at + len);
        } else if len > self.claimed.len() {
            self.claimed = at..at + len;
        }
    }
}

struct Alloc {
    start: u64,
    kind: Kind,
    align_log2: u8,
    writable: bool,
    birth: u64,
    tag: u32,
    data: Vec<u8>,
    undef: Vec<u8>,
    plain: Vec<bool>,
    provs: BTreeMap<u32, u32>,
    nans: BTreeMap<u32, u32>,
    stamps: Vec<u64>,
    guards: Vec<Guard>,
}
impl Alloc {
    fn base(&self) -> u64 {
        1 << self.align_log2
    }
}

#[derive(Clone, Copy)]
struct Tag {
    alloc: u32,
    parent: u32,
}

pub struct Memory {
    narrow: bool,
    starts: BTreeMap<u32, u32>,
    low: u64,
    high: u64,
    allocs: FxHashMap<u32, Alloc>,
    next: u32,
    tags: Vec<Tag>,
    used: u64,
    limit: u64,
    pub track_stamps: bool,
    pub now: u64,
    pub fiber: usize,
    pub closed: u64,
    pub pure_since: u64,
    pub loaded_undefined: bool,
    pub split_nan: bool,
    written: Vec<(u32, usize, usize)>,
    growing: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

impl Memory {
    pub fn leave_out(&mut self, places: u32) {
        self.next += places;
    }
    pub fn new(limit: u64, narrow: bool) -> Memory {
        Memory { narrow, starts: BTreeMap::new(), low: NARROW_DATA as u64, high: NARROW_INPUTS as u64, allocs: FxHashMap::default(), next: 1, tags: vec![Tag { alloc: 0, parent: 0 }], used: 0, limit, track_stamps: false, now: 0, fiber: 0, closed: 0, pure_since: u64::MAX, loaded_undefined: false, split_nan: false, written: vec![], growing: 0 }
    }
    pub fn allocate(&mut self, kind: Kind, size: u64, align_log2: u8, writable: bool) -> Res<Val> {
        if self.next >= INPUT_BASE {
            return Err(Stop::Memory);
        }
        self.next += 1;
        self.allocate_as(self.next - 1, kind, size, align_log2, writable)
    }
    pub fn allocate_as(&mut self, id: u32, kind: Kind, size: u64, align_log2: u8, writable: bool) -> Res<Val> {
        let cost = size + 64;
        if size >= 1 << 31 || self.used + cost > self.limit {
            return Err(Stop::Memory);
        }
        let start = self.place(id, size, align_log2)?;
        self.used += cost;
        let tag = self.tags.len() as u32;
        self.tags.push(Tag { alloc: id, parent: 0 });
        let undef = if kind == Kind::Slot { 0xff } else { 0 };
        let a = Alloc {
            start,
            kind,
            align_log2,
            writable,
            birth: self.now,
            tag,
            data: vec![0; size as usize],
            undef: vec![undef; size as usize],
            plain: vec![],
            provs: BTreeMap::new(), nans: BTreeMap::new(),
            stamps: vec![],
            guards: vec![],
        };
        let mut p = Val::pointer(self.narrow, a.start);
        p.prov = tag;
        self.allocs.insert(id, a);
        Ok(p)
    }
    fn place(&mut self, id: u32, size: u64, align_log2: u8) -> Res<u64> {
        if !self.narrow {
            return Ok((id as u64) << 32 | 1 << align_log2);
        }
        let (next, end) = if id >= INPUT_BASE { (&mut self.high, NARROW_CONTS) } else { (&mut self.low, NARROW_INPUTS) };
        let start = next.next_multiple_of(2 << align_log2) + (1 << align_log2);
        if start + size + NARROW_GAP as u64 > end as u64 {
            return Err(Stop::Memory);
        }
        *next = start + size + NARROW_GAP as u64;
        self.starts.insert(start as u32, id);
        Ok(start)
    }
    fn within(&self, id: u32, addr: u64) -> u64 {
        match self.allocs.get(&id) {
            Some(a) => (id as u64) << 32 | (addr.wrapping_sub(a.start).wrapping_add(a.base()) & 0xffff_ffff),
            None => (id as u64) << 32,
        }
    }
    fn inner_at(&self, addr: u64) -> u64 {
        if !self.narrow {
            return addr;
        }
        let addr = addr as u32;
        match self.starts.range(..=addr).next_back() {
            Some((start, id)) if (addr - start) as u64 <= self.allocs[id].data.len() as u64 => self.within(*id, addr as u64),
            _ => addr as u64,
        }
    }
    fn inner(&self, p: &Val, off: i64) -> u64 {
        let addr = p.w[0].wrapping_add(off as u64);
        if self.narrow && p.prov != 0 { self.within(self.tags[p.prov as usize].alloc, addr) } else { self.inner_at(addr) }
    }
    fn word(&self) -> u32 {
        if self.narrow { 4 } else { 8 }
    }
    pub fn id_of(&self, p: &Val) -> u32 {
        (self.inner(p, 0) >> 32) as u32
    }
    pub fn release(&mut self, addr: u64) -> Res<()> {
        let addr = self.inner_at(addr);
        let id = (addr >> 32) as u32;
        let Some(a) = self.allocs.get(&id) else { return ub("freeing memory that is not live") };
        if a.base() != addr & 0xffff_ffff {
            return ub("freeing a pointer that is not the start of its allocation");
        }
        if !a.guards.is_empty() {
            return ub("freeing memory that a live call's parameter protects");
        }
        self.used -= a.data.len() as u64 + 64;
        let start = a.start as u32;
        self.allocs.remove(&id);
        if self.narrow {
            self.starts.remove(&start);
        }
        Ok(())
    }
    pub fn base_pointer(&self, addr: u64) -> Option<(Kind, u64)> {
        let addr = self.inner_at(addr);
        let a = self.allocs.get(&((addr >> 32) as u32))?;
        Some((a.kind, (addr & 0xffff_ffff).wrapping_sub(a.base())))
    }

    fn descends(tags: &[Tag], mut t: u32, from: u32) -> bool {
        while t > from {
            t = tags[t as usize].parent;
        }
        t == from
    }

    fn contested(a: &Alloc, tags: &[Tag], at: usize, len: usize, tag: u32) -> bool {
        tag != 0
            && a.guards.iter().any(|g| {
                let child = Self::descends(tags, tag, g.tag);
                let hostile = match g.kind {
                    GuardKind::ReadOnly if child => FOREIGN_WRITE,
                    GuardKind::NoAlias | GuardKind::Exclusive => if child { FOREIGN_WRITE } else { CHILD_WRITE },
                    _ => 0,
                };
                (at..at + len).any(|k| k.checked_sub(g.base).and_then(|k| g.state.get(k)).is_some_and(|s| s & hostile != 0))
            })
    }

    fn locate(&self, p: &Val, off: i64, len: u64, align_log2: u8) -> Res<(u32, usize)> {
        if p.undef[0] != 0 {
            return ub("memory access through an uninitialized address");
        }
        let addr = self.inner(p, off);
        let id = (addr >> 32) as u32;
        if p.prov != 0 && self.tags[p.prov as usize].alloc != id {
            return ub(format!("access of {len} bytes at {addr:#x} outside the allocation the pointer was derived from"));
        }
        let Some(a) = self.allocs.get(&id) else {
            return ub(if addr < 1 << 32 {
                format!("access through null or a non-pointer ({addr:#x})")
            } else if id >= FUNC_BASE {
                "data access through a code pointer".into()
            } else {
                format!("access at {addr:#x} to memory that is no longer live")
            });
        };
        let at = (addr & 0xffff_ffff).wrapping_sub(a.base());
        if at.checked_add(len).is_none_or(|e| e > a.data.len() as u64) {
            return ub(format!("out-of-bounds access: {len} bytes at offset {} of a {}-byte allocation ({:?})", at as i64, a.data.len(), a.kind));
        }
        if addr & ((1u64 << align_log2) - 1) != 0 {
            return ub(format!("misaligned access: offset {at} of a {}-aligned allocation is not {}-aligned", 1u32 << a.align_log2, 1u32 << align_log2));
        }
        Ok((id, at as usize))
    }

    fn touch(&mut self, id: u32, at: usize, len: usize, tag: u32, mode: Access) -> Res<()> {
        self.touch_changing(id, at, len, tag, mode, &|_| true)
    }
    fn touch_changing(&mut self, id: u32, at: usize, len: usize, tag: u32, mode: Access, changes: &dyn Fn(usize) -> bool) -> Res<()> {
        let Memory { allocs, tags, now, track_stamps, pure_since, fiber, closed, written, growing, .. } = self;
        let a = allocs.get_mut(&id).unwrap();
        let write = mode == Access::Write;
        if write {
            if !a.writable {
                return ub("write to read-only memory");
            }
            if a.birth < *pure_since && *pure_since != u64::MAX {
                return ub("a function marked pure writes memory");
            }
            if *growing > 0 && len > 0 {
                written.push((id, at, len));
            }
            if *track_stamps {
                if a.stamps.is_empty() {
                    a.stamps = vec![0; a.data.len()];
                }
                (0..len).filter(|k| changes(*k)).for_each(|k| a.stamps[at + k] = *now);
            }
        }
        let owner = a.guards.iter().filter(|g| g.kind == GuardKind::Exclusive && tag != 0 && Self::descends(tags, tag, g.tag)).map(|g| g.frame).max();
        for g in &mut a.guards {
            let child = tag != 0 && Self::descends(tags, tag, g.tag);
            let lent = owner.is_some_and(|o| o > g.frame);
            match g.kind {
                GuardKind::Context if child => {
                    if at < g.base || at + len > g.base + g.state.len() {
                        return ub("an access through the context parameter leaves its promised bytes");
                    }
                }
                GuardKind::NoAlias | GuardKind::Exclusive if tag != 0 => {
                    let alone = g.kind == GuardKind::Exclusive;
                    if alone && child && !a.writable {
                        return ub("a noalias parameter that is not readonly leads to read-only memory");
                    }
                    let write = write || alone && child;
                    let bit = match (child, write) {
                        (true, false) => CHILD_READ,
                        (true, true) => CHILD_WRITE,
                        (false, false) => FOREIGN_READ,
                        (false, true) => FOREIGN_WRITE,
                    };
                    for s in g.window(at, len) {
                        *s |= bit;
                        if *s & (CHILD_READ | CHILD_WRITE) != 0 && *s & (FOREIGN_READ | FOREIGN_WRITE) != 0 && *s & (CHILD_WRITE | FOREIGN_WRITE) != 0 {
                            return ub("noalias violated: memory of a noalias parameter is accessed through another pointer during the call");
                        }
                    }
                }
                GuardKind::ReadOnly if write || lent && child => {
                    if child {
                        return ub("write through a readonly parameter");
                    }
                    if g.fiber != *fiber || g.frame < *closed {
                        for (k, byte) in (at..at + len).zip(&a.data[at..]) {
                            g.kept.entry(k).or_insert(*byte);
                        }
                        continue;
                    }
                    for s in g.window(at, len) {
                        *s |= FOREIGN_WRITE;
                        if *s & CHILD_READ != 0 {
                            return ub("readonly violated: the pointee of a readonly parameter is written during the call");
                        }
                    }
                }
                GuardKind::ReadOnly if child => {
                    if !g.kept.is_empty() && (at..at + len).zip(&a.data[at..]).any(|(k, byte)| g.kept.get(&k).is_some_and(|b| b != byte)) {
                        return ub("readonly violated: a function that is not inlined or another stack changed the pointee of a readonly parameter and did not restore it");
                    }
                    for s in g.window(at, len) {
                        *s |= CHILD_READ;
                        if *s & FOREIGN_WRITE != 0 {
                            return ub("readonly violated: the pointee of a readonly parameter is written during the call");
                        }
                    }
                }
                GuardKind::Invariant if write || lent => {
                    if g.window(at, len).iter().enumerate().any(|(k, s)| *s != 0 && (lent || changes(k))) {
                        return ub("invariant violated: an invariant location changes while the function runs");
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub fn protect(&mut self, frame: u64, p: &mut Val, flags: u8, deref: u32) -> Res<Option<u32>> {
        let addr = self.inner(p, 0);
        let id = (addr >> 32) as u32;
        let Some(a) = self.allocs.get_mut(&id) else { return Ok(None) };
        let parent = if p.prov == 0 { a.tag } else { p.prov };
        let tag = self.tags.len() as u32;
        self.tags.push(Tag { alloc: id, parent });
        p.prov = tag;
        let at = (addr & 0xffff_ffff).wrapping_sub(1 << a.align_log2) as usize;
        let has = |f: u8| flags & f != 0;
        let alone = has(Param::NOALIAS) && !has(Param::READONLY);
        if alone && deref > 0 && !a.writable {
            return ub("a noalias parameter that is not readonly points to read-only memory");
        }
        let inside = deref > 0 && at.checked_add(deref as usize).is_some_and(|e| e <= a.data.len());
        if alone && inside && a.guards.iter_mut().any(|g| g.kind == GuardKind::Invariant && g.window(at, deref as usize).iter().any(|s| *s != 0)) {
            return ub("a noalias parameter that is not readonly points to an invariant location");
        }
        for (on, kind) in [(alone, GuardKind::Exclusive), (has(Param::NOALIAS) && !alone, GuardKind::NoAlias), (has(Param::READONLY), GuardKind::ReadOnly), (has(Param::CTX), GuardKind::Context)] {
            if on {
                let state = vec![if alone { CHILD_WRITE } else { CHILD_READ }; deref as usize];
                a.guards.push(Guard { frame, fiber: self.fiber, kept: FxHashMap::default(), tag, kind, base: at, state, claimed: at..at + if alone { deref as usize } else { 0 } });
            }
        }
        Ok(Some(id))
    }
    pub fn writable(&self, p: &Val, off: i64) -> bool {
        self.allocs.get(&((self.inner(p, off) >> 32) as u32)).is_some_and(|a| a.writable)
    }
    pub fn claim(&mut self, p: &Val, len: u64) -> Res<()> {
        let (id, at) = self.locate(p, 0, len, 0)?;
        let Memory { allocs, tags, .. } = self;
        let a = allocs.get_mut(&id).unwrap();
        for g in a.guards.iter_mut().filter(|g| g.kind == GuardKind::Exclusive) {
            if p.prov == 0 || !Self::descends(tags, p.prov, g.tag) {
                continue;
            }
            if !a.writable {
                return ub("a noalias parameter that is not readonly leads to read-only memory");
            }
            if g.has_claimed(at, len as usize) {
                continue;
            }
            for s in g.window(at, len as usize) {
                *s |= CHILD_WRITE;
                if *s & (FOREIGN_READ | FOREIGN_WRITE) != 0 {
                    return ub("noalias violated: memory of a noalias parameter is accessed through another pointer during the call");
                }
            }
            g.remember_claimed(at, len as usize);
        }
        Ok(())
    }
    pub fn unprotect(&mut self, frame: u64, id: u32) {
        if let Some(a) = self.allocs.get_mut(&id) {
            a.guards.retain(|g| g.frame != frame);
        }
    }
    pub fn mark_invariant(&mut self, frame: u64, p: &Val, off: i64, len: u64) -> Res<u32> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = self.allocs.get_mut(&id).unwrap();
        if !a.stamps.is_empty() && a.stamps[at..at + len as usize].iter().any(|s| *s >= frame) {
            return ub("invariant violated: an invariant location was changed earlier in the same call");
        }
        let k = match a.guards.iter().position(|g| g.frame == frame && g.kind == GuardKind::Invariant) {
            Some(k) => k,
            None => {
                a.guards.push(Guard { frame, fiber: self.fiber, kept: FxHashMap::default(), tag: 0, kind: GuardKind::Invariant, base: at, state: vec![], claimed: at..at });
                a.guards.len() - 1
            }
        };
        a.guards[k].window(at, len as usize).fill(CHILD_READ);
        Ok(id)
    }
    pub fn check_deref(&self, p: &Val, len: u64, align_log2: u8) -> Res<()> {
        self.locate(p, 0, len, align_log2).map(|_| ())
    }

    pub fn load(&mut self, ty: Type, p: &Val, off: i64, align_log2: u8, ahead: bool) -> Res<Val> {
        let n = ty.bytes() as usize;
        let (id, at) = self.locate(p, off, n as u64, align_log2)?;
        if !ahead {
            self.touch(id, at, n, p.prov, Access::Read)?;
        }
        let a = &self.allocs[&id];
        let lane = if ty.is_float() { ty.scalar_bytes() } else { 0 };
        self.split_nan |= !a.nans.is_empty() && nans_among(a, at, n).any(|(o, size)| size != lane || o < at as u32 || (o - at as u32) % size != 0);
        let mut v = Val::from_bytes(ty, &a.data[at..at + n]);
        if ahead && Self::contested(a, &self.tags, at, n, p.prov) {
            v.undef = Val::from_bytes(ty, &[0xff; Type::MAX_BYTES as usize][..n]).w;
            self.loaded_undefined = true;
            return Ok(v);
        }
        if a.undef[at..at + n].iter().any(|u| *u != 0) {
            v.undef = Val::from_bytes(ty, &a.undef[at..at + n]).w;
            self.loaded_undefined = true;
        }
        if ty.scalar() == Type::B1 {
            for i in 0..ty.lanes() {
                if v.lane_undef(i) != 0 {
                    v.set_lane(i, 0);
                    v.set_lane_undef(i, 1);
                } else if v.lane(i) > 1 {
                    return ub("b1 loaded from a byte that is neither 0 nor 1");
                }
            }
        }
        if ty.is_ptr() && !a.provs.is_empty() {
            v.prov = a.provs.get(&(at as u32)).copied().unwrap_or(0);
        }
        Ok(v)
    }
    pub fn store(&mut self, v: &Val, p: &Val, off: i64, align_log2: u8) -> Res<()> {
        let word = self.word();
        let n = v.ty.bytes() as usize;
        let (id, at) = self.locate(p, off, n as u64, align_log2)?;
        let (data, undef) = (v.to_bytes(), v.undef_bytes());
        if self.track_stamps {
            let a = &self.allocs[&id];
            let kept: Vec<bool> = (0..n).map(|k| a.data[at + k] == data[k] && a.undef[at + k] == undef[k]).collect();
            self.touch_changing(id, at, n, p.prov, Access::Write, &|k| !kept[k])?;
        } else {
            self.touch(id, at, n, p.prov, Access::Write)?;
        }
        let a = self.allocs.get_mut(&id).unwrap();
        a.data[at..at + n].copy_from_slice(&data[..n]);
        a.undef[at..at + n].copy_from_slice(&undef[..n]);
        self.split_nan |= overwritten(a, at, n, word);
        if v.ty.is_ptr() && v.prov != 0 {
            a.provs.insert(at as u32, v.prov);
        }
        if v.ty.is_float() {
            let size = v.ty.scalar_bytes();
            for i in (0..v.ty.lanes()).filter(|i| crate::sem::is_nan(v.ty, v.lane(*i))) {
                let o = at as u32 + i as u32 * size;
                self.split_nan |= o % size != 0;
                a.nans.insert(o, size);
            }
        }
        Ok(())
    }
    pub fn mark_plain(&mut self, p: &Val, off: i64, len: u64) -> Res<()> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = self.allocs.get_mut(&id).unwrap();
        a.plain.resize(a.data.len(), false);
        a.plain[at..at + len as usize].fill(true);
        Ok(())
    }
    pub fn is_plain(&self, p: &Val, off: i64, len: u64) -> Res<bool> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = &self.allocs[&id];
        Ok(!a.plain.is_empty() && a.plain[at..at + len as usize].contains(&true))
    }
    pub fn copy(&mut self, dst: &Val, src: &Val, len: u64, align_log2: u8, overlap_ok: bool) -> Res<()> {
        if len == 0 {
            return Ok(());
        }
        let (sid, s) = self.locate(src, 0, len, align_log2)?;
        let (did, d) = self.locate(dst, 0, len, align_log2)?;
        let n = len as usize;
        if !overlap_ok && sid == did && s < d + n && d < s + n {
            return ub("memcopy of overlapping regions");
        }
        let word = self.word();
        self.touch(sid, s, n, src.prov, Access::Read)?;
        self.touch(did, d, n, dst.prov, Access::Write)?;
        let a = &self.allocs[&sid];
        let (data, undef) = (a.data[s..s + n].to_vec(), a.undef[s..s + n].to_vec());
        let provs: Vec<(u32, u32)> = a.provs.range(s as u32..(s + n) as u32).filter(|(o, _)| **o as usize + word as usize <= s + n).map(|(o, t)| (*o, *t)).collect();
        let nans: Vec<(u32, u32)> = nans_among(a, s, n).collect();
        let a = self.allocs.get_mut(&did).unwrap();
        a.data[d..d + n].copy_from_slice(&data);
        a.undef[d..d + n].copy_from_slice(&undef);
        self.split_nan |= overwritten(a, d, n, word);
        for (o, size) in nans {
            let whole = o >= s as u32 && (o + size) as usize <= s + n && (o as usize - s + d).is_multiple_of(size as usize);
            self.split_nan |= !whole;
            if whole {
                a.nans.insert(o - s as u32 + d as u32, size);
            }
        }
        a.provs.extend(provs.iter().map(|(o, t)| (o - s as u32 + d as u32, *t)));
        Ok(())
    }
    pub fn fill(&mut self, dst: &Val, byte: &Val, len: u64, align_log2: u8) -> Res<()> {
        let word = self.word();
        if len == 0 {
            return Ok(());
        }
        let (id, d) = self.locate(dst, 0, len, align_log2)?;
        let n = len as usize;
        self.touch(id, d, n, dst.prov, Access::Write)?;
        let a = self.allocs.get_mut(&id).unwrap();
        a.data[d..d + n].fill(byte.w[0] as u8);
        a.undef[d..d + n].fill(byte.undef[0] as u8);
        self.split_nan |= overwritten(a, d, n, word);
        Ok(())
    }
    pub fn start_growing(&mut self) -> usize {
        self.growing += 1;
        self.written.len()
    }
    pub fn end_growing(&mut self) {
        self.growing -= 1;
        if self.growing == 0 {
            self.written.clear();
        }
    }
    pub fn forget(&mut self, p: &Val, len: u64, written_since: usize) -> Res<()> {
        if self.base_pointer(p.w[0]).is_none() {
            return Ok(());
        }
        let (id, at) = self.locate(p, 0, len, 0)?;
        let end = at + len as usize;
        let Memory { allocs, written, .. } = self;
        let a = allocs.get_mut(&id).unwrap();
        if !a.writable {
            return Ok(());
        }
        let kept: Vec<(usize, Vec<u8>)> = written[written_since..].iter().filter(|w| w.0 == id && w.1 < end && w.1 + w.2 > at).map(|w| (w.1, a.undef[w.1..w.1 + w.2].to_vec())).collect();
        a.undef[at..end].fill(0xff);
        for (from, was) in kept {
            a.undef[from..from + was.len()].copy_from_slice(&was);
        }
        Ok(())
    }
    pub fn compare(&mut self, x: &Val, y: &Val, len: u64) -> Res<Option<std::cmp::Ordering>> {
        if len == 0 {
            return Ok(Some(std::cmp::Ordering::Equal));
        }
        let n = len as usize;
        let (xi, xa) = self.locate(x, 0, len, 0)?;
        let (yi, ya) = self.locate(y, 0, len, 0)?;
        self.touch(xi, xa, n, x.prov, Access::Read)?;
        self.touch(yi, ya, n, y.prov, Access::Read)?;
        let (p, q) = (&self.allocs[&xi], &self.allocs[&yi]);
        self.split_nan |= nans_among(p, xa, n).chain(nans_among(q, ya, n)).next().is_some();
        if p.undef[xa..xa + n].iter().chain(&q.undef[ya..ya + n]).any(|u| *u != 0) {
            return Ok(None);
        }
        Ok(Some(p.data[xa..xa + n].cmp(&q.data[ya..ya + n])))
    }
    pub fn peek(&self, p: u64, len: u64) -> Res<(Vec<u8>, Vec<u8>)> {
        let (id, at) = self.locate(&Val::ptr(p), 0, len, 0)?;
        let a = &self.allocs[&id];
        Ok((a.data[at..at + len as usize].to_vec(), a.undef[at..at + len as usize].to_vec()))
    }
    pub fn poke(&mut self, p: u64, bytes: &[u8]) -> Res<()> {
        let word = self.word();
        let (id, at) = self.locate(&Val::ptr(p), 0, bytes.len() as u64, 0)?;
        let a = self.allocs.get_mut(&id).unwrap();
        a.data[at..at + bytes.len()].copy_from_slice(bytes);
        a.undef[at..at + bytes.len()].fill(0);
        self.split_nan |= overwritten(a, at, bytes.len(), word);
        Ok(())
    }
    pub fn poke_ptr(&mut self, p: u64, v: &Val) -> Res<()> {
        let n = self.word();
        self.poke(p, &v.w[0].to_le_bytes()[..n as usize])?;
        let (id, at) = self.locate(&Val::ptr(p), 0, n as u64, 0)?;
        self.allocs.get_mut(&id).unwrap().provs.insert(at as u32, v.prov);
        Ok(())
    }
    pub fn unwritten_input(&self, p: &Val, off: i64) -> Option<(u32, u32)> {
        let addr = self.inner(p, off);
        let id = (addr >> 32) as u32;
        if !(INPUT_BASE..FUNC_BASE).contains(&id) {
            return None;
        }
        let a = self.allocs.get(&id)?;
        let at = (addr & 0xffff_ffff).wrapping_sub(a.base()) as usize;
        let word = self.word() as usize;
        let fresh = at + word <= a.data.len() && (a.stamps.is_empty() || a.stamps[at..at + word].iter().all(|s| *s == 0));
        fresh.then_some((id, at as u32))
    }
    pub fn absolute(&self, p: &Val, off: i64) -> u64 {
        p.w[0].wrapping_add(off as u64) & crate::sem::mask(8 * self.word())
    }
}

fn nans_among(a: &Alloc, at: usize, n: usize) -> impl Iterator<Item = (u32, u32)> {
    let (at, end) = (at as u32, (at + n) as u32);
    a.nans.range(at.saturating_sub(7)..end).filter(move |(o, size)| **o + **size > at).map(|(o, size)| (*o, *size))
}
fn overwritten(a: &mut Alloc, at: usize, n: usize, word: u32) -> bool {
    if !a.plain.is_empty() {
        a.plain[at..at + n].fill(false);
    }
    let mut split = false;
    if !a.nans.is_empty() {
        let dead: Vec<(u32, u32)> = nans_among(a, at, n).collect();
        for (o, size) in dead {
            split |= (o as usize) < at || (o + size) as usize > at + n;
            a.nans.remove(&o);
        }
    }
    if a.provs.is_empty() {
        return split;
    }
    let from = (at as u32).saturating_sub(word - 1);
    let dead: Vec<u32> = a.provs.range(from..(at + n) as u32).map(|(o, _)| *o).collect();
    for o in dead {
        a.provs.remove(&o);
    }
    split
}

impl HostMem for Memory {
    fn carry(&mut self, from: u64, to: u64, len: u64) -> Res<()> {
        self.copy(&Val::ptr(to), &Val::ptr(from), len, 0, false)
    }
    fn alloc(&mut self, size: u64, align: u64) -> Res<u64> {
        Ok(self.allocate(Kind::Heap, size, align.trailing_zeros() as u8, true)?.w[0])
    }
    fn free(&mut self, addr: u64) -> Res<()> {
        self.release(addr)
    }
    fn allocation(&self, addr: u64) -> Option<(u64, u64)> {
        self.allocs.get(&((addr >> 32) as u32)).map(|a| (addr >> 32 << 32 | a.base(), a.data.len() as u64))
    }
    fn cut(&mut self, addr: u64, size: u64) -> Res<()> {
        let a = self.allocs.get_mut(&((addr >> 32) as u32)).unwrap();
        if !a.guards.is_empty() {
            return ub("unmapping memory that a live call's parameter protects");
        }
        let keep = size as usize;
        self.used -= (a.data.len() - keep) as u64;
        a.data.truncate(keep);
        a.undef.truncate(keep);
        a.plain.truncate(keep);
        a.stamps.truncate(keep);
        a.provs.split_off(&(size as u32));
        a.nans.split_off(&(size as u32));
        Ok(())
    }
    fn read(&mut self, addr: u64, len: u64) -> Res<Vec<u8>> {
        if len == 0 {
            return Ok(vec![]);
        }
        let (data, undef) = self.peek(addr, len)?;
        if undef.iter().any(|u| *u != 0) {
            return ub("uninitialized memory passed to the host");
        }
        Ok(data)
    }
    fn write(&mut self, addr: u64, bytes: &[u8]) -> Res<()> {
        if bytes.is_empty() { Ok(()) } else { self.poke(addr, bytes) }
    }
}
