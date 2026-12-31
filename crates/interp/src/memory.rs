use crate::hidden::decides;
use crate::val::*;
use dream_base::FxHashMap;
use dream_base::alloc::zeros;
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
pub const WORDS_OF_NEW_STACK: u64 = 3;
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
    fn cut_front(&mut self, addr: u64, size: u64) -> Res<()>;
    fn unmap(&mut self, addr: u64, len: u64) -> Res<()> {
        match self.allocation(addr) {
            Some((start, size)) if addr == start && len >= size => self.free(start),
            Some((start, size)) if addr > start && addr < start + size && addr + len >= start + size => self.cut(start, addr - start),
            Some((start, _)) if addr == start && len.is_multiple_of(PAGE) => self.cut_front(start, len),
            Some(_) => ub("unmapping pages in the middle of others that stay"),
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
    promised: bool,
    claimed: Range<usize>,
}
const CHILD_READ: u8 = 1;
const CHILD_WRITE: u8 = 2;
const FOREIGN_READ: u8 = 4;
const FOREIGN_WRITE: u8 = 8;

impl Guard {
    fn keeps_alive(&self) -> bool {
        self.kind != GuardKind::Exclusive || self.promised
    }
    fn window(&mut self, at: usize, len: usize) -> &mut [u8] {
        if self.state.is_empty() {
            self.base = at;
        }
        if at < self.base {
            let more = (self.base - at).max(self.state.len()).min(self.base);
            let mut wider = Vec::with_capacity(more + self.state.len());
            wider.resize(more, 0);
            wider.extend_from_slice(&self.state);
            self.state = wider;
            self.base -= more;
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
    id: u32,
    kind: Kind,
    align_log2: u8,
    writable: bool,
    birth: u64,
    tag: u32,
    front: u64,
    data: Vec<u8>,
    undef: Vec<u8>,
    plain: Vec<u8>,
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

const NEAR: usize = 1 << 24;
const PAGE: u64 = 4096;
const NOWHERE: u32 = u32::MAX;
const KEPT_BUFFER: usize = 4096;

#[derive(Default)]
struct Table {
    near: Vec<u32>,
    far: FxHashMap<u32, u32>,
    all: Vec<Alloc>,
    free: Vec<u32>,
}
impl Table {
    #[inline]
    fn place(&self, id: u32) -> Option<usize> {
        match self.near.get(id as usize) {
            Some(&NOWHERE) => None,
            Some(&ix) => Some(ix as usize),
            None => self.far.get(&id).map(|ix| *ix as usize),
        }
    }
    #[inline]
    fn get(&self, id: u32) -> Option<&Alloc> {
        self.place(id).map(|ix| &self.all[ix])
    }
    #[inline]
    fn get_mut(&mut self, id: u32) -> Option<&mut Alloc> {
        self.place(id).map(|ix| &mut self.all[ix])
    }
    fn insert(&mut self, new: Alloc, size: usize, undef: u8) {
        let id = new.id;
        let ix = self.free.pop().unwrap_or(self.all.len() as u32);
        match self.all.get_mut(ix as usize) {
            Some(old) if size <= KEPT_BUFFER => {
                let (mut data, mut held) = (std::mem::take(&mut old.data), std::mem::take(&mut old.undef));
                data.clear();
                data.resize(size, 0);
                held.clear();
                held.resize(size, undef);
                *old = Alloc { data, undef: held, ..new };
            }
            old => {
                let new = Alloc { data: zeros(size), undef: if undef == 0 { zeros(size) } else { vec![undef; size] }, ..new };
                match old {
                    Some(old) => *old = new,
                    None => self.all.push(new),
                }
            }
        }
        if id as usize >= NEAR {
            self.far.insert(id, ix);
            return;
        }
        if self.near.len() <= id as usize {
            self.near.resize(id as usize + 1, NOWHERE);
        }
        self.near[id as usize] = ix;
    }
    fn remove(&mut self, id: u32) {
        let Some(ix) = self.place(id) else { return };
        match self.near.get_mut(id as usize) {
            Some(place) => *place = NOWHERE,
            None => {
                self.far.remove(&id);
            }
        }
        let a = &mut self.all[ix];
        if a.data.capacity() > KEPT_BUFFER {
            (a.data, a.undef) = (vec![], vec![]);
        }
        (a.plain, a.stamps, a.guards) = (vec![], vec![], vec![]);
        a.provs.clear();
        a.nans.clear();
        self.free.push(ix as u32);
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
    allocs: Table,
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
    pub(crate) hides: bool,
    written: Vec<(u32, usize, usize)>,
    growing: u32,
    children: Vec<bool>,
    fleeting: Option<Fleeting>,
}

struct Fleeting {
    alloc: usize,
    by: u8,
    at: std::ops::Range<usize>,
    only: Vec<u32>,
    changed: Vec<u8>,
    last_seen: Vec<u8>,
    reads: Vec<u32>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Shows<'a> {
    AnotherEachTime,
    Always(&'a [u8]),
    Only(&'a [u32]),
    AnotherAt(usize, u8),
}

pub fn another(was: u8, by: u8) -> u8 {
    was.wrapping_mul(5).wrapping_add(by) | 1
}
pub const ANOTHER: u8 = 0x35;
pub const ANY_READ: u32 = u32::MAX;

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
        Memory { narrow, starts: BTreeMap::new(), low: NARROW_DATA as u64, high: NARROW_INPUTS as u64, allocs: Table::default(), next: 1, tags: vec![Tag { alloc: 0, parent: 0 }], used: 0, limit, track_stamps: false, now: 0, fiber: 0, closed: 0, pure_since: u64::MAX, loaded_undefined: false, split_nan: false, hides: false, written: vec![], growing: 0, children: vec![], fleeting: None }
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
            id,
            kind,
            align_log2,
            writable,
            birth: self.now,
            tag,
            front: 0,
            data: vec![],
            undef: vec![],
            plain: vec![],
            provs: BTreeMap::new(), nans: BTreeMap::new(),
            stamps: vec![],
            guards: vec![],
        };
        let mut p = Val::pointer(self.narrow, a.start);
        p.prov = tag;
        self.allocs.insert(a, size as usize, undef);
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
        match self.allocs.get(id) {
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
            Some((start, id)) if self.allocs.get(*id).is_some_and(|a| (addr - start) as u64 <= a.data.len() as u64) => self.within(*id, addr as u64),
            _ => addr as u64,
        }
    }
    #[inline]
    fn inner(&self, p: &impl Pointer, off: i64) -> u64 {
        let p = p.small();
        let addr = p.w.wrapping_add(off as u64);
        if self.narrow && p.prov != 0 { self.within(self.tags[p.prov as usize].alloc, addr) } else { self.inner_at(addr) }
    }
    fn word(&self) -> u32 {
        if self.narrow { 4 } else { 8 }
    }
    pub fn id_of(&self, p: &impl Pointer) -> u32 {
        (self.inner(p, 0) >> 32) as u32
    }
    pub fn release(&mut self, addr: u64) -> Res<()> {
        let addr = self.inner_at(addr);
        let id = (addr >> 32) as u32;
        let Some(a) = self.allocs.get(id) else { return ub("freeing memory that is not live") };
        if a.base() + a.front != addr & 0xffff_ffff {
            return ub("freeing a pointer that is not the start of its allocation");
        }
        if a.guards.iter().any(Guard::keeps_alive) {
            return ub("freeing memory that a live call's parameter protects");
        }
        self.used -= a.data.len() as u64 - a.front + 64;
        let start = a.start as u32;
        self.allocs.remove(id);
        if self.narrow {
            self.starts.remove(&start);
        }
        Ok(())
    }
    pub fn base_pointer(&self, addr: u64) -> Option<(Kind, u64)> {
        let addr = self.inner_at(addr);
        let a = self.allocs.get((addr >> 32) as u32)?;
        Some((a.kind, (addr & 0xffff_ffff).wrapping_sub(a.base())))
    }

    fn climb(tags: &[Tag], t: &mut u32, to: u32) -> bool {
        if to == 0 {
            return true;
        }
        while *t > to {
            *t = tags[*t as usize].parent;
        }
        *t == to
    }

    fn contested(a: &Alloc, tags: &[Tag], at: usize, len: usize, tag: u32) -> bool {
        let mut t = tag;
        tag != 0
            && a.guards.iter().rev().any(|g| {
                let child = Self::climb(tags, &mut t, g.tag);
                let hostile = match g.kind {
                    GuardKind::ReadOnly if child => FOREIGN_WRITE,
                    GuardKind::NoAlias | GuardKind::Exclusive => if child { FOREIGN_WRITE } else { CHILD_WRITE },
                    _ => 0,
                };
                (at..at + len).any(|k| k.checked_sub(g.base).and_then(|k| g.state.get(k)).is_some_and(|s| s & hostile != 0))
            })
    }

    #[inline]
    fn locate(&self, p: &impl Pointer, off: i64, len: u64, align_log2: u8) -> Res<(usize, usize)> {
        let p = p.small();
        let addr = p.w.wrapping_add(off as u64);
        let id = (addr >> 32) as u32;
        if !self.narrow
            && p.undef == 0
            && (p.prov == 0 || self.tags[p.prov as usize].alloc == id)
            && let Some(ix) = self.allocs.place(id)
        {
            let a = &self.allocs.all[ix];
            let at = (addr & 0xffff_ffff).wrapping_sub(a.base());
            if at.checked_add(len).is_some_and(|e| e <= a.data.len() as u64) && at >= a.front && addr & ((1u64 << align_log2) - 1) == 0 {
                return Ok((ix, at as usize));
            }
        }
        self.locate_or_tell(p, off, len, align_log2)
    }
    #[cold]
    #[inline(never)]
    fn locate_or_tell(&self, p: Small, off: i64, len: u64, align_log2: u8) -> Res<(usize, usize)> {
        if p.undef != 0 {
            return ub("memory access through an uninitialized address");
        }
        let addr = self.inner(&p, off);
        let id = (addr >> 32) as u32;
        if p.prov != 0 && self.tags[p.prov as usize].alloc != id {
            return ub(format!("access of {len} bytes at {addr:#x} outside the allocation the pointer was derived from"));
        }
        let Some(ix) = self.allocs.place(id) else {
            return ub(if addr < 1 << 32 {
                format!("access through null or a non-pointer ({addr:#x})")
            } else if id >= FUNC_BASE {
                "data access through a code pointer".into()
            } else {
                format!("access at {addr:#x} to memory that is no longer live")
            });
        };
        let a = &self.allocs.all[ix];
        let at = (addr & 0xffff_ffff).wrapping_sub(a.base());
        if at.checked_add(len).is_none_or(|e| e > a.data.len() as u64) {
            return ub(format!("out-of-bounds access: {len} bytes at offset {} of a {}-byte allocation ({:?})", at as i64, a.data.len(), a.kind));
        }
        if at < a.front && len != 0 {
            return ub(format!("access of {len} bytes at offset {at} to pages that were unmapped, the first {} bytes of an allocation", a.front));
        }
        if addr & ((1u64 << align_log2) - 1) != 0 {
            return ub(format!("misaligned access: offset {at} of a {}-aligned allocation is not {}-aligned", 1u32 << a.align_log2, 1u32 << align_log2));
        }
        Ok((ix, at as usize))
    }

    #[inline]
    fn is_free_to(&self, ix: usize, mode: Access) -> bool {
        let a = &self.allocs.all[ix];
        a.guards.is_empty() && (mode == Access::Read || a.writable && !self.track_stamps && self.growing == 0 && (self.pure_since == u64::MAX || a.birth >= self.pure_since))
    }
    #[inline]
    fn touch(&mut self, ix: usize, at: usize, len: usize, tag: u32, mode: Access) -> Res<()> {
        if self.is_free_to(ix, mode) { Ok(()) } else { self.touch_changing(ix, at, len, tag, mode, &|_| true) }
    }
    fn touch_changing(&mut self, ix: usize, at: usize, len: usize, tag: u32, mode: Access, changes: &dyn Fn(usize) -> bool) -> Res<()> {
        let Memory { allocs, tags, now, track_stamps, pure_since, fiber, closed, written, growing, children, .. } = self;
        let a = &mut allocs.all[ix];
        let write = mode == Access::Write;
        if write {
            if !a.writable {
                return ub("write to read-only memory");
            }
            if a.birth < *pure_since && *pure_since != u64::MAX {
                return ub("a function marked pure writes memory");
            }
            if *growing > 0 && len > 0 {
                written.push((a.id, at, len));
            }
            if *track_stamps {
                if a.stamps.is_empty() {
                    a.stamps = vec![0; a.data.len()];
                }
                (0..len).filter(|k| changes(*k)).for_each(|k| a.stamps[at + k] = *now);
            }
        }
        let mut t = tag;
        children.clear();
        children.extend(a.guards.iter().rev().map(|g| tag != 0 && Self::climb(tags, &mut t, g.tag)));
        let owner = a.guards.iter().rev().zip(&*children).filter(|(g, child)| g.kind == GuardKind::Exclusive && **child).map(|(g, _)| g.frame).max();
        for (g, child) in a.guards.iter_mut().zip(children.iter().rev().copied()) {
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

    pub fn protect(&mut self, frame: u64, p: &mut Small, flags: u8, deref: u32) -> Res<Option<u32>> {
        let addr = self.inner(p, 0);
        let id = (addr >> 32) as u32;
        let Some(a) = self.allocs.get_mut(id) else { return Ok(None) };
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
        if alone && inside && Self::is_only_read(&a.guards, &self.tags, parent) {
            return ub("a noalias parameter that is not readonly comes from a readonly parameter");
        }
        for (on, kind) in [(alone, GuardKind::Exclusive), (has(Param::NOALIAS) && !alone, GuardKind::NoAlias), (has(Param::READONLY), GuardKind::ReadOnly), (has(Param::CTX), GuardKind::Context)] {
            if on {
                let state = vec![if alone { CHILD_WRITE } else { CHILD_READ }; deref as usize];
                a.guards.push(Guard { frame, fiber: self.fiber, kept: FxHashMap::default(), tag, kind, base: at, state, promised: deref > 0, claimed: at..at + if alone { deref as usize } else { 0 } });
            }
        }
        Ok(Some(id))
    }
    fn is_only_read(guards: &[Guard], tags: &[Tag], tag: u32) -> bool {
        let mut t = tag;
        tag != 0 && guards.iter().rev().any(|g| Self::climb(tags, &mut t, g.tag) && g.kind == GuardKind::ReadOnly)
    }
    pub fn writable(&self, p: &impl Pointer, off: i64) -> bool {
        self.allocs.get((self.inner(p, off) >> 32) as u32).is_some_and(|a| a.writable)
    }
    pub fn claim(&mut self, p: &impl Pointer, len: u64) -> Res<()> {
        let (ix, at) = self.locate(p, 0, len, 0)?;
        let prov = p.small().prov;
        let Memory { allocs, tags, .. } = self;
        let a = &mut allocs.all[ix];
        let mut t = prov;
        let mut leads_through_an_exclusive_one = false;
        for g in a.guards.iter_mut().rev() {
            if prov == 0 || !Self::climb(tags, &mut t, g.tag) {
                continue;
            }
            if g.kind == GuardKind::ReadOnly && leads_through_an_exclusive_one {
                return ub("a noalias parameter that is not readonly comes from a readonly parameter");
            }
            if g.kind != GuardKind::Exclusive {
                continue;
            }
            leads_through_an_exclusive_one = true;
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
        if let Some(a) = self.allocs.get_mut(id) {
            a.guards.retain(|g| g.frame != frame);
        }
    }
    pub fn mark_invariant(&mut self, frame: u64, p: &impl Pointer, off: i64, len: u64) -> Res<u32> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = &mut self.allocs.all[id];
        if !a.stamps.is_empty() && a.stamps[at..at + len as usize].iter().any(|s| *s >= frame) {
            return ub("invariant violated: an invariant location was changed earlier in the same call");
        }
        let k = match a.guards.iter().position(|g| g.frame == frame && g.kind == GuardKind::Invariant) {
            Some(k) => k,
            None => {
                a.guards.push(Guard { frame, fiber: self.fiber, kept: FxHashMap::default(), tag: 0, kind: GuardKind::Invariant, base: at, state: vec![], promised: false, claimed: at..at });
                a.guards.len() - 1
            }
        };
        a.guards[k].window(at, len as usize).fill(CHILD_READ);
        Ok(a.id)
    }
    pub fn check_deref(&self, p: &impl Pointer, len: u64, align_log2: u8) -> Res<()> {
        self.locate(p, 0, len, align_log2).map(|_| ())
    }

    pub fn is_shared(&mut self, p: &impl Pointer, len: u64, shows: Shows) -> Res<()> {
        let (alloc, _) = self.locate(p, 0, len, 0)?;
        let none = vec![0; len as usize];
        let changed = if let Shows::Always(seen) = shows { seen.to_vec() } else { none.clone() };
        let only = if let Shows::Only(which) = shows { which.to_vec() } else { vec![ANY_READ; len as usize] };
        let (at, by) = match shows {
            Shows::AnotherEachTime => (0..len as usize, ANOTHER),
            Shows::AnotherAt(byte, by) => (byte..byte + 1, by),
            _ => (0..0, 0),
        };
        self.fleeting = Some(Fleeting { alloc, by, at, only, changed, last_seen: none, reads: vec![0; len as usize] });
        Ok(())
    }
    pub fn seen(&mut self) -> (Vec<u8>, Vec<u32>) {
        self.fleeting.take().map_or((vec![], vec![]), |x| (x.last_seen, x.reads))
    }
    fn change_after(&mut self, ix: usize, at: usize, n: usize, bytes: &mut [u8], undef: &mut [u8]) {
        let Some(x) = self.fleeting.as_mut().filter(|x| x.alloc == ix) else { return };
        for k in 0..n {
            let now = &mut x.changed[at + k];
            bytes[k] ^= *now;
            if x.only[at + k] != ANY_READ && x.only[at + k] != x.reads[at + k] {
                undef[k] = 0xff;
            }
            if x.at.contains(&(at + k)) {
                x.last_seen[at + k] = *now;
                *now = another(*now, x.by);
            }
            x.reads[at + k] += 1;
        }
    }
    fn is_changed_by_others(&mut self, ix: usize, at: usize, n: usize) {
        if let Some(x) = self.fleeting.as_mut().filter(|x| x.alloc == ix) {
            (at..at + n).filter(|k| x.at.contains(k)).for_each(|k| x.changed[k] = 0x5b);
            x.reads[at..at + n].iter_mut().for_each(|n| *n = (*n).max(1));
        }
    }

    pub fn alloc_of(&self, tag: u32) -> u32 {
        self.tags[tag as usize].alloc
    }
    pub fn is_inside(&self, p: Small) -> bool {
        self.allocs.get(self.alloc_of(p.prov)).is_some_and(|a| p.undef == 0 && p.w.wrapping_sub(a.start) <= a.data.len() as u64)
    }
    fn addresses_in(&self, ix: usize, at: usize, n: usize) -> impl Iterator<Item = usize> {
        let first = (at as u32).saturating_sub(self.word() - 1);
        self.allocs.all[ix].provs.range(first..(at + n) as u32).filter(|(_, tag)| **tag != 0).map(|(o, _)| *o as usize)
    }
    fn shows_an_address(&self, ty: Type, ix: usize, at: usize) -> Res<bool> {
        let n = ty.bytes() as usize;
        let mut all = self.addresses_in(ix, at, n);
        match all.next() {
            None => Ok(false),
            Some(o) if o == at && n == self.word() as usize && !ty.is_vector() && !ty.is_float() => Ok(true),
            _ => decides(),
        }
    }
    fn tears_no_address(&self, ix: usize, at: usize, n: usize) -> Res<()> {
        let word = self.word() as usize;
        if self.hides && self.addresses_in(ix, at, n).any(|o| o < at || o + word > at + n) { decides() } else { Ok(()) }
    }
    fn holds_no_address(&self, ix: usize, at: usize, n: usize) -> Res<()> {
        if self.hides && self.addresses_in(ix, at, n).next().is_some() { decides() } else { Ok(()) }
    }

    pub fn load(&mut self, ty: Type, p: &impl Pointer, off: i64, align_log2: u8, ahead: bool) -> Res<Val> {
        let n = ty.bytes() as usize;
        let (id, at) = self.locate(p, off, n as u64, align_log2)?;
        let prov = p.small().prov;
        if !ahead {
            self.touch(id, at, n, prov, Access::Read)?;
        }
        let a = &self.allocs.all[id];
        let lane = if ty.is_float() { ty.scalar_bytes() } else { 0 };
        self.split_nan |= !a.nans.is_empty() && nans_among(a, at, n).any(|(o, size)| size != lane || o < at as u32 || (o - at as u32) % size != 0);
        let mut hidden = None;
        let mut v = Val::from_bytes(ty, &a.data[at..at + n]);
        if self.fleeting.is_some() {
            let (mut bytes, mut undef) = (a.data[at..at + n].to_vec(), a.undef[at..at + n].to_vec());
            self.change_after(id, at, n, &mut bytes, &mut undef);
            v = Val::from_bytes(ty, &bytes);
            hidden = Some(undef);
        }
        let a = &self.allocs.all[id];
        let undef = hidden.as_deref().unwrap_or(&a.undef[at..at + n]);
        if ahead && Self::contested(a, &self.tags, at, n, prov) {
            v.undef = Val::from_bytes(ty, &[0xff; Type::MAX_BYTES as usize][..n]).w;
            self.loaded_undefined = true;
            return Ok(v);
        }
        if undef.iter().any(|u| *u != 0) {
            v.undef = Val::from_bytes(ty, undef).w;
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
        if !a.provs.is_empty() && (if self.hides { self.shows_an_address(ty, id, at)? } else { ty.is_ptr() }) {
            v.prov = a.provs.get(&(at as u32)).copied().unwrap_or(0);
        }
        Ok(v)
    }
    pub fn load_in_page(&mut self, ty: Type, p: Small, off: i64) -> Res<Val> {
        let n = ty.bytes() as usize;
        let (ix, first) = self.locate(&p, 0, 1, 0).or_else(|_| self.locate(&p, off, 1, 0).map(|(ix, at)| (ix, (at as i64 - off) as usize)))?;
        let a = &self.allocs.all[ix];
        let at = first.wrapping_add_signed(off as isize);
        let shown = if at < a.data.len() { at } else { a.data.len() - 1 };
        if (a.base() + shown as u64) % PAGE + (at - shown).saturating_add(n) as u64 > PAGE {
            return ub(format!("{n} bytes are read over the end of a page"));
        }
        self.holds_no_address(ix, at, n)?;
        let (mut bytes, mut undef) = ([0u8; Type::MAX_BYTES as usize], [0xffu8; Type::MAX_BYTES as usize]);
        for k in 0..n.min(a.data.len().saturating_sub(at)) {
            if !Self::contested(a, &self.tags, at + k, 1, p.prov) {
                (bytes[k], undef[k]) = (a.data[at + k], a.undef[at + k]);
            }
        }
        if self.fleeting.is_some() {
            let inside = n.min(a.data.len() - at);
            self.change_after(ix, at, inside, &mut bytes[..inside], &mut undef[..inside]);
        }
        let mut v = Val::from_bytes(ty, &bytes[..n]);
        v.undef = Val::from_bytes(ty, &undef[..n]).w;
        self.loaded_undefined = true;
        Ok(v)
    }
    #[inline]
    pub fn load_small(&mut self, ty: Type, p: Small, off: i64, align_log2: u8, ahead: bool) -> Res<Small> {
        let n = ty.bytes() as usize;
        let (ix, at) = self.locate(&p, off, n as u64, align_log2)?;
        if !self.is_free_to(ix, Access::Read) {
            if ahead {
                return self.load(ty, &p, off, align_log2, true).map(|v| v.small());
            }
            self.touch_changing(ix, at, n, p.prov, Access::Read, &|_| true)?;
        }
        if !self.allocs.all[ix].nans.is_empty() || self.fleeting.is_some() {
            return self.load(ty, &p, off, align_log2, ahead).map(|v| v.small());
        }
        let a = &self.allocs.all[ix];
        let mut v = Small::known(ty, word_of(&a.data[at..at + n]), 0);
        v.undef = word_of(&a.undef[at..at + n]);
        self.loaded_undefined |= v.undef != 0;
        if ty == Type::B1 {
            if v.undef != 0 {
                (v.w, v.undef) = (0, 1);
            } else if v.w > 1 {
                return ub("b1 loaded from a byte that is neither 0 nor 1");
            }
        }
        if !a.provs.is_empty() && (if self.hides { self.shows_an_address(ty, ix, at)? } else { ty.is_ptr() }) {
            v.prov = a.provs.get(&(at as u32)).copied().unwrap_or(0);
        }
        Ok(v)
    }
    #[inline]
    pub fn store_small(&mut self, v: Small, p: Small, off: i64, align_log2: u8) -> Res<()> {
        let word = self.word();
        let n = v.ty().bytes() as usize;
        let (ix, at) = self.locate(&p, off, n as u64, align_log2)?;
        if v.ty().is_float() {
            return self.store(&v.val(), &p, off, align_log2);
        }
        if !self.is_free_to(ix, Access::Write) {
            let a = &self.allocs.all[ix];
            let changed = (word_of(&a.data[at..at + n]) ^ v.w) | (word_of(&a.undef[at..at + n]) ^ v.undef);
            self.touch_changing(ix, at, n, p.prov, Access::Write, &|k| changed >> (8 * k) & 0xff != 0)?;
        }
        self.is_changed_by_others(ix, at, n);
        self.tears_no_address(ix, at, n)?;
        let a = &mut self.allocs.all[ix];
        put_word(&mut a.data[at..at + n], v.w);
        put_word(&mut a.undef[at..at + n], v.undef);
        self.split_nan |= overwritten(a, at, n, word);
        if (v.ty().is_ptr() || self.hides) && v.prov != 0 {
            a.provs.insert(at as u32, v.prov);
        }
        Ok(())
    }
    pub fn store(&mut self, v: &Val, p: &impl Pointer, off: i64, align_log2: u8) -> Res<()> {
        let word = self.word();
        let n = v.ty.bytes() as usize;
        let (id, at) = self.locate(p, off, n as u64, align_log2)?;
        let prov = p.small().prov;
        let (data, undef) = (v.to_bytes(), v.undef_bytes());
        if self.track_stamps {
            let a = &self.allocs.all[id];
            let mut kept = [false; Type::MAX_BYTES as usize];
            (0..n).for_each(|k| kept[k] = a.data[at + k] == data[k] && a.undef[at + k] == undef[k]);
            self.touch_changing(id, at, n, prov, Access::Write, &|k| !kept[k])?;
        } else {
            self.touch(id, at, n, prov, Access::Write)?;
        }
        self.is_changed_by_others(id, at, n);
        self.tears_no_address(id, at, n)?;
        let a = &mut self.allocs.all[id];
        a.data[at..at + n].copy_from_slice(&data[..n]);
        a.undef[at..at + n].copy_from_slice(&undef[..n]);
        self.split_nan |= overwritten(a, at, n, word);
        if (v.ty.is_ptr() || self.hides) && v.prov != 0 {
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
    pub fn mark_plain(&mut self, p: &impl Pointer, off: i64, len: u64) -> Res<()> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = &mut self.allocs.all[id];
        if a.plain.is_empty() {
            a.plain = zeros(a.data.len());
        }
        a.plain[at..at + len as usize].fill(1);
        Ok(())
    }
    pub fn is_plain(&self, p: &impl Pointer, off: i64, len: u64) -> Res<bool> {
        let (id, at) = self.locate(p, off, len, 0)?;
        let a = &self.allocs.all[id];
        Ok(!a.plain.is_empty() && a.plain[at..at + len as usize].contains(&1))
    }
    pub fn copy(&mut self, dst: &impl Pointer, src: &impl Pointer, len: u64, align_log2: u8, overlap_ok: bool) -> Res<()> {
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
        self.touch(sid, s, n, src.small().prov, Access::Read)?;
        self.touch(did, d, n, dst.small().prov, Access::Write)?;
        self.tears_no_address(sid, s, n)?;
        self.tears_no_address(did, d, n)?;
        let a = &self.allocs.all[sid];
        let (mut data, mut undef) = (a.data[s..s + n].to_vec(), a.undef[s..s + n].to_vec());
        let provs: Vec<(u32, u32)> = a.provs.range(s as u32..(s + n) as u32).filter(|(o, _)| **o as usize + word as usize <= s + n).map(|(o, t)| (*o, *t)).collect();
        let nans: Vec<(u32, u32)> = nans_among(a, s, n).collect();
        self.change_after(sid, s, n, &mut data, &mut undef);
        self.is_changed_by_others(did, d, n);
        let a = &mut self.allocs.all[did];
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
    pub fn fill(&mut self, dst: &impl Pointer, byte: Small, len: u64, align_log2: u8) -> Res<()> {
        let word = self.word();
        if len == 0 {
            return Ok(());
        }
        let (id, d) = self.locate(dst, 0, len, align_log2)?;
        let n = len as usize;
        self.touch(id, d, n, dst.small().prov, Access::Write)?;
        self.tears_no_address(id, d, n)?;
        self.is_changed_by_others(id, d, n);
        let a = &mut self.allocs.all[id];
        a.data[d..d + n].fill(byte.w as u8);
        a.undef[d..d + n].fill(byte.undef as u8);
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
    pub fn forget(&mut self, p: &impl Pointer, len: u64, written_since: usize) -> Res<()> {
        if self.base_pointer(p.small().w).is_none() {
            return Ok(());
        }
        let (ix, at) = self.locate(p, 0, len, 0)?;
        let end = at + len as usize;
        let Memory { allocs, written, .. } = self;
        let a = &mut allocs.all[ix];
        if !a.writable {
            return Ok(());
        }
        let kept: Vec<(usize, Vec<u8>)> = written[written_since..].iter().filter(|w| w.0 == a.id && w.1 < end && w.1 + w.2 > at).map(|w| (w.1, a.undef[w.1..w.1 + w.2].to_vec())).collect();
        a.undef[at..end].fill(0xff);
        for (from, was) in kept {
            a.undef[from..from + was.len()].copy_from_slice(&was);
        }
        Ok(())
    }
    pub fn compare(&mut self, x: &impl Pointer, y: &impl Pointer, len: u64) -> Res<Option<std::cmp::Ordering>> {
        if len == 0 {
            return Ok(Some(std::cmp::Ordering::Equal));
        }
        let n = len as usize;
        let (xi, xa) = self.locate(x, 0, len, 0)?;
        let (yi, ya) = self.locate(y, 0, len, 0)?;
        self.touch(xi, xa, n, x.small().prov, Access::Read)?;
        self.touch(yi, ya, n, y.small().prov, Access::Read)?;
        self.holds_no_address(xi, xa, n)?;
        self.holds_no_address(yi, ya, n)?;
        let (p, q) = (&self.allocs.all[xi], &self.allocs.all[yi]);
        self.split_nan |= nans_among(p, xa, n).chain(nans_among(q, ya, n)).next().is_some();
        if p.undef[xa..xa + n].iter().chain(&q.undef[ya..ya + n]).any(|u| *u != 0) {
            return Ok(None);
        }
        let [mut x, mut y] = [&p.data[xa..xa + n], &q.data[ya..ya + n]].map(<[u8]>::to_vec);
        let mut undef = vec![0; n];
        self.change_after(xi, xa, n, &mut x, &mut undef);
        self.change_after(yi, ya, n, &mut y, &mut undef);
        Ok(undef.iter().all(|u| *u == 0).then(|| x.cmp(&y)))
    }
    pub fn peek(&self, p: u64, len: u64) -> Res<(Vec<u8>, Vec<u8>)> {
        let (id, at) = self.locate(&Val::ptr(p), 0, len, 0)?;
        let a = &self.allocs.all[id];
        Ok((a.data[at..at + len as usize].to_vec(), a.undef[at..at + len as usize].to_vec()))
    }
    pub fn poke(&mut self, p: u64, bytes: &[u8]) -> Res<()> {
        let word = self.word();
        let (id, at) = self.locate(&Val::ptr(p), 0, bytes.len() as u64, 0)?;
        let a = &mut self.allocs.all[id];
        a.data[at..at + bytes.len()].copy_from_slice(bytes);
        a.undef[at..at + bytes.len()].fill(0);
        self.split_nan |= overwritten(a, at, bytes.len(), word);
        Ok(())
    }
    pub fn poke_ptr(&mut self, p: u64, v: &Val) -> Res<()> {
        let n = self.word();
        self.poke(p, &v.w[0].to_le_bytes()[..n as usize])?;
        let (id, at) = self.locate(&Val::ptr(p), 0, n as u64, 0)?;
        self.allocs.all[id].provs.insert(at as u32, v.prov);
        Ok(())
    }
    pub fn unwritten_input(&self, p: &impl Pointer, off: i64) -> Option<(u32, u32)> {
        let addr = self.inner(p, off);
        let id = (addr >> 32) as u32;
        if !(INPUT_BASE..FUNC_BASE).contains(&id) {
            return None;
        }
        let a = self.allocs.get(id)?;
        let at = (addr & 0xffff_ffff).wrapping_sub(a.base()) as usize;
        let word = self.word() as usize;
        let fresh = at + word <= a.data.len() && (a.stamps.is_empty() || a.stamps[at..at + word].iter().all(|s| *s == 0));
        fresh.then_some((id, at as u32))
    }
    pub fn absolute(&self, p: &impl Pointer, off: i64) -> u64 {
        p.small().w.wrapping_add(off as u64) & crate::sem::mask(8 * self.word())
    }
}

#[inline]
fn word_of(bytes: &[u8]) -> u64 {
    match *bytes {
        [a] => a as u64,
        [a, b] => u16::from_le_bytes([a, b]) as u64,
        [a, b, c, d] => u32::from_le_bytes([a, b, c, d]) as u64,
        _ => u64::from_le_bytes(bytes.try_into().unwrap()),
    }
}
#[inline]
fn put_word(bytes: &mut [u8], w: u64) {
    match bytes.len() {
        1 => bytes[0] = w as u8,
        2 => bytes.copy_from_slice(&(w as u16).to_le_bytes()),
        4 => bytes.copy_from_slice(&(w as u32).to_le_bytes()),
        _ => bytes.copy_from_slice(&w.to_le_bytes()),
    }
}
fn nans_among(a: &Alloc, at: usize, n: usize) -> impl Iterator<Item = (u32, u32)> {
    let (at, end) = (at as u32, (at + n) as u32);
    a.nans.range(at.saturating_sub(7)..end).filter(move |(o, size)| **o + **size > at).map(|(o, size)| (*o, *size))
}
#[inline]
fn overwritten(a: &mut Alloc, at: usize, n: usize, word: u32) -> bool {
    if !a.plain.is_empty() {
        a.plain[at..at + n].fill(0);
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
        self.allocs.get((addr >> 32) as u32).map(|a| ((addr >> 32 << 32 | a.base()) + a.front, a.data.len() as u64 - a.front))
    }
    fn cut(&mut self, addr: u64, size: u64) -> Res<()> {
        let a = self.allocs.get_mut((addr >> 32) as u32).unwrap();
        if a.guards.iter().any(Guard::keeps_alive) {
            return ub("unmapping memory that a live call's parameter protects");
        }
        let size = a.front + size;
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
    fn cut_front(&mut self, addr: u64, size: u64) -> Res<()> {
        let a = self.allocs.get_mut((addr >> 32) as u32).unwrap();
        if a.guards.iter().any(Guard::keeps_alive) {
            return ub("unmapping memory that a live call's parameter protects");
        }
        self.used -= size;
        a.front += size;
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
