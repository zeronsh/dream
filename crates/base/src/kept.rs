use crate::hash::hash_bytes_seeded;
use crate::image::{HUGE_PAGE, IS_LOADED, ORIGINAL, ZONE, Zone, bytes_of, map, map_over, memory, nonce, read, switch, within};
use crate::packed::{BLOCK, Block, Packer, WORDS, unpack};
use crate::par::par_for;
use crate::system::{Faults, PAGE, allow, boot, free_space, prefer_huge_pages, watch};
use crate::{Hash128, Mapping};
use std::cell::UnsafeCell;
use std::ffi::{CString, OsString, c_char};
use std::fs::File;
use std::io::{Error, Result};
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::Path;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU64, AtomicUsize, Ordering};

const MAGIC: u64 = u64::from_le_bytes(*b"dreamsta");
const NEIGHBORS: usize = 4;
const BLOCKS_PER_TURN: usize = 32;
const MOST_WRITERS: usize = 4;
const SPACE_LEFT_FREE: u64 = 1 << 30;
const EDITS: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C)]
struct Header {
    magic: u64,
    sum: u64,
    identity: Hash128,
    library: Hash128,
    key: Hash128,
    boot: Hash128,
    file: [u64; 2],
    root: usize,
    kept: usize,
    changed: usize,
    table: usize,
    near: usize,
    seed: u64,
}
const NO_HEADER: Header = Header { magic: 0, sum: 0, identity: Hash128(0, 0), library: Hash128(0, 0), key: Hash128(0, 0), boot: Hash128(0, 0), file: [0; 2], root: 0, kept: 0, changed: 0, table: 0, near: 0, seed: 0 };

#[derive(Clone, Copy, Default)]
#[repr(C)]
struct Entry {
    target: u32,
    words: u32,
    at: u64,
    sum: u64,
}

pub struct Belongs {
    pub identity: Hash128,
    pub library: Hash128,
    pub key: Hash128,
}

fn boot_identity() -> Hash128 {
    crate::StableHasher::default().bytes(&boot()).finish()
}
fn sum_of(packed: &[u8], seed: u64, target: u32) -> u64 {
    hash_bytes_seeded(packed, seed ^ (target as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15))
}
fn slice_bytes<T: Copy>(x: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), size_of_val(x)) }
}
fn header_sum(h: &Header, table: &[u8]) -> u64 {
    hash_bytes_seeded(table, hash_bytes_seeded(bytes_of(&Header { sum: 0, ..*h }), h.seed))
}

fn block_at(zone: Zone, block: usize) -> *mut Block {
    (zone.start() + block * BLOCK) as *mut Block
}

fn within_library(start: usize, len: usize) -> usize {
    len.min((Zone::Library.start() + Zone::Library.used()).next_multiple_of(PAGE) - start)
}
fn library_part(block: usize) -> &'static [u8] {
    let start = Zone::Library.start() + block * BLOCK;
    memory(start, BLOCK.min(Zone::Library.start() + Zone::Library.used() - start))
}

struct Layout {
    kept: usize,
    changed: Vec<usize>,
}
impl Layout {
    fn count(&self) -> usize {
        self.kept + self.changed.len()
    }
    fn address(&self, target: usize) -> usize {
        match target.checked_sub(self.kept) {
            None => block_at(Zone::Kept, target) as usize,
            Some(i) => block_at(Zone::Library, self.changed[i]) as usize,
        }
    }
    fn target(&self, at: usize) -> Option<usize> {
        let block = |z: Zone| at.wrapping_sub(z.start()) / BLOCK;
        let changed = || self.changed.binary_search(&block(Zone::Library)).ok().map(|i| self.kept + i);
        Some(block(Zone::Kept)).filter(|b| *b < self.kept).or_else(changed)
    }
    fn regions(&self) -> Vec<(usize, usize)> {
        let of_library = self.changed.chunk_by(|a, b| a + 1 == *b).map(|run| (block_at(Zone::Library, run[0]) as usize, run.len() * BLOCK));
        std::iter::once((Zone::Kept.start(), self.kept * BLOCK)).chain(of_library).collect()
    }
}

pub struct Written {
    near_at: u64,
    layout: Layout,
}

pub fn write_state(file: &File, belongs: &Belongs, root: usize) -> Result<Written> {
    assert!(Zone::of(root as *const u8) == Zone::Kept, "the state is outside the image");
    within(Zone::System, || {
        let original = ORIGINAL.get().ok_or(Error::other("std was not read from an image"))?;
        let kept = Zone::Kept.used().div_ceil(BLOCK);
        if free_space(file)? < (kept * BLOCK) as u64 + SPACE_LEFT_FREE {
            return Err(Error::other("the disk is almost full"));
        }
        let mut changed: Vec<usize> = original.changed_pages(Zone::Library.start(), Zone::Library.used() / PAGE)?.iter().map(|p| *p as usize * PAGE / BLOCK).collect();
        changed.dedup();
        let seed = nonce().0;
        let (next, end) = (AtomicUsize::new(0), AtomicU64::new(PAGE as u64));
        let count = kept + changed.len();
        let write = || -> Result<Vec<Entry>> {
            let (mut packer, mut packed, mut entries, mut padded) = (Packer::default(), vec![], vec![], Box::new([0; WORDS]));
            loop {
                let first = next.fetch_add(BLOCKS_PER_TURN, Ordering::Relaxed);
                if first >= count {
                    return Ok(entries);
                }
                packed.clear();
                let new = entries.len();
                for target in first..count.min(first + BLOCKS_PER_TURN) {
                    let block = match target.checked_sub(kept) {
                        None => unsafe { &*block_at(Zone::Kept, target) },
                        Some(i) => {
                            let from = library_part(changed[i]);
                            padded.fill(0);
                            unsafe { padded.as_mut_ptr().cast::<u8>().copy_from_nonoverlapping(from.as_ptr(), from.len()) };
                            &padded
                        }
                    };
                    let start = packed.len();
                    packer.pack(block, &mut packed);
                    let words = &packed[start..];
                    entries.push(Entry { target: target as u32, words: words.len() as u32, at: start as u64, sum: sum_of(slice_bytes(words), seed, target as u32) });
                }
                let at = end.fetch_add(packed.len() as u64 * 4, Ordering::Relaxed);
                file.write_all_at(slice_bytes(&packed), at)?;
                entries[new..].iter_mut().for_each(|e| e.at = at / 4 + e.at);
            }
        };
        let writers = (std::thread::available_parallelism().map_or(1, |n| n.get()) / 2).clamp(1, MOST_WRITERS);
        let parts = std::thread::scope(|s| {
            let others: Vec<_> = (1..writers).map(|_| s.spawn(write)).collect();
            let mine = write();
            others.into_iter().map(|o| o.join().unwrap_or_else(|_| Err(Error::other("a writer failed")))).chain([mine]).collect::<Result<Vec<_>>>()
        })?;
        let mut entries = parts.concat();
        entries.sort_unstable_by_key(|e| e.target);
        let table = end.into_inner().next_multiple_of(8);
        let targets: Vec<u64> = changed.iter().map(|b| *b as u64).collect();
        let list = [slice_bytes(&entries), slice_bytes(&targets)].concat();
        let near = table + list.len() as u64;
        file.write_all_at(&list, table)?;
        file.set_len(near + (EDITS * count.div_ceil(8)) as u64)?;
        let m = file.metadata()?;
        let mut header = Header { magic: MAGIC, sum: 0, identity: belongs.identity, library: belongs.library, key: belongs.key, boot: boot_identity(), file: [m.dev(), m.ino()], root, kept, changed: changed.len(), table: table as usize, near: near as usize, seed };
        header.sum = header_sum(&header, &list);
        file.write_all_at(bytes_of(&header), 0)?;
        Ok(Written { near_at: near, layout: Layout { kept, changed } })
    })
}

struct Seen {
    layout: Layout,
    blocks: Vec<AtomicBool>,
}
static SEEN: AtomicPtr<Seen> = AtomicPtr::new(null_mut());

pub(crate) fn on_forbidden(at: usize) -> bool {
    let Some(seen) = (unsafe { SEEN.load(Ordering::Acquire).as_ref() }) else { return false };
    let Some(target) = seen.layout.target(at) else { return false };
    seen.blocks[target].store(true, Ordering::Relaxed);
    let start = seen.layout.address(target);
    allow(start, if target < seen.layout.kept { BLOCK } else { within_library(start, BLOCK) })
}

impl Written {
    pub fn note_what_is_near(self, file: &File, edits: [impl FnOnce(); EDITS]) {
        let count = self.layout.count();
        let regions: Vec<(usize, usize)> = within(Zone::System, || self.layout.regions().iter().enumerate().map(|(i, r)| (r.0, if i == 0 { r.1 } else { within_library(r.0, r.1) })).collect());
        let seen: &'static Seen = within(Zone::System, || Box::leak(Box::new(Seen { layout: self.layout, blocks: (0..count).map(|_| AtomicBool::new(false)).collect() })));
        SEEN.store(std::ptr::from_ref(seen).cast_mut(), Ordering::Release);
        if watch(&regions) {
            IS_LOADED.store(true, Ordering::Relaxed);
            switch(Zone::Scratch);
            for (i, edit) in edits.into_iter().enumerate() {
                let child = if i + 1 < EDITS { crate::par::fork() } else { 0 };
                if child != 0 {
                    continue;
                }
                edit();
                let mut near = vec![0u8; count.div_ceil(8)];
                seen.blocks.iter().enumerate().filter(|(_, s)| s.load(Ordering::Relaxed)).for_each(|(b, _)| near[b / 8] |= 1 << (b % 8));
                let _ = file.write_all_at(&near, self.near_at + (i * near.len()) as u64);
                if i + 1 < EDITS {
                    unsafe { _exit(0) };
                }
            }
        }
    }
}

pub struct Restart {
    program: CString,
    args: Vec<*const c_char>,
    environment: Vec<*const c_char>,
}
unsafe impl Sync for Restart {}

unsafe extern "C" {
    fn execve(program: *const c_char, args: *const *const c_char, environment: *const *const c_char) -> i32;
    fn _exit(status: i32) -> !;
}

impl Restart {
    pub fn new(program: &Path, args: impl Iterator<Item = OsString>, environment: impl Iterator<Item = (OsString, OsString)>) -> Option<Restart> {
        let list = |all: &mut dyn Iterator<Item = Vec<u8>>| -> Option<Vec<*const c_char>> {
            let mut out: Vec<*const c_char> = all.map(|x| CString::new(x).ok().map(|x| x.into_raw().cast_const())).collect::<Option<_>>()?;
            out.push(null_mut());
            Some(out)
        };
        let args = list(&mut args.map(OsString::into_vec))?;
        let environment = list(&mut environment.map(|(name, value)| [&name.into_vec()[..], b"=", &value.into_vec()].concat()))?;
        Some(Restart { program: CString::new(program.as_os_str().to_owned().into_vec()).ok()?, args, environment })
    }
    pub fn now(&self) -> ! {
        unsafe {
            execve(self.program.as_ptr(), self.args.as_ptr(), self.environment.as_ptr());
            _exit(101)
        }
    }
}

const COLD: u8 = 0;
const BUSY: u8 = 1;
const READY: u8 = 2;

struct Loaded {
    file: Mapping,
    table: usize,
    layout: Layout,
    seed: u64,
    ready: Vec<AtomicU8>,
    near_items: Vec<u8>,
    faults: Option<Faults>,
    restart: Restart,
}

static LOADED: AtomicPtr<Loaded> = AtomicPtr::new(null_mut());

const BUFFERS: usize = 64;
struct Buffer {
    taken: AtomicBool,
    block: UnsafeCell<Block>,
}
unsafe impl Sync for Buffer {}
static BUFFER: [Buffer; BUFFERS] = [const { Buffer { taken: AtomicBool::new(false), block: UnsafeCell::new([0; WORDS]) } }; BUFFERS];

fn with_buffer(run: impl FnOnce(&mut Block)) {
    let free = |b: &&Buffer| b.taken.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok();
    let buffer = loop {
        match BUFFER.iter().find(free) {
            Some(b) => break b,
            None => std::hint::spin_loop(),
        }
    };
    run(unsafe { &mut *buffer.block.get() });
    buffer.taken.store(false, Ordering::Release);
}

impl Loaded {
    fn unpack(&self, target: usize, into: &mut Block) {
        let e = unsafe { *self.file.as_ptr().add(self.table).cast::<Entry>().add(target) };
        let packed = self.file.get(e.at as usize * 4..(e.at as usize + e.words as usize) * 4).filter(|p| sum_of(p, self.seed, target as u32) == e.sum);
        let packed = packed.map(|p| unsafe { std::slice::from_raw_parts(p.as_ptr().cast::<u32>(), p.len() / 4) });
        if !packed.is_some_and(|p| unpack(p, into)) {
            self.restart.now();
        }
    }
    fn claim(&self, block: usize) -> bool {
        self.ready[block].compare_exchange(COLD, BUSY, Ordering::Acquire, Ordering::Acquire).is_ok()
    }
    fn install(&self, first: usize, blocks: &[Block]) {
        let done = self.faults.as_ref().is_some_and(|f| f.fill(self.layout.address(first) as *mut u8, slice_bytes(blocks)));
        if !done {
            self.restart.now();
        }
        self.ready[first..first + blocks.len()].iter().for_each(|r| r.store(READY, Ordering::Release));
    }
    fn fill(&self, block: usize) {
        if self.claim(block) {
            return with_buffer(|b| {
                self.unpack(block, b);
                self.install(block, std::slice::from_ref(b));
            });
        }
        while self.ready[block].load(Ordering::Acquire) != READY {
            std::hint::spin_loop();
        }
    }
    fn fill_near(&self, near: &[u8]) {
        let is_near = |b: usize| near[b / 8] >> (b % 8) & 1 != 0;
        let count = self.layout.count();
        let firsts: Vec<usize> = (0..count).step_by(NEIGHBORS).filter(|b| (*b..count.min(b + NEIGHBORS)).any(is_near)).collect();
        par_for(firsts.len(), 4, |i| {
            let mut buffer: Box<[Block; NEIGHBORS]> = unsafe { Box::new_zeroed().assume_init() };
            let blocks: Vec<usize> = (firsts[i]..count.min(firsts[i] + NEIGHBORS)).filter(|b| is_near(*b) && self.claim(*b)).collect();
            for run in blocks.chunk_by(|a, b| self.layout.address(*a) + BLOCK == self.layout.address(*b)) {
                run.iter().zip(buffer.iter_mut()).for_each(|(b, into)| self.unpack(*b, into));
                self.install(run[0], &buffer[..run.len()]);
            }
        });
    }
}

pub(crate) fn on_fault(at: usize) -> bool {
    let Some(loaded) = (unsafe { LOADED.load(Ordering::Acquire).as_ref() }) else { return false };
    let file = loaded.file.as_ptr() as usize;
    if (file..file + loaded.file.len()).contains(&at) {
        loaded.restart.now();
    }
    let target = loaded.layout.target(at);
    if let Some(target) = target {
        loaded.fill(target);
    }
    target.is_some()
}

pub fn expect_other_items() {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() }.filter(|l| l.faults.is_some()) {
        loaded.fill_near(&loaded.near_items);
    }
}

pub fn start_over_if_loaded() {
    if let Some(loaded) = unsafe { LOADED.load(Ordering::Acquire).as_ref() } {
        loaded.restart.now();
    }
}

pub fn load_state(file: &File, belongs: &Belongs, lazily: bool, restart: Restart) -> Result<usize> {
    let h: Header = read(file, 0, NO_HEADER)?;
    let m = file.metadata()?;
    let same = h.magic == MAGIC && h.identity == belongs.identity && h.library == belongs.library && h.key == belongs.key && h.file == [m.dev(), m.ino()];
    if !same || h.boot != boot_identity() {
        return Err(Error::other("the state belongs to another build"));
    }
    let count = h.kept.saturating_add(h.changed);
    let list = count.saturating_mul(size_of::<Entry>()).saturating_add(h.changed.saturating_mul(8));
    if h.kept > ZONE / BLOCK || h.table.saturating_add(list) != h.near || h.near.saturating_add(EDITS.saturating_mul(count.div_ceil(8))) as u64 != m.len() || !h.table.is_multiple_of(8) {
        return Err(Error::other("the state is damaged"));
    }
    let mapping = Mapping::lazy(file, m.len() as usize)?;
    if header_sum(&h, &mapping[h.table..h.near]) != h.sum {
        return Err(Error::other("the state is damaged"));
    }
    let changed: Vec<usize> = mapping[h.near - h.changed * 8..h.near].as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b) as usize).collect();
    let library_blocks = Zone::Library.used().div_ceil(BLOCK);
    if !changed.is_sorted_by(|a, b| a < b) || changed.last().is_some_and(|b| *b >= library_blocks) {
        return Err(Error::other("the state is damaged"));
    }
    let (near, near_items) = mapping[h.near..].split_at(count.div_ceil(8));
    let (near, near_items) = (near.to_vec(), near_items.to_vec());
    let len = h.kept * BLOCK;
    Zone::Kept.end().store(Zone::Kept.start(), Ordering::SeqCst);
    map(Zone::Kept.start(), len.next_multiple_of(HUGE_PAGE), None)?;
    map(Zone::Scratch.start(), ZONE, None)?;
    let layout = Layout { kept: h.kept, changed };
    let regions = layout.regions();
    for (start, len) in &regions[1..] {
        if map_over(*start, *len).is_err() {
            restart.now();
        }
    }
    let faults = if lazily { Faults::within(&regions) } else { None };
    let is_lazy = faults.is_some();
    let count = layout.count();
    let loaded: &Loaded = Box::leak(Box::new(Loaded { file: mapping, table: h.table, layout, seed: h.seed, ready: (0..if is_lazy { count } else { 0 }).map(|_| AtomicU8::new(COLD)).collect(), near_items, faults, restart }));
    LOADED.store(std::ptr::from_ref(loaded).cast_mut(), Ordering::Release);
    if is_lazy {
        loaded.fill_near(&near);
    } else {
        prefer_huge_pages(Zone::Kept.start(), len);
        par_for(count, 16, |target| loaded.unpack(target, unsafe { &mut *(loaded.layout.address(target) as *mut Block) }));
    }
    prefer_huge_pages(Zone::Scratch.start() + HUGE_PAGE, ZONE - HUGE_PAGE);
    Zone::Scratch.end().store(Zone::Scratch.start() + PAGE, Ordering::SeqCst);
    IS_LOADED.store(true, Ordering::Relaxed);
    switch(Zone::Scratch);
    Ok(h.root)
}
