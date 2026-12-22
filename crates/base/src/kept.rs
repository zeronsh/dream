use crate::hash::hash_bytes_seeded;
use crate::image::{HUGE_PAGE, IS_LOADED, ORIGINAL, ZONE, Zone, bytes_of, map, memory, nonce, read, switch, within};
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

fn library_part(block: usize) -> &'static [u8] {
    let start = Zone::Library.start() + block * BLOCK;
    memory(start, BLOCK.min(Zone::Library.start() + Zone::Library.used() - start))
}

pub struct Written {
    near_at: u64,
    blocks: usize,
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
        file.set_len(near + kept.div_ceil(8) as u64)?;
        let m = file.metadata()?;
        let mut header = Header { magic: MAGIC, sum: 0, identity: belongs.identity, library: belongs.library, key: belongs.key, boot: boot_identity(), file: [m.dev(), m.ino()], root, kept, changed: changed.len(), table: table as usize, near: near as usize, seed };
        header.sum = header_sum(&header, &list);
        file.write_all_at(bytes_of(&header), 0)?;
        Ok(Written { near_at: near, blocks: kept })
    })
}

static SEEN: AtomicPtr<Vec<AtomicBool>> = AtomicPtr::new(null_mut());

pub(crate) fn on_forbidden(at: usize) -> bool {
    let block = at.wrapping_sub(Zone::Kept.start()) / BLOCK;
    let seen = unsafe { SEEN.load(Ordering::Acquire).as_ref() };
    let is_ours = seen.is_some_and(|s| s.get(block).inspect(|s| s.store(true, Ordering::Relaxed)).is_some());
    is_ours && allow(block_at(Zone::Kept, block) as usize, BLOCK)
}

impl Written {
    pub fn note_what_is_near(self, file: &File, run: impl FnOnce()) {
        let seen: &'static Vec<AtomicBool> = within(Zone::System, || Box::leak(Box::new((0..self.blocks).map(|_| AtomicBool::new(false)).collect())));
        SEEN.store((seen as *const Vec<AtomicBool>).cast_mut(), Ordering::Release);
        if watch(Zone::Kept.start(), self.blocks * BLOCK) {
            IS_LOADED.store(true, Ordering::Relaxed);
            switch(Zone::Scratch);
            run();
            let mut near = vec![0u8; self.blocks.div_ceil(8)];
            seen.iter().enumerate().filter(|(_, s)| s.load(Ordering::Relaxed)).for_each(|(b, _)| near[b / 8] |= 1 << (b % 8));
            let _ = file.write_all_at(&near, self.near_at);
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
    kept: usize,
    seed: u64,
    ready: Vec<AtomicU8>,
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
        let done = self.faults.as_ref().is_some_and(|f| f.fill(block_at(Zone::Kept, first).cast(), slice_bytes(blocks)));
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
        let firsts: Vec<usize> = (0..self.kept).step_by(NEIGHBORS).filter(|b| (*b..self.kept.min(b + NEIGHBORS)).any(is_near)).collect();
        par_for(firsts.len(), 4, |i| {
            let mut buffer: Box<[Block; NEIGHBORS]> = unsafe { Box::new_zeroed().assume_init() };
            let blocks: Vec<usize> = (firsts[i]..self.kept.min(firsts[i] + NEIGHBORS)).filter(|b| is_near(*b)).collect();
            for run in blocks.chunk_by(|a, b| a + 1 == *b) {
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
    let block = at.wrapping_sub(Zone::Kept.start()) / BLOCK;
    if block < loaded.kept {
        loaded.fill(block);
    }
    block < loaded.kept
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
    if h.kept > ZONE / BLOCK || h.table.saturating_add(list) != h.near || h.near.saturating_add(h.kept.div_ceil(8)) as u64 != m.len() || !h.table.is_multiple_of(8) {
        return Err(Error::other("the state is damaged"));
    }
    let mapping = Mapping::lazy(file, m.len() as usize)?;
    if header_sum(&h, &mapping[h.table..h.near]) != h.sum {
        return Err(Error::other("the state is damaged"));
    }
    let changed: Vec<usize> = mapping[h.near - h.changed * 8..h.near].as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b) as usize).collect();
    let library_blocks = Zone::Library.used().div_ceil(BLOCK);
    if changed.iter().any(|b| *b >= library_blocks) {
        return Err(Error::other("the state is damaged"));
    }
    let near = mapping[h.near..].to_vec();
    let len = h.kept * BLOCK;
    Zone::Kept.end().store(Zone::Kept.start(), Ordering::SeqCst);
    map(Zone::Kept.start(), len.next_multiple_of(HUGE_PAGE), None)?;
    map(Zone::Scratch.start(), ZONE, None)?;
    let faults = if lazily { Faults::within(Zone::Kept.start(), len) } else { None };
    let is_lazy = faults.is_some();
    let loaded: &Loaded = Box::leak(Box::new(Loaded { file: mapping, table: h.table, kept: h.kept, seed: h.seed, ready: (0..if is_lazy { h.kept } else { 0 }).map(|_| AtomicU8::new(COLD)).collect(), faults, restart }));
    LOADED.store(std::ptr::from_ref(loaded).cast_mut(), Ordering::Release);
    if !is_lazy {
        prefer_huge_pages(Zone::Kept.start(), len);
        par_for(h.kept, 16, |block| loaded.unpack(block, unsafe { &mut *block_at(Zone::Kept, block) }));
    }
    par_for(changed.len(), 4, |i| {
        let into = library_part(changed[i]);
        with_buffer(|b| {
            loaded.unpack(h.kept + i, b);
            unsafe { into.as_ptr().cast_mut().copy_from_nonoverlapping(b.as_ptr().cast(), into.len()) };
        });
    });
    if is_lazy {
        loaded.fill_near(&near);
    }
    prefer_huge_pages(Zone::Scratch.start() + HUGE_PAGE, ZONE - HUGE_PAGE);
    Zone::Scratch.end().store(Zone::Scratch.start() + PAGE, Ordering::SeqCst);
    IS_LOADED.store(true, Ordering::Relaxed);
    switch(Zone::Scratch);
    Ok(h.root)
}
