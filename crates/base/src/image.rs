use crate::Hash128;
use crate::alloc::enter_zone;
use std::alloc::Layout;
use std::fs::File;
use std::hash::BuildHasher;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::Path;
use std::ptr::null_mut;
use std::sync::Mutex;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

const PAGE: usize = 4096;
const ROOTS: usize = 8;
const MAGIC: u64 = u64::from_le_bytes(*b"dreamimg");

pub const ZONE_BITS: u32 = 36;
const ZONE: usize = 1 << ZONE_BITS;
const FIRST: usize = 0x400_0000_0000 >> ZONE_BITS;
const ZONES: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Zone {
    System = 0,
    Library = 1,
    Kept = 2,
    Scratch = 3,
}
impl Zone {
    #[inline]
    pub fn of(p: *const u8) -> Zone {
        match (p as usize >> ZONE_BITS).wrapping_sub(FIRST) {
            0 => Zone::Library,
            1 => Zone::Kept,
            2 => Zone::Scratch,
            _ => Zone::System,
        }
    }
    fn start(self) -> usize {
        debug_assert!(self != Zone::System);
        (FIRST + self as usize - 1) << ZONE_BITS
    }
    fn end(self) -> &'static AtomicUsize {
        &ENDS[self as usize - 1]
    }
    pub fn used(self) -> usize {
        self.end().load(Ordering::Relaxed).saturating_sub(self.start())
    }
}

static ENDS: [AtomicUsize; ZONES] = [const { AtomicUsize::new(0) }; ZONES];
static CURRENT: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C" {
    fn mmap(at: *mut u8, len: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn munmap(at: *mut u8, len: usize) -> i32;
    fn madvise(at: *mut u8, len: usize, advice: i32) -> i32;
}
const READ_WRITE: i32 = 3;
const PRIVATE: i32 = 0x2;
const ANONYMOUS: i32 = 0x20;
const NORESERVE: i32 = 0x4000;
const FIXED: i32 = 0x10;
const FIXED_NOREPLACE: i32 = 0x10_0000;
const HUGE_PAGES: i32 = 14;
const HUGE_PAGE: usize = 2 << 20;

fn map(at: usize, len: usize, file: Option<(&File, u64)>) -> Result<()> {
    let flags = PRIVATE | FIXED_NOREPLACE | if file.is_some() { 0 } else { ANONYMOUS | NORESERVE };
    let (file, offset) = file.map_or((-1, 0), |(f, offset)| (f.as_raw_fd(), offset as i64));
    let got = unsafe { mmap(at as *mut u8, len, READ_WRITE, flags, file, offset) };
    if got as usize == at {
        return Ok(());
    }
    if got as isize != -1 {
        unsafe { munmap(got, len) };
    }
    Err(Error::other("the address of the image is taken"))
}

#[inline]
pub fn current() -> Zone {
    match CURRENT.load(Ordering::Relaxed) {
        1 => Zone::Library,
        2 => Zone::Kept,
        3 => Zone::Scratch,
        _ => Zone::System,
    }
}
fn switch(to: Zone) -> Zone {
    let before = current();
    CURRENT.store(to as usize, Ordering::SeqCst);
    enter_zone(to);
    before
}

pub fn within<T>(zone: Zone, run: impl FnOnce() -> T) -> T {
    if current() == Zone::System {
        return run();
    }
    let before = switch(zone);
    let result = run();
    switch(before);
    result
}

pub(crate) fn alloc(zone: Zone, l: Layout) -> *mut u8 {
    let end = zone.end();
    let mut at = end.load(Ordering::Relaxed);
    loop {
        let start = at.next_multiple_of(l.align());
        let next = start + l.size();
        if next > zone.start() + ZONE {
            return null_mut();
        }
        match end.compare_exchange_weak(at, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return start as *mut u8,
            Err(now) => at = now,
        }
    }
}
pub(crate) fn extend(p: *mut u8, old: usize, new: usize) -> bool {
    let zone = Zone::of(p);
    let end = p as usize + old;
    p as usize + new <= zone.start() + ZONE && zone.end().compare_exchange(end, p as usize + new, Ordering::Relaxed, Ordering::Relaxed).is_ok()
}

const SIZE_CLASSES: usize = 4 * ZONE_BITS as usize;
struct Spare([[*mut u8; SIZE_CLASSES]; ZONES]);
unsafe impl Send for Spare {}
static SPARE: Mutex<Spare> = Mutex::new(Spare([[null_mut(); SIZE_CLASSES]; ZONES]));

pub(crate) fn large_class(size: usize) -> (usize, usize) {
    let top = (size - 1).ilog2() as usize;
    let quarter = (size - 1) >> (top - 2) & 3;
    (top * 4 + quarter, (5 + quarter) << (top - 2))
}
pub(crate) fn alloc_large(zone: Zone, l: Layout) -> (*mut u8, bool) {
    let (class, size) = large_class(l.size());
    if l.align() <= PAGE {
        let mut spare = SPARE.lock().unwrap_or_else(|e| e.into_inner());
        let slot = &mut spare.0[zone as usize - 1][class];
        let p = *slot;
        if !p.is_null() && p as usize % l.align() == 0 {
            *slot = unsafe { *(p as *mut *mut u8) };
            return (p, false);
        }
    }
    (alloc(zone, unsafe { Layout::from_size_align_unchecked(size, l.align().max(64)) }), true)
}
pub(crate) fn free_large(p: *mut u8, size: usize) {
    let zone = Zone::of(p);
    if zone == Zone::Library {
        return;
    }
    let mut spare = SPARE.lock().unwrap_or_else(|e| e.into_inner());
    let slot = &mut spare.0[zone as usize - 1][large_class(size).0];
    unsafe { *(p as *mut *mut u8) = *slot };
    *slot = p;
}

pub struct Root<T> {
    at: AtomicPtr<T>,
    make: fn() -> T,
}
impl<T> Root<T> {
    pub const fn new(make: fn() -> T) -> Root<T> {
        Root { at: AtomicPtr::new(null_mut()), make }
    }
    #[inline]
    pub fn get(&'static self) -> &'static T {
        let p = self.at.load(Ordering::Acquire);
        if p.is_null() { self.first() } else { unsafe { &*p } }
    }
    #[cold]
    fn first(&'static self) -> &'static T {
        let fresh = Box::into_raw(Box::new((self.make)()));
        let kept = match self.at.compare_exchange(null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => fresh,
            Err(earlier) => earlier,
        };
        unsafe { &*kept }
    }
}
pub trait Saved: Sync {
    fn address(&self) -> usize;
    fn restore(&self, address: usize);
}
impl<T: Sync> Saved for Root<T> {
    fn address(&self) -> usize {
        self.at.load(Ordering::Acquire) as usize
    }
    fn restore(&self, address: usize) {
        self.at.store(address as *mut T, Ordering::Release);
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Header {
    magic: u64,
    identity: Hash128,
    made: Hash128,
    len: usize,
    roots: [usize; ROOTS],
}
const NO_HEADER: Header = Header { magic: 0, identity: Hash128(0, 0), made: Hash128(0, 0), len: 0, roots: [0; ROOTS] };

fn bytes_of<T: Copy>(x: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts((x as *const T).cast(), size_of::<T>()) }
}
fn read<T: Copy>(file: &File, at: u64, mut into: T) -> Result<T> {
    let bytes = unsafe { std::slice::from_raw_parts_mut((&raw mut into).cast::<u8>(), size_of::<T>()) };
    file.read_exact_at(bytes, at)?;
    Ok(into)
}
fn memory(at: usize, len: usize) -> &'static [u8] {
    unsafe { std::slice::from_raw_parts(at as *const u8, len) }
}

fn nonce() -> Hash128 {
    let random = || std::hash::RandomState::new().hash_one(std::process::id());
    Hash128(random(), random())
}

pub fn record<T>(roots: &[&dyn Saved], make: impl FnOnce() -> T) -> (T, Option<Recording>) {
    if roots.iter().any(|r| r.address() != 0) || map(Zone::Library.start(), ZONE, None).is_err() {
        return (make(), None);
    }
    Zone::Library.end().store(Zone::Library.start() + PAGE, Ordering::SeqCst);
    let before = switch(Zone::Library);
    let made = make();
    switch(before);
    (made, Some(Recording { end: Zone::Library.end().load(Ordering::SeqCst) }))
}

pub struct Recording {
    end: usize,
}
impl Recording {
    pub fn save(&self, path: &Path, identity: Hash128, roots: &[&dyn Saved], first: usize) -> Result<()> {
        let len = (self.end - Zone::Library.start()).next_multiple_of(PAGE);
        let mut header = Header { magic: MAGIC, identity, made: nonce(), len, ..NO_HEADER };
        header.roots[0] = first;
        for (slot, root) in header.roots[1..].iter_mut().zip(roots) {
            *slot = root.address();
        }
        assert!(roots.len() < ROOTS && header.roots[..=roots.len()].iter().all(|r| Zone::of(*r as *const u8) == Zone::Library), "a root is outside the image");
        let written = path.with_added_extension(std::process::id().to_string());
        let publish = || {
            let directory = File::open(path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))?;
            directory.lock()?;
            if header_of(path, identity).is_ok() { std::fs::remove_file(&written) } else { std::fs::rename(&written, path) }
        };
        let result = self.write(&written, &header, len).and_then(|()| publish());
        if result.is_err() {
            let _ = std::fs::remove_file(&written);
        }
        result
    }
    fn write(&self, path: &Path, header: &Header, len: usize) -> Result<()> {
        let file = File::create(path)?;
        file.set_len(len as u64)?;
        file.write_all_at(bytes_of(header), 0)?;
        write_filled(&file, Zone::Library.start(), 1..len / PAGE, |page| page * PAGE)
    }
}

fn write_filled(file: &File, start: usize, pages: std::ops::Range<usize>, offset: impl Fn(usize) -> usize) -> Result<()> {
    let is_blank = |page: usize| memory(start + page * PAGE, PAGE).as_chunks::<8>().0.iter().all(|w| *w == [0; 8]);
    let mut page = pages.start;
    while page < pages.end {
        let first = page;
        while page < pages.end && !is_blank(page) {
            page += 1;
        }
        if page > first {
            file.write_all_at(memory(start + first * PAGE, (page - first) * PAGE), offset(first) as u64)?;
        }
        page += 1;
    }
    Ok(())
}

fn header_of(path: &Path, identity: Hash128) -> Result<(File, Header)> {
    let file = File::open(path)?;
    let header: Header = read(&file, 0, NO_HEADER)?;
    if header.magic != MAGIC || header.identity != identity || file.metadata()?.len() != header.len as u64 {
        return Err(Error::other("made by another compiler"));
    }
    Ok((file, header))
}

pub fn load(path: &Path, identity: Hash128, roots: &[&dyn Saved]) -> Result<Loaded> {
    if roots.iter().any(|r| r.address() != 0) {
        return Err(Error::other("this process has names of its own already"));
    }
    let (file, header) = header_of(path, identity)?;
    map(Zone::Library.start(), header.len, Some((&file, 0)))?;
    Zone::Library.end().store(Zone::Library.start() + header.len, Ordering::SeqCst);
    for (root, address) in roots.iter().zip(&header.roots[1..]) {
        root.restore(*address);
    }
    Ok(Loaded { first: header.roots[0], made: header.made })
}

pub struct Loaded {
    pub first: usize,
    pub made: Hash128,
}

pub fn begin() -> bool {
    if current() != Zone::System {
        return false;
    }
    for zone in [Zone::Kept, Zone::Scratch] {
        if map(zone.start(), ZONE, None).is_err() {
            return false;
        }
        unsafe { madvise((zone.start() + HUGE_PAGE) as *mut u8, ZONE - HUGE_PAGE, HUGE_PAGES) };
        zone.end().store(zone.start() + PAGE, Ordering::SeqCst);
    }
    switch(Zone::Kept);
    true
}

const STATE_MAGIC: u64 = u64::from_le_bytes(*b"dreamsta");
const STATE_HEADER: usize = PAGE;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C)]
struct StateHeader {
    magic: u64,
    identity: Hash128,
    library: Hash128,
    key: Hash128,
    boot: Hash128,
    file: [u64; 2],
    root: usize,
    kept: usize,
    changed: usize,
}
const NO_STATE: StateHeader = StateHeader { magic: 0, identity: Hash128(0, 0), library: Hash128(0, 0), key: Hash128(0, 0), boot: Hash128(0, 0), file: [0; 2], root: 0, kept: 0, changed: 0 };

pub struct Belongs {
    pub identity: Hash128,
    pub library: Hash128,
    pub key: Hash128,
}

fn boot() -> Hash128 {
    let id = std::fs::read("/proc/sys/kernel/random/boot_id").unwrap_or_default();
    crate::StableHasher::default().bytes(&id).finish()
}

fn changed_pages_of_library() -> Result<Vec<u64>> {
    const PRESENT: u64 = 1 << 63;
    const SWAPPED: u64 = 1 << 62;
    const OF_FILE: u64 = 1 << 61;
    let pages = Zone::Library.used() / PAGE;
    let mut entries = vec![0u64; pages];
    let raw = unsafe { std::slice::from_raw_parts_mut(entries.as_mut_ptr().cast::<u8>(), pages * 8) };
    File::open("/proc/self/pagemap")?.read_exact_at(raw, (Zone::Library.start() / PAGE * 8) as u64)?;
    Ok((0..pages as u64).filter(|p| entries[*p as usize] & (PRESENT | SWAPPED) != 0 && entries[*p as usize] & OF_FILE == 0).collect())
}

const NEAR: u64 = 16;

fn runs(pages: &[u64]) -> Vec<[u64; 2]> {
    let mut runs: Vec<[u64; 2]> = vec![];
    for &p in pages {
        match runs.last_mut() {
            Some(r) if p <= r[1] + NEAR => r[1] = p + 1,
            _ => runs.push([p, p + 1]),
        }
    }
    runs
}

pub fn write_state(file: &File, belongs: &Belongs, root: usize) -> Result<()> {
    assert!(Zone::of(root as *const u8) == Zone::Kept, "the state is outside the image");
    let changed = runs(&changed_pages_of_library()?);
    let pages: u64 = changed.iter().map(|r| r[1] - r[0]).sum();
    let kept = Zone::Kept.used().next_multiple_of(PAGE);
    let list = (changed.len() * 16).next_multiple_of(PAGE);
    let raw = unsafe { std::slice::from_raw_parts(changed.as_ptr().cast::<u8>(), changed.len() * 16) };
    file.set_len((STATE_HEADER + kept + list) as u64 + pages * PAGE as u64)?;
    write_filled(file, Zone::Kept.start(), 1..kept / PAGE, |page| STATE_HEADER + page * PAGE)?;
    file.write_all_at(raw, (STATE_HEADER + kept) as u64)?;
    let mut at = (STATE_HEADER + kept + list) as u64;
    for [first, end] in &changed {
        let bytes = memory(Zone::Library.start() + *first as usize * PAGE, (end - first) as usize * PAGE);
        file.write_all_at(bytes, at)?;
        at += bytes.len() as u64;
    }
    let m = file.metadata()?;
    let header = StateHeader { magic: STATE_MAGIC, identity: belongs.identity, library: belongs.library, key: belongs.key, boot: boot(), file: [m.dev(), m.ino()], root, kept, changed: changed.len() };
    file.write_all_at(bytes_of(&header), 0)
}

pub fn is_untouched() -> bool {
    Zone::Kept.end().load(Ordering::Relaxed) == 0
}

pub fn load_state(file: &File, belongs: &Belongs) -> Result<usize> {
    let h: StateHeader = read(file, 0, NO_STATE)?;
    let m = file.metadata()?;
    let list = (h.changed * 16).next_multiple_of(PAGE);
    let same = h.magic == STATE_MAGIC && h.identity == belongs.identity && h.library == belongs.library && h.key == belongs.key && h.file == [m.dev(), m.ino()];
    let start = (STATE_HEADER + h.kept + list) as u64;
    if !same || m.len() < start || h.boot != boot() {
        return Err(Error::other("the state belongs to another build"));
    }
    let mut changed = vec![[0u64; 2]; h.changed];
    file.read_exact_at(unsafe { std::slice::from_raw_parts_mut(changed.as_mut_ptr().cast::<u8>(), h.changed * 16) }, (STATE_HEADER + h.kept) as u64)?;
    let library = (Zone::Library.used() / PAGE) as u64;
    let in_order = changed.is_sorted_by(|a, b| a[1] < b[0]) && changed.iter().all(|r| r[0] < r[1] && r[1] <= library);
    if !in_order || m.len() != start + changed.iter().map(|r| r[1] - r[0]).sum::<u64>() * PAGE as u64 {
        return Err(Error::other("the state is damaged"));
    }
    Zone::Kept.end().store(Zone::Kept.start(), Ordering::SeqCst);
    map(Zone::Kept.start(), h.kept, Some((file, STATE_HEADER as u64)))?;
    map(Zone::Kept.start() + h.kept, ZONE - h.kept, None)?;
    let fresh = (Zone::Kept.start() + h.kept).next_multiple_of(HUGE_PAGE);
    unsafe { madvise(fresh as *mut u8, Zone::Kept.start() + ZONE - fresh, HUGE_PAGES) };
    map(Zone::Scratch.start(), ZONE, None)?;
    let mut offset = start;
    for [first, end] in changed {
        let (at, len) = (Zone::Library.start() + first as usize * PAGE, (end - first) as usize * PAGE);
        let got = unsafe { mmap(at as *mut u8, len, READ_WRITE, PRIVATE | FIXED, file.as_raw_fd(), offset as i64) };
        if got as usize != at {
            return Err(Error::last_os_error());
        }
        offset += len as u64;
    }
    Zone::Kept.end().store(fresh, Ordering::SeqCst);
    Zone::Scratch.end().store(Zone::Scratch.start() + PAGE, Ordering::SeqCst);
    switch(Zone::Kept);
    Ok(h.root)
}
