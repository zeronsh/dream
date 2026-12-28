use crate::Hash128;
use crate::alloc::enter_zone;
use crate::lock::Lock;
use crate::system::{self, COMMITS, MAPPED_IN, Facts, Original, PAGE, Positioned, fill, free_space, prefer_huge_pages};
use std::alloc::Layout;
use std::fs::File;
use std::hash::BuildHasher;
use std::io::{Error, ErrorKind, Result};
use std::path::{Path, PathBuf};
use std::ptr::null_mut;
use std::sync::OnceLock;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};

const ROOTS: usize = 8;
const SPACE_NEEDED: u64 = 256 << 20;
const MAGIC: u64 = u64::from_le_bytes(*b"dreamimg");

pub const ZONE_BITS: u32 = 36;
pub(crate) const ZONE: usize = 1 << ZONE_BITS;
const FIRST: usize = 0x400_0000_0000 >> ZONE_BITS;
const ZONES: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Zone {
    System = 0,
    Library = 1,
    Kept = 2,
    Scratch = 3,
    Making = 4,
    Aside = 5,
}
impl Zone {
    #[inline]
    pub fn of(p: *const u8) -> Zone {
        match (p as usize >> ZONE_BITS).wrapping_sub(FIRST) {
            0 => Zone::Library,
            1 => Zone::Kept,
            2 => Zone::Scratch,
            3 => Zone::Making,
            4 => Zone::Aside,
            _ => Zone::System,
        }
    }
    pub fn start(self) -> usize {
        debug_assert!(self != Zone::System);
        (FIRST + self as usize - 1) << ZONE_BITS
    }
    pub(crate) fn end(self) -> &'static AtomicUsize {
        &ENDS[self as usize - 1]
    }
    pub(crate) fn is_open(self) -> bool {
        self.end().load(Ordering::Relaxed) != 0
    }
    pub fn used(self) -> usize {
        self.end().load(Ordering::Relaxed).saturating_sub(self.start())
    }
}

#[cfg(target_os = "freebsd")]
pub(crate) fn zones_are_free() -> bool {
    let (start, len) = (Zone::Library.start() - ZONE, (ZONES + 1) * ZONE);
    let is_free = system::map(start, len, None).is_ok();
    if is_free {
        unsafe { system::unmap_shared(start as *const u8, len) };
    }
    is_free
}

static ENDS: [AtomicUsize; ZONES] = [const { AtomicUsize::new(0) }; ZONES];
pub(crate) static IS_LOADED: AtomicBool = AtomicBool::new(false);
pub fn is_loaded() -> bool {
    IS_LOADED.load(Ordering::Relaxed)
}
static IS_SETTLING: AtomicBool = AtomicBool::new(false);
static COMMITTED: [AtomicUsize; ZONES] = [const { AtomicUsize::new(0) }; ZONES];
static CURRENT: AtomicUsize = AtomicUsize::new(0);
pub(crate) static ORIGINAL: OnceLock<Original> = OnceLock::new();

pub(crate) const HUGE_PAGE: usize = 2 << 20;
const COMMITTED_AT_ONCE: usize = 16 << 20;

pub(crate) fn reserve(zone: Zone, len: usize) -> Result<()> {
    system::map(zone.start(), len, None)?;
    COMMITTED[zone as usize - 1].store(zone.start(), Ordering::Relaxed);
    Ok(())
}
#[inline]
pub(crate) fn commit(zone: Zone, end: usize) -> bool {
    !COMMITS || end <= COMMITTED[zone as usize - 1].load(Ordering::Acquire) || commit_more(zone, end)
}
#[cold]
fn commit_more(zone: Zone, end: usize) -> bool {
    static ONE_AT_A_TIME: Lock<()> = Lock::new(());
    let _held = ONE_AT_A_TIME.lock();
    let committed = &COMMITTED[zone as usize - 1];
    let now = committed.load(Ordering::Relaxed);
    if end <= now {
        return true;
    }
    let next = end.next_multiple_of(COMMITTED_AT_ONCE).min(zone.start() + ZONE);
    let is_done = system::commit(now, next - now);
    if is_done {
        committed.store(next, Ordering::Release);
    }
    is_done
}

#[inline]
pub fn current() -> Zone {
    match CURRENT.load(Ordering::Relaxed) {
        1 => Zone::Library,
        2 => Zone::Kept,
        3 => Zone::Scratch,
        4 => Zone::Making,
        _ => Zone::System,
    }
}
pub(crate) fn switch(to: Zone) -> Zone {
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
            Ok(_) if commit(zone, next) => return start as *mut u8,
            Ok(_) => return null_mut(),
            Err(now) => at = now,
        }
    }
}
pub(crate) fn extend(p: *mut u8, old: usize, new: usize) -> bool {
    let zone = Zone::of(p);
    if !SPARE.lock().lists[zone as usize - 1][large_class(new).0].is_null() {
        return false;
    }
    let end = p as usize + old;
    p as usize + new <= zone.start() + ZONE && zone.end().compare_exchange(end, p as usize + new, Ordering::Relaxed, Ordering::Relaxed).is_ok() && commit(zone, p as usize + new)
}

const SIZE_CLASSES: usize = 4 * ZONE_BITS as usize;
struct Spare {
    lists: [[*mut u8; SIZE_CLASSES]; ZONES],
    open: [(*mut u8, usize); ZONES],
}
unsafe impl Send for Spare {}
static SPARE: Lock<Spare> = Lock::new(Spare { lists: [[null_mut(); SIZE_CLASSES]; ZONES], open: [(null_mut(), 0); ZONES] });

pub(crate) fn hold_spare<T>(run: impl FnOnce() -> T) -> T {
    let _held = SPARE.lock();
    crate::alloc::hold_known(run)
}

pub(crate) fn wipe_spare(zone: Zone) {
    let mut spare = SPARE.lock();
    for (class, list) in spare.lists[zone as usize - 1].iter_mut().enumerate() {
        unsafe { crate::alloc::wipe_list(list, large_size(class)) };
    }
    let (start, left) = std::mem::replace(&mut spare.open[zone as usize - 1], (null_mut(), 0));
    if left > 0 {
        unsafe { start.write_bytes(0, left) };
    }
}

pub(crate) fn alloc_chunk(zone: Zone, wanted: usize) -> (*mut u8, usize) {
    let mut spare = SPARE.lock();
    let Spare { lists, open } = &mut *spare;
    let (at, left) = &mut open[zone as usize - 1];
    if *left == 0 {
        let first = large_class(wanted).0;
        let Some((class, list)) = lists[zone as usize - 1].iter_mut().enumerate().skip(first).find(|(_, l)| !l.is_null()) else {
            drop(spare);
            let fresh = alloc(zone, unsafe { Layout::from_size_align_unchecked(wanted, 16) });
            if !fresh.is_null() {
                fill(fresh as usize, wanted);
            }
            return (fresh, wanted);
        };
        (*at, *left) = (*list, large_size(class));
        *list = unsafe { *(*list as *mut *mut u8) };
    }
    let (start, size) = (*at, if *left < 2 * wanted { *left } else { wanted });
    (*at, *left) = (unsafe { start.add(size) }, *left - size);
    drop(spare);
    unsafe { start.write_bytes(0, size) };
    (start, size)
}

fn large_size(class: usize) -> usize {
    if class < 8 { 0 } else { (5 + (class & 3)) << (class / 4 - 2) }
}
pub(crate) fn large_class(size: usize) -> (usize, usize) {
    let top = (size - 1).ilog2() as usize;
    let quarter = (size - 1) >> (top - 2) & 3;
    (top * 4 + quarter, large_size(top * 4 + quarter))
}
pub(crate) fn alloc_large(zone: Zone, l: Layout) -> (*mut u8, bool) {
    let (class, size) = large_class(l.size());
    if l.align() <= PAGE {
        let mut spare = SPARE.lock();
        let slot = &mut spare.lists[zone as usize - 1][class];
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
    if zone == Zone::Library && !IS_SETTLING.load(Ordering::Relaxed) || zone == Zone::Kept && IS_LOADED.load(Ordering::Relaxed) {
        return;
    }
    let mut spare = SPARE.lock();
    let slot = &mut spare.lists[zone as usize - 1][large_class(size).0];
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
impl<T: Clone> Root<T> {
    pub fn settle(&'static self) {
        let settled = Box::new(self.get().clone());
        self.at.store(Box::into_raw(settled), Ordering::Release);
    }
}
pub fn lasting_room(l: Layout) -> *mut u8 {
    let p = if current() == Zone::Making { alloc(Zone::Library, l) } else { unsafe { std::alloc::alloc(l) } };
    if p.is_null() {
        std::alloc::handle_alloc_error(l);
    }
    p
}
pub fn lasting<T: Copy>(all: &[T]) -> &'static [T] {
    if all.is_empty() {
        return &[];
    }
    let to = lasting_room(Layout::for_value(all)).cast::<T>();
    unsafe {
        to.copy_from_nonoverlapping(all.as_ptr(), all.len());
        std::slice::from_raw_parts(to, all.len())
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
    written: u64,
    roots: [usize; ROOTS],
}
const NO_HEADER: Header = Header { magic: 0, identity: Hash128(0, 0), made: Hash128(0, 0), len: 0, written: 0, roots: [0; ROOTS] };

pub(crate) fn bytes_of<T: Copy>(x: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts((x as *const T).cast(), size_of::<T>()) }
}
pub(crate) fn read<T: Copy>(file: &File, at: u64, mut into: T) -> Result<T> {
    let bytes = unsafe { std::slice::from_raw_parts_mut((&raw mut into).cast::<u8>(), size_of::<T>()) };
    file.read_exact_at(bytes, at)?;
    Ok(into)
}
pub(crate) fn memory(at: usize, len: usize) -> &'static [u8] {
    unsafe { std::slice::from_raw_parts(at as *const u8, len) }
}

pub(crate) fn nonce() -> Hash128 {
    let random = || std::hash::RandomState::new().hash_one(std::process::id());
    Hash128(random(), random())
}

pub fn record<T, E>(roots: &[&dyn Saved], make: impl FnOnce() -> std::result::Result<T, E>, settle: impl FnOnce(T) -> T) -> (std::result::Result<T, E>, Option<Recording>) {
    let is_new = roots.iter().all(|r| r.address() == 0);
    if !is_new || [Zone::Library, Zone::Making].iter().any(|z| reserve(*z, ZONE).is_err()) {
        return (make(), None);
    }
    [Zone::Library, Zone::Making].iter().for_each(|z| z.end().store(z.start() + PAGE, Ordering::SeqCst));
    let before = switch(Zone::Making);
    let made = make().map(|made| {
        switch(Zone::Library);
        IS_SETTLING.store(true, Ordering::Relaxed);
        let settled = settle(made);
        crate::alloc::wipe_own(Zone::Library);
        IS_SETTLING.store(false, Ordering::Relaxed);
        settled
    });
    switch(before);
    let recording = made.is_ok().then(|| Recording { end: Zone::Library.end().load(Ordering::SeqCst) });
    (made, recording)
}

const MOST_TRIES: u64 = 3;

#[derive(Clone, Copy)]
#[repr(C)]
struct Note {
    magic: u64,
    tries: u64,
}
impl Note {
    const MAGIC: u64 = u64::from_le_bytes(*b"dreamtry");
    fn tries(file: &File) -> u64 {
        read(file, 0, Note { magic: 0, tries: 0 }).ok().filter(|n| n.magic == Note::MAGIC).map_or(0, |n| n.tries)
    }
    fn write(file: &File, tries: u64) -> Result<()> {
        file.write_all_at(bytes_of(&Note { magic: Note::MAGIC, tries }), 0)?;
        file.set_len(size_of::<Note>() as u64)
    }
}

pub struct Reserved {
    file: File,
    path: PathBuf,
    new: PathBuf,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Waits {
    ForOthers,
    Never,
}
impl Reserved {
    pub fn place(path: &Path) -> PathBuf {
        path.with_added_extension("new")
    }
    pub fn of(path: &Path, waits: Waits) -> Result<Reserved> {
        let new = Reserved::place(path);
        loop {
            std::fs::create_dir_all(path.parent().unwrap_or(Path::new("")))?;
            let file = File::options().create(true).truncate(false).read(true).write(true).open(&new)?;
            match waits {
                Waits::ForOthers => file.lock()?,
                Waits::Never => file.try_lock()?,
            }
            let place = Reserved { file, path: path.to_owned(), new: new.clone() };
            if place.is_there() {
                Note::write(&place.file, Note::tries(&place.file) + 1)?;
                return match free_space(&place.file)? {
                    0..SPACE_NEEDED => {
                        place.fails();
                        Err(Error::other("the disk is almost full"))
                    }
                    _ => Ok(place),
                };
            }
        }
    }
    pub fn given(path: &Path, file: File) -> Option<Reserved> {
        Some(Reserved { file, path: path.to_owned(), new: Reserved::place(path) }).filter(|r| r.file.try_lock().is_ok() && r.is_there())
    }
    pub fn hand_over(self) -> File {
        self.file
    }
    fn is_there(&self) -> bool {
        Facts::of(&self.new).is_ok_and(|f| Facts::of_file(&self.file).is_ok_and(|own| (own.device, own.inode) == (f.device, f.inode)))
    }
    pub fn has_failed(path: &Path) -> Option<SystemTime> {
        let file = File::open(Reserved::place(path)).ok()?;
        file.metadata().and_then(|m| m.modified()).ok().filter(|_| Note::tries(&file) >= MOST_TRIES)
    }
    pub fn fails(&self) {
        let _ = Note::write(&self.file, MOST_TRIES);
    }
    pub fn give_up(self) {
        let _ = std::fs::remove_file(&self.new);
    }
}

pub struct Recording {
    end: usize,
}
impl Recording {
    pub fn save(&self, to: Reserved, identity: Hash128, roots: &[&dyn Saved], first: usize) -> Result<()> {
        let len = (self.end - Zone::Library.start()).next_multiple_of(MAPPED_IN);
        assert!(commit(Zone::Library, Zone::Library.start() + len), "the last page of the image is there");
        let mut header = Header { magic: MAGIC, identity, made: nonce(), len, ..NO_HEADER };
        header.roots[0] = first;
        for (slot, root) in header.roots[1..].iter_mut().zip(roots) {
            *slot = root.address();
        }
        assert!(roots.len() < ROOTS && header.roots[..=roots.len()].iter().all(|r| Zone::of(*r as *const u8) == Zone::Library), "a root is outside the image");
        let since = |t: SystemTime| t.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
        header.written = since(SystemTime::now()) & !1;
        let written = self.write(&to.file, &header, len).and_then(|()| std::fs::rename(&to.new, &to.path));
        if written.is_err() {
            to.fails();
        }
        written
    }
    fn write(&self, file: &File, header: &Header, len: usize) -> Result<()> {
        file.set_len(len as u64)?;
        write_filled(file, Zone::Library.start(), 1..len / PAGE, |page| page * PAGE)?;
        file.write_all_at(bytes_of(header), 0)?;
        file.set_modified(UNIX_EPOCH + Duration::from_secs(header.written))?;
        file.sync_all()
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
    let facts = Facts::of_file(&file)?;
    if header.magic != MAGIC || header.identity != identity || (facts.size, facts.modified) != (header.len as u64, (header.written as i64, 0)) {
        return Err(Error::new(ErrorKind::InvalidData, "made by another compiler, or changed since"));
    }
    Ok((file, header))
}

pub fn fits(path: &Path, identity: Hash128) -> bool {
    header_of(path, identity).is_ok()
}

pub fn load(path: &Path, identity: Hash128, roots: &[&dyn Saved]) -> Result<Loaded> {
    if roots.iter().any(|r| r.address() != 0) {
        return Err(Error::other("this process has names of its own already"));
    }
    let (file, header) = header_of(path, identity)?;
    let original = Original::of(&file, header.len)?;
    system::map(Zone::Library.start(), header.len, Some(&file))?;
    let _ = ORIGINAL.set(original);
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
    for zone in [Zone::Kept, Zone::Scratch, Zone::Aside] {
        if reserve(zone, ZONE).is_err() {
            return false;
        }
        prefer_huge_pages(zone.start() + HUGE_PAGE, ZONE - HUGE_PAGE);
        zone.end().store(zone.start() + PAGE, Ordering::SeqCst);
    }
    switch(Zone::Kept);
    true
}

pub fn is_untouched() -> bool {
    !Zone::Kept.is_open()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_block_with_another_one_behind_it_opens_no_memory_when_it_should_grow() {
        const SMALL: usize = 1 << 20;
        const GROWN: usize = 3 * COMMITTED_AT_ONCE;
        let zone = Zone::Making;
        reserve(zone, ZONE).unwrap();
        zone.end().store(zone.start() + PAGE, Ordering::SeqCst);
        let committed = || COMMITTED[zone as usize - 1].load(Ordering::SeqCst);
        let [first, last] = [(); 2].map(|_| alloc(zone, Layout::from_size_align(SMALL, 64).unwrap()));
        let before = committed();
        assert!(!extend(first, SMALL, GROWN));
        assert_eq!(committed(), before);
        assert!(extend(last, SMALL, GROWN));
        unsafe { last.add(GROWN - 1).write_volatile(1) };
        assert_eq!(COMMITS, committed() > before);
    }
}
