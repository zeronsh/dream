use crate::Hash128;
use std::alloc::Layout;
use std::fs::File;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

const START: usize = 0x400_0000_0000;
const ROOM: usize = 4 << 30;
const PAGE: usize = 4096;
const ROOTS: usize = 8;
const MAGIC: u64 = u64::from_le_bytes(*b"dreamimg");

#[repr(C)]
struct Header {
    magic: u64,
    identity: Hash128,
    len: usize,
    roots: [usize; ROOTS],
}

unsafe extern "C" {
    fn mmap(at: *mut u8, len: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn munmap(at: *mut u8, len: usize) -> i32;
}
const READ_WRITE: i32 = 3;
const PRIVATE: i32 = 0x2;
const ANONYMOUS: i32 = 0x20;
const NORESERVE: i32 = 0x4000;
const FIXED_NOREPLACE: i32 = 0x10_0000;

static NEXT: AtomicUsize = AtomicUsize::new(0);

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

#[inline]
pub fn contains(p: *const u8) -> bool {
    (p as usize).wrapping_sub(START) < ROOM
}

#[inline]
pub(crate) fn is_recording() -> bool {
    NEXT.load(Ordering::Relaxed) != 0
}

pub(crate) fn alloc(l: Layout) -> *mut u8 {
    let mut at = NEXT.load(Ordering::Relaxed);
    loop {
        let start = at.next_multiple_of(l.align());
        let end = start + l.size();
        if end > START + ROOM {
            return null_mut();
        }
        match NEXT.compare_exchange_weak(at, end, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return start as *mut u8,
            Err(now) => at = now,
        }
    }
}

pub fn record<T>(roots: &[&dyn Saved], make: impl FnOnce() -> T) -> (T, Option<Recording>) {
    if roots.iter().any(|r| r.address() != 0) {
        return (make(), None);
    }
    let at = unsafe { mmap(START as *mut u8, ROOM, READ_WRITE, PRIVATE | ANONYMOUS | NORESERVE | FIXED_NOREPLACE, -1, 0) };
    if at as usize != START {
        if at as isize != -1 {
            unsafe { munmap(at, ROOM) };
        }
        return (make(), None);
    }
    let outside = crate::alloc::leave_heap();
    NEXT.store(START + PAGE, Ordering::SeqCst);
    let made = make();
    let end = NEXT.swap(0, Ordering::SeqCst);
    drop(crate::alloc::enter_heap(outside));
    (made, Some(Recording { end }))
}

pub struct Recording {
    end: usize,
}
impl Recording {
    pub fn save(&self, path: &Path, identity: Hash128, roots: &[&dyn Saved], first: usize) -> Result<()> {
        let len = (self.end - START).next_multiple_of(PAGE);
        let mut header = Header { magic: MAGIC, identity, len, roots: [0; ROOTS] };
        header.roots[0] = first;
        for (slot, root) in header.roots[1..].iter_mut().zip(roots) {
            *slot = root.address();
        }
        assert!(roots.len() < ROOTS && header.roots[..=roots.len()].iter().all(|r| contains(*r as *const u8)), "a root is outside the image");
        let written = path.with_added_extension(std::process::id().to_string());
        let result = self.write(&written, &header, len).and_then(|()| std::fs::rename(&written, path));
        if result.is_err() {
            let _ = std::fs::remove_file(&written);
        }
        result
    }
    fn write(&self, path: &Path, header: &Header, len: usize) -> Result<()> {
        let file = File::create(path)?;
        file.set_len(len as u64)?;
        let bytes = |at: usize, n: usize| unsafe { std::slice::from_raw_parts(at as *const u8, n) };
        let is_blank = |page: usize| bytes(START + page * PAGE, PAGE).as_chunks::<8>().0.iter().all(|w| *w == [0; 8]);
        file.write_all_at(bytes(header as *const Header as usize, size_of::<Header>()), 0)?;
        let mut page = 1;
        while page < len / PAGE {
            let first = page;
            while page < len / PAGE && !is_blank(page) {
                page += 1;
            }
            if page > first {
                file.write_all_at(bytes(START + first * PAGE, (page - first) * PAGE), (first * PAGE) as u64)?;
            }
            page += 1;
        }
        Ok(())
    }
}

pub fn load(path: &Path, identity: Hash128, roots: &[&dyn Saved]) -> Result<usize> {
    if roots.iter().any(|r| r.address() != 0) {
        return Err(Error::other("this process has names of its own already"));
    }
    let file = File::open(path)?;
    let mut start = [0u8; size_of::<Header>()];
    file.read_exact_at(&mut start, 0)?;
    let header: Header = unsafe { std::ptr::read_unaligned(start.as_ptr().cast()) };
    if header.magic != MAGIC || header.identity != identity || file.metadata()?.len() != header.len as u64 {
        return Err(Error::other("made by another compiler"));
    }
    let at = unsafe { mmap(START as *mut u8, header.len, READ_WRITE, PRIVATE | FIXED_NOREPLACE, file.as_raw_fd(), 0) };
    if at as usize != START {
        if at as isize != -1 {
            unsafe { munmap(at, header.len) };
        }
        return Err(Error::other("the address of the image is taken"));
    }
    for (root, address) in roots.iter().zip(&header.roots[1..]) {
        root.restore(*address);
    }
    Ok(header.roots[0])
}
