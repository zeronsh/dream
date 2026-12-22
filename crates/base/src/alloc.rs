use crate::image;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;

pub struct ThreadHeap;

const STEP: usize = 16;
const FINE: usize = 512;
const FINE_CLASSES: usize = FINE / STEP;
const LARGEST: usize = 64 << 10;
const CLASSES: usize = FINE_CLASSES + 4 * 7;
const FIRST_CHUNK: usize = 128 << 10;
const LAST_CHUNK: usize = 4 << 20;

pub(crate) struct Heap {
    free: [*mut u8; CLASSES],
    at: *mut u8,
    left: usize,
    chunk: usize,
}

impl Heap {
    const EMPTY: Heap = Heap { free: [null_mut(); CLASSES], at: null_mut(), left: 0, chunk: FIRST_CHUNK };
}

thread_local!(static HEAP: UnsafeCell<Heap> = const { UnsafeCell::new(Heap::EMPTY) });

pub(crate) fn enter_heap(heap: Heap) -> Heap {
    HEAP.with(|h| unsafe { std::mem::replace(&mut *h.get(), heap) })
}
pub(crate) fn leave_heap() -> Heap {
    enter_heap(Heap::EMPTY)
}

#[inline]
unsafe fn alloc_large(l: Layout) -> *mut u8 {
    if image::is_recording() { image::alloc(l) } else { unsafe { System.alloc(l) } }
}

#[inline]
fn class(size: usize) -> usize {
    if size <= FINE {
        return size.saturating_sub(1) / STEP;
    }
    let top = (size - 1).ilog2() as usize;
    let quarter = (size - 1) >> (top - 2) & 3;
    FINE_CLASSES + (top - 9) * 4 + quarter
}
#[inline]
fn class_size(class: usize) -> usize {
    if class < FINE_CLASSES {
        return (class + 1) * STEP;
    }
    let k = class - FINE_CLASSES;
    (5 + (k & 3)) << (7 + k / 4)
}
#[inline]
fn small(l: Layout) -> bool {
    l.size() <= LARGEST && l.align() <= STEP
}

impl Heap {
    #[cold]
    unsafe fn refill(&mut self, size: usize) -> *mut u8 {
        let bytes = if image::is_recording() { FIRST_CHUNK } else { self.chunk.max(size) };
        let p = unsafe { alloc_large(Layout::from_size_align_unchecked(bytes, STEP)) };
        if p.is_null() {
            return p;
        }
        self.chunk = (self.chunk * 2).min(LAST_CHUNK);
        self.at = unsafe { p.add(size) };
        self.left = bytes - size;
        p
    }
}

unsafe impl GlobalAlloc for ThreadHeap {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !small(l) {
            return unsafe { alloc_large(l) };
        }
        HEAP.with(|h| unsafe {
            let h = &mut *h.get();
            let c = class(l.size());
            let p = h.free[c];
            if !p.is_null() {
                h.free[c] = *(p as *mut *mut u8);
                return p;
            }
            let size = class_size(c);
            if h.left < size {
                return h.refill(size);
            }
            let p = h.at;
            h.at = p.add(size);
            h.left -= size;
            p
        })
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if !small(l) {
            if !image::contains(p) {
                unsafe { System.dealloc(p, l) };
            }
            return;
        }
        HEAP.with(|h| unsafe {
            let h = &mut *h.get();
            let c = class(l.size());
            *(p as *mut *mut u8) = h.free[c];
            h.free[c] = p;
        })
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if !small(l) {
            return if image::is_recording() { image::alloc(l) } else { unsafe { System.alloc_zeroed(l) } };
        }
        let p = unsafe { self.alloc(l) };
        if !p.is_null() {
            unsafe { p.write_bytes(0, l.size()) };
        }
        p
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let new = unsafe { Layout::from_size_align_unchecked(size, l.align()) };
        match (small(l), small(new)) {
            (false, false) if !image::contains(p) && !image::is_recording() => return unsafe { System.realloc(p, l, size) },
            (true, true) if class(l.size()) == class(size) => return p,
            _ => {}
        }
        let q = unsafe { self.alloc(new) };
        if !q.is_null() {
            unsafe {
                q.copy_from_nonoverlapping(p, l.size().min(size));
                self.dealloc(p, l);
            }
        }
        q
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classes_are_tight() {
        for size in 1..=LARGEST {
            let c = class(size);
            assert!(c < CLASSES && class_size(c) >= size, "{size}");
            assert!(c == 0 || class_size(c - 1) < size, "{size}");
        }
    }

    #[test]
    fn blocks_do_not_overlap_and_keep_their_contents() {
        let mut live: Vec<(*mut u8, Layout, u8)> = vec![];
        let mut x = 1u64;
        for round in 0..20_000u32 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let size = 1 + (x >> 33) as usize % if round % 50 == 0 { 100_000 } else { 700 };
            let l = Layout::from_size_align(size, 1 << (x >> 60 & 7)).unwrap();
            let tag = round as u8;
            unsafe {
                if x >> 20 & 1 == 0 && !live.is_empty() {
                    let (p, l, t) = live.swap_remove((x >> 40) as usize % live.len());
                    assert!((0..l.size()).all(|k| *p.add(k) == t));
                    let q = ThreadHeap.realloc(p, l, size);
                    assert!((0..l.size().min(size)).all(|k| *q.add(k) == t));
                    ThreadHeap.dealloc(q, Layout::from_size_align(size, l.align()).unwrap());
                } else {
                    let p = ThreadHeap.alloc_zeroed(l);
                    assert!(p as usize % l.align() == 0 && (0..size).all(|k| *p.add(k) == 0));
                    p.write_bytes(tag, size);
                    live.push((p, l, tag));
                }
            }
        }
        for (p, l, t) in live {
            unsafe {
                assert!((0..l.size()).all(|k| *p.add(k) == t));
                ThreadHeap.dealloc(p, l);
            }
        }
    }
}
