use crate::image::{self, Zone};
use crate::lock::Lock;
use crate::system;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, UnsafeCell};
use std::ptr::null_mut;
use std::sync::atomic::Ordering;

pub struct ThreadHeap;

const STEP: usize = 16;
const FINE: usize = 512;
const FINE_CLASSES: usize = FINE / STEP;
const LARGEST: usize = 64 << 10;
const CLASSES: usize = FINE_CLASSES + 4 * 7;
const FIRST_CHUNK: usize = 128 << 10;
const LAST_CHUNK: usize = 4 << 20;
const ZONE_CHUNK: usize = 256 << 10;

pub(crate) struct Heap {
    free: [*mut u8; CLASSES],
    at: *mut u8,
    left: usize,
    chunk: usize,
    zone: Zone,
}

impl Heap {
    const fn empty(zone: Zone) -> Heap {
        Heap { free: [null_mut(); CLASSES], at: null_mut(), left: 0, chunk: FIRST_CHUNK, zone }
    }
}

struct Heaps {
    now: Heap,
    others: [Heap; 6],
    held_in: Option<Zone>,
}
thread_local!(static HEAPS: UnsafeCell<Heaps> = const {
    UnsafeCell::new(Heaps { now: Heap::empty(Zone::System), others: [Heap::empty(Zone::System), Heap::empty(Zone::Library), Heap::empty(Zone::Kept), Heap::empty(Zone::Scratch), Heap::empty(Zone::Making), Heap::empty(Zone::Aside)], held_in: None })
});

#[inline(always)]
fn heaps() -> *mut Heaps {
    HEAPS.with(UnsafeCell::get)
}

pub(crate) fn enter_zone(zone: Zone) {
    HEAPS.with(|h| unsafe {
        let h = &mut *h.get();
        if h.now.zone != zone {
            let left = h.now.zone as usize;
            std::mem::swap(&mut h.now, &mut h.others[left]);
            std::mem::swap(&mut h.now, &mut h.others[zone as usize]);
        }
    })
}
pub(crate) fn follow() {
    enter_zone(zone_of_thread());
}
fn held_in() -> Option<Zone> {
    HEAPS.with(|h| unsafe { (*h.get()).held_in })
}
fn zone_of_thread() -> Zone {
    held_in().unwrap_or_else(image::current)
}
pub fn apart<T>(run: impl FnOnce() -> T) -> T {
    let change = |held_in: Option<Zone>| HEAPS.with(|h| unsafe { std::mem::replace(&mut (*h.get()).held_in, held_in) });
    let before = change(Some(if Zone::Aside.is_open() { Zone::Aside } else { Zone::System }));
    follow();
    let result = run();
    change(before);
    follow();
    result
}
pub fn start_afresh() {
    wipe_freed();
    HEAPS.with(|h| unsafe {
        let now = &mut (*h.get()).now;
        *now = Heap::empty(now.zone);
    })
}

pub fn with_room<T>(all: impl ExactSizeIterator<Item = T>) -> Vec<T> {
    let mut to = Vec::with_capacity(all.len() + all.len() / 16 + 64);
    to.extend(all);
    to
}

unsafe impl Send for Heap {}
static LEFT: Lock<Vec<Heap>> = Lock::new(vec![]);

pub fn on_a_heap_that_stays<T>(run: impl FnOnce() -> T) -> T {
    let change = |to: Option<Heap>| {
        HEAPS.with(|h| unsafe {
            let now = &mut (*h.get()).now;
            let to = to.filter(|t| t.zone == now.zone).unwrap_or(Heap::empty(now.zone));
            std::mem::replace(now, to)
        })
    };
    let left = LEFT.lock().pop();
    let own = change(left);
    let result = run();
    let used = change(Some(own));
    LEFT.lock().push(used);
    result
}

pub fn on_a_heap_used_again<T>(run: impl FnOnce() -> T) -> T {
    if image::current() == Zone::System { on_a_heap_that_stays(run) } else { run() }
}

struct Known(*mut Heaps);
unsafe impl Send for Known {}
static KNOWN: Lock<Vec<Known>> = Lock::new(vec![]);

pub(crate) fn stays_until_the_end() {
    HEAPS.with(|h| KNOWN.lock().push(Known(h.get())));
}

pub(crate) fn hold_known<T>(run: impl FnOnce() -> T) -> T {
    let _held = KNOWN.lock();
    run()
}

pub(crate) fn wipe_own(zone: Zone) {
    HEAPS.with(|h| {
        let heaps = unsafe { &mut *h.get() };
        std::iter::once(&mut heaps.now).chain(&mut heaps.others).filter(|h| h.zone == zone).for_each(wipe_heap);
    });
    image::wipe_spare(zone);
}
fn wipe_heap(heap: &mut Heap) {
    for (class, list) in heap.free.iter_mut().enumerate() {
        unsafe { wipe_list(list, class_size(class)) };
    }
}
pub fn wipe_freed() {
    for Known(heaps) in KNOWN.lock().iter() {
        let heaps = unsafe { &mut **heaps };
        std::iter::once(&mut heaps.now).chain(&mut heaps.others).filter(|h| h.zone == Zone::Kept).for_each(wipe_heap);
    }
    if let Some(mut left) = LEFT.try_lock() {
        left.iter_mut().filter(|h| h.zone == Zone::Kept).for_each(wipe_heap);
    }
    image::wipe_spare(Zone::Kept);
}
pub(crate) unsafe fn wipe_list(list: &mut *mut u8, size: usize) {
    while !list.is_null() {
        unsafe {
            let next = *(*list as *mut *mut u8);
            list.write_bytes(0, size);
            *list = next;
        }
    }
}

thread_local!(static IS_FOR_ZEROS: Cell<bool> = const { Cell::new(false) });

pub fn zeros(len: usize) -> Vec<u8> {
    IS_FOR_ZEROS.set(true);
    let all = vec![0; len];
    IS_FOR_ZEROS.set(false);
    all
}

#[inline]
unsafe fn alloc_large(zone: Zone, l: Layout) -> *mut u8 {
    if zone == Zone::System { unsafe { System.alloc(l) } } else { image::alloc_large(zone, l).0 }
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

#[cold]
unsafe fn refill(all: *mut Heaps, size: usize) -> *mut u8 {
    follow();
    let h = unsafe { &mut (*all).now };
    if h.left < size {
        let (p, bytes) = if h.zone == Zone::System {
            let bytes = h.chunk.max(size);
            (unsafe { System.alloc(Layout::from_size_align_unchecked(bytes, STEP)) }, bytes)
        } else {
            image::alloc_chunk(h.zone, ZONE_CHUNK)
        };
        if p.is_null() {
            return p;
        }
        h.chunk = (h.chunk * 2).min(LAST_CHUNK);
        h.at = p;
        h.left = bytes;
    }
    let p = h.at;
    h.at = unsafe { p.add(size) };
    h.left -= size;
    p
}

#[cold]
unsafe fn put_back_elsewhere(all: *mut Heaps, p: *mut u8, class: usize) {
    if Zone::of(p) == Zone::Kept && !image::IS_LOADED.load(Ordering::Relaxed) {
        let h = unsafe { &mut (*all).others[Zone::Kept as usize] };
        unsafe { *(p as *mut *mut u8) = h.free[class] };
        h.free[class] = p;
    }
}

#[inline(always)]
fn without_its_size(mut p: *mut u8) -> *mut u8 {
    unsafe { std::arch::asm!("/* {0} */", inout(reg) p, options(nostack, preserves_flags)) };
    p
}

unsafe impl GlobalAlloc for ThreadHeap {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !small(l) {
            return unsafe { alloc_large(zone_of_thread(), l) };
        }
        let all = heaps();
        unsafe {
            let h = &mut (*all).now;
            let c = class(l.size());
            let p = h.free[c];
            if !p.is_null() {
                h.free[c] = *(p as *mut *mut u8);
                return p;
            }
            let size = class_size(c);
            if h.left < size {
                return refill(all, size);
            }
            let p = h.at;
            h.at = p.add(size);
            h.left -= size;
            p
        }
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let p = without_its_size(p);
        if !small(l) {
            if Zone::of(p) == Zone::System {
                unsafe { system::give_back(p, l) };
            } else {
                image::free_large(p, l.size());
            }
            return;
        }
        let all = heaps();
        unsafe {
            let h = &mut (*all).now;
            let c = class(l.size());
            if Zone::of(p) != h.zone {
                return put_back_elsewhere(all, p, c);
            }
            *(p as *mut *mut u8) = h.free[c];
            h.free[c] = p;
        }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if !small(l) {
            if IS_FOR_ZEROS.get() {
                return unsafe { system::zeroed_when_touched(l) };
            }
            let zone = zone_of_thread();
            if zone == Zone::System {
                return unsafe { System.alloc_zeroed(l) };
            }
            let (p, fresh) = image::alloc_large(zone, l);
            if p.is_null() {
                return p;
            }
            if fresh {
                unsafe { [0, l.size() - 1].iter().for_each(|at| p.add(*at).write_volatile(0)) };
            } else {
                unsafe { p.write_bytes(0, l.size()) };
            }
            return p;
        }
        let p = unsafe { self.alloc(l) };
        if !p.is_null() {
            unsafe { p.write_bytes(0, l.size()) };
        }
        p
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let p = without_its_size(p);
        let new = unsafe { Layout::from_size_align_unchecked(size, l.align()) };
        match (small(l), small(new)) {
            (false, false) if Zone::of(p) == Zone::System => return unsafe { system::resize(p, l, size) },
            (false, false) if Zone::of(p) != Zone::Library => {
                let (now, wanted) = (image::large_class(l.size()).1, image::large_class(size).1);
                if now == wanted || now < wanted && image::extend(p, now, wanted) {
                    return p;
                }
            }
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

pub struct Transient {
    start: *mut u8,
    layout: Layout,
}
unsafe impl Send for Transient {}
impl Transient {
    pub fn zeroed(size: usize) -> Transient {
        let layout = Layout::from_size_align(size.max(1), STEP).expect("a buffer fits in memory");
        let start = unsafe { if small(layout) { ThreadHeap.alloc_zeroed(layout) } else { system::zeroed_when_touched(layout) } };
        if start.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Transient { start, layout }
    }
    pub fn start(&self) -> *mut u8 {
        self.start
    }
}
impl Drop for Transient {
    fn drop(&mut self) {
        unsafe { if small(self.layout) { ThreadHeap.dealloc(self.start, self.layout) } else { system::give_back(self.start, self.layout) } }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_large_buffer_is_zero_wherever_it_is_touched_first_and_keeps_what_is_written() {
        const PART: usize = 1 << 20;
        for size in [LARGEST + 1, PART, 3 * PART + 5000, 512 << 20] {
            let all = Transient::zeroed(size);
            let start = all.start() as usize;
            let places: Vec<usize> = [0, 4093, PART - 3, PART, 2 * PART - 5, 3 * PART - 1, size / 2 + 1, size - 8].into_iter().filter(|at| at + 8 <= size).collect();
            std::thread::scope(|s| {
                for turn in 0..4 {
                    let places = &places;
                    s.spawn(move || {
                        for i in 0..places.len() {
                            let at = (start + places[(i + turn * 2) % places.len()]) as *const u64;
                            assert_eq!(unsafe { at.read_unaligned() }, 0);
                        }
                    });
                }
            });
            for (i, at) in places.iter().enumerate() {
                unsafe { all.start().add(*at).cast::<u64>().write_unaligned(i as u64 + 1) };
            }
            let last = |i: usize| places.iter().skip(i + 1).all(|p| p.abs_diff(places[i]) >= 8);
            for (i, at) in places.iter().enumerate().filter(|p| last(p.0)) {
                assert_eq!(unsafe { all.start().add(*at).cast::<u64>().read_unaligned() }, i as u64 + 1, "{size} {at}");
            }
        }
        let many: Vec<Transient> = (0..700).map(|_| Transient::zeroed(PART)).collect();
        many.iter().enumerate().for_each(|(i, b)| unsafe { b.start().add(PART - 1).write(i as u8) });
        assert!(many.iter().enumerate().all(|(i, b)| unsafe { b.start().read() == 0 && b.start().add(PART - 1).read() == i as u8 }));
    }

    #[test]
    fn a_vector_of_zeros_is_grown_cut_and_given_back_like_any_other() {
        const PART: usize = 1 << 20;
        for size in [100, LARGEST + 1, PART, 3 * PART + 5000, 300 << 20] {
            let layout = Layout::array::<u8>(size).unwrap();
            for wanted in [50, LARGEST + 9, 2 * PART + 7, 5 * PART] {
                unsafe {
                    IS_FOR_ZEROS.set(true);
                    let start = ThreadHeap.alloc_zeroed(layout);
                    IS_FOR_ZEROS.set(false);
                    assert_eq!((start.read(), start.add(size - 1).read()), (0, 0));
                    start.write(7);
                    start.add(size.min(wanted) - 1).write(9);
                    let moved = ThreadHeap.realloc(start, layout, wanted);
                    assert_eq!((moved.read(), moved.add(size.min(wanted) - 1).read()), (7, 9), "{size} {wanted}");
                    ThreadHeap.dealloc(moved, Layout::array::<u8>(wanted).unwrap());
                }
            }
        }
        assert!(zeros(3 * PART).iter().all(|b| *b == 0));
    }

    #[test]
    fn threads_that_follow_each_other_take_the_same_heap() {
        const BLOCKS: usize = 1000;
        let layout = Layout::from_size_align(1000, STEP).unwrap();
        let work = move || {
            let all: Vec<usize> = (0..BLOCKS).map(|_| unsafe { ThreadHeap.alloc(layout) } as usize).collect();
            all.iter().for_each(|p| unsafe { ThreadHeap.dealloc(*p as *mut u8, layout) });
            all
        };
        let turns = 50;
        let seen: std::collections::HashSet<usize> = (0..turns).flat_map(|_| std::thread::spawn(move || on_a_heap_used_again(work)).join().unwrap()).collect();
        assert!(seen.len() < turns * BLOCKS / 4, "{turns} threads of {BLOCKS} blocks took {} places", seen.len());
    }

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
