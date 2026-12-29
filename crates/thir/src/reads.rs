use crate::program::DefId;
use std::cell::RefCell;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Read(pub u32);
pub type Reads = Box<[Read]>;

const PLACE: u32 = 1 << 31;
const SUMMARY: u32 = 1 << 30;
const AROUND: u32 = 1 << 29;
const NOTE: u32 = 1 << 28;
const CLOSURES: u32 = SUMMARY | AROUND;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    Body(DefId),
    Summary(DefId),
    Around(DefId),
    Note(u32),
    Line(u32),
}
impl Read {
    pub fn body(d: DefId) -> Read {
        debug_assert!(d.0 < NOTE);
        Read(d.0)
    }
    pub fn around(d: DefId) -> Read {
        debug_assert!(d.0 < AROUND);
        Read(AROUND | d.0)
    }
    pub fn note(number: u32) -> Read {
        debug_assert!(number < NOTE);
        Read(NOTE | number)
    }
    pub fn summary(d: DefId) -> Read {
        debug_assert!(d.0 < NOTE);
        Read(SUMMARY | d.0)
    }
    pub fn closures(d: DefId) -> Read {
        debug_assert!(d.0 < NOTE);
        Read(CLOSURES | d.0)
    }
    pub fn is_of_closures(self) -> bool {
        self.0 & (PLACE | CLOSURES | NOTE) == CLOSURES
    }
    pub fn tests() -> Read {
        Read(SUMMARY | (SUMMARY - 1))
    }
    pub fn line(at: u32) -> Read {
        debug_assert!(at < PLACE);
        Read(PLACE | at)
    }
    pub fn what(self) -> What {
        match self.0 {
            n if n & PLACE != 0 => What::Line(n & !PLACE),
            n if self.is_of_closures() => What::Summary(DefId(n & !CLOSURES)),
            n if n & SUMMARY != 0 => What::Summary(DefId(n & !SUMMARY)),
            n if n & AROUND != 0 => What::Around(DefId(n & !AROUND)),
            n if n & NOTE != 0 => What::Note(n & !NOTE),
            n => What::Body(DefId(n)),
        }
    }
}

#[derive(Default)]
struct Recorder {
    reads: Vec<Read>,
    mark: usize,
}

thread_local! {
    static RECORDER: RefCell<Recorder> = const { RefCell::new(Recorder { reads: vec![], mark: 0 }) };
}

pub fn note(read: Read) {
    RECORDER.with_borrow_mut(|r| {
        if r.reads[r.mark..].last() != Some(&read) {
            r.reads.push(read)
        }
    });
}

#[inline]
pub fn replay(reads: &[Read]) {
    if !reads.is_empty() {
        RECORDER.with_borrow_mut(|r| r.reads.extend_from_slice(reads));
    }
}

pub fn tracked<T>(f: impl FnOnce() -> T) -> (T, Reads) {
    let outer = RECORDER.with_borrow_mut(|r| std::mem::replace(&mut r.mark, r.reads.len()));
    let out = f();
    let reads = RECORDER.with_borrow_mut(|r| {
        let mark = std::mem::replace(&mut r.mark, outer);
        let r = &mut r.reads;
        if r.len() == mark {
            return Reads::default();
        }
        r[mark..].sort_unstable();
        let mut kept = mark + 1;
        for i in mark + 1..r.len() {
            if r[kept - 1] != r[i] {
                r[kept] = r[i];
                kept += 1;
            }
        }
        r.truncate(kept);
        r[mark..].into()
    });
    (out, reads)
}

pub fn separately<T>(f: impl FnOnce() -> T) -> (T, Reads) {
    let outer = RECORDER.take();
    let out = tracked(f);
    RECORDER.with_borrow_mut(|r| {
        if outer.reads.is_empty() { r.reads.clear() } else { *r = outer }
    });
    out
}

pub fn of_others<T>(d: DefId, f: impl FnOnce() -> T) -> (T, Reads) {
    let (out, reads) = separately(f);
    let is_its_own = |r: &Read| [Read::body(d), Read::summary(d), Read::closures(d)].contains(r);
    let reads = if reads.iter().any(is_its_own) { reads.iter().copied().filter(|r| !is_its_own(r)).collect() } else { reads };
    (out, reads)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inner_reads_belong_to_the_outer_computation_too() {
        let body = |n| Read::body(DefId(n));
        let ((inner, cached), outer) = separately(|| {
            note(body(3));
            let (_, inner) = tracked(|| [2, 1, 2].map(|n| note(body(n))));
            let (_, cached) = separately(|| note(Read::line(9)));
            replay(&cached);
            (inner, cached)
        });
        assert_eq!(*inner, [body(1), body(2)]);
        assert_eq!(*cached, [Read::line(9)]);
        assert_eq!(*outer, [body(1), body(2), body(3), Read::line(9)]);
        assert!(separately(|| ()).1.is_empty());
        let (inner, _) = separately(|| {
            note(body(4));
            tracked(|| note(body(4))).1
        });
        assert_eq!(*inner, [body(4)]);
        assert_eq!([body(7), Read::summary(DefId(7)), Read::closures(DefId(7)), Read::line(7), Read::note(7)].map(Read::what), [What::Body(DefId(7)), What::Summary(DefId(7)), What::Summary(DefId(7)), What::Line(7), What::Note(7)]);
    }
}
