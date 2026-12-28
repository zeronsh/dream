use crate::ipo::graph::{Links, Outgoing, scan};
use dream_ir::compact::{pack, unpack};
use dream_base::par;
use dream_ir::{FuncId, Function};
use crate::likeness;
use std::borrow::Cow;
use std::sync::{Mutex, OnceLock};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Version(u32);
impl Version {
    pub const NONE: Version = Version(u32::MAX);
    pub fn is_some(self) -> bool {
        self != Version::NONE
    }
}

#[derive(Clone, Copy)]
struct Linked {
    start: u32,
    calls: u32,
    refs: u32,
}

#[derive(Clone, Default)]
struct Body {
    whole: OnceLock<Box<Function>>,
    packed: Box<[u8]>,
}

#[derive(Clone, Default)]
struct Settled {
    packed: Vec<u8>,
    ends: Vec<usize>,
    before: Vec<u32>,
    whole: Vec<OnceLock<Box<Function>>>,
}
impl Settled {
    fn part(&self, i: usize) -> &[u8] {
        &self.packed[if i == 0 { 0 } else { self.ends[i - 1] }..self.ends[i]]
    }
    fn packed(&self, i: usize) -> Cow<'_, [u8]> {
        match self.before[i] {
            NOTHING => Cow::Borrowed(self.part(i)),
            before => Cow::Owned(likeness::again(&self.packed(before as usize), self.part(i))),
        }
    }
}

#[derive(Clone, Default)]
pub struct Versions {
    settled: Settled,
    fresh: Vec<Body>,
    links: Vec<Linked>,
    targets: Vec<u32>,
    pub keep: bool,
}

pub type Packed = Option<Box<[u8]>>;
pub type Taken = (usize, Mutex<Option<Function>>);

const BYTES_OF_AN_INSTRUCTION: usize = 4;

impl Versions {
    pub fn new(keep: bool) -> Versions {
        Versions { keep, ..Versions::default() }
    }

    pub fn wake(&mut self) {
        self.settled.whole.resize_with(self.settled.ends.len(), OnceLock::new);
    }
    pub fn are_new(&self) -> bool {
        self.settled.ends.is_empty()
    }

    fn slot(&mut self, v: Version) -> &mut Body {
        &mut self.fresh[v.0 as usize - self.settled.ends.len()]
    }
    pub fn get(&self, v: Version) -> &Function {
        let i = v.0 as usize;
        match self.settled.whole.get(i) {
            Some(whole) => whole.get_or_init(|| Box::new(unpack(&self.settled.packed(i)))),
            None => {
                let body = &self.fresh[i - self.settled.whole.len()];
                body.whole.get_or_init(|| Box::new(unpack(&body.packed)))
            }
        }
    }
    pub fn size(&self, v: Version) -> usize {
        match (v.0 as usize).checked_sub(self.settled.ends.len()) {
            None => self.settled.part(v.0 as usize).len() / BYTES_OF_AN_INSTRUCTION,
            Some(i) => self.fresh[i].whole.get().map_or(self.fresh[i].packed.len() / BYTES_OF_AN_INSTRUCTION, |f| f.insts.len()),
        }
    }
    pub fn copy(&self, v: Version) -> Function {
        match self.settled.whole.get(v.0 as usize) {
            Some(whole) if whole.get().is_none() => unpack(&self.settled.packed(v.0 as usize)),
            _ => self.get(v).clone(),
        }
    }
    pub fn lend(&mut self, v: Version) -> Function {
        *self.slot(v).whole.take().expect("a version is lent once")
    }
    pub fn give_back(&mut self, v: Version, f: Function) {
        self.slot(v).whole = OnceLock::from(Box::new(f));
    }
    pub fn give_packed(&mut self, v: Version, packed: Box<[u8]>) {
        self.slot(v).packed = packed;
    }

    pub fn links(&self, v: Version) -> Links<'_> {
        if !v.is_some() {
            return Links::default();
        }
        let Linked { start, calls, refs } = self.links[v.0 as usize];
        let (calls, refs) = self.targets[start as usize..(start + calls + refs) as usize].split_at(calls as usize);
        Links { calls, refs }
    }

    pub fn add_all(&mut self, bodies: Vec<Option<Function>>) -> Vec<Version> {
        let links = par::par_map(bodies.len(), 16, |i| bodies[i].as_ref().map(scan));
        self.add_linked(bodies.into_iter().zip(links).map(|(f, links)| f.zip(links)))
    }

    pub fn add_linked(&mut self, bodies: impl Iterator<Item = Option<(Function, Outgoing)>>) -> Vec<Version> {
        let mut add = |(f, links): (Function, Outgoing)| {
            let version = Version(self.links.len() as u32);
            self.links.push(Linked { start: self.targets.len() as u32, calls: links.calls.len() as u32, refs: links.refs.len() as u32 });
            self.targets.extend(links.calls);
            self.targets.extend(links.refs);
            self.fresh.push(Body { whole: OnceLock::from(Box::new(f)), packed: Box::default() });
            version
        };
        bodies.map(|b| b.map_or(Version::NONE, &mut add)).collect()
    }

    pub fn change<T: Send>(&mut self, which: &[(FuncId, Version)], run: impl Fn(usize, FuncId, Function) -> T + Sync) -> Vec<T> {
        let taken = self.take(which);
        let done = par::par_map_heavy_first(which.len(), 4, |i| self.weight(&taken, which, i), |i| {
            let (f, packed) = self.taken(&taken, which, i);
            (run(i, which[i].0, f), packed)
        });
        self.give_all_packed(which, done)
    }
    pub fn take(&mut self, which: &[(FuncId, Version)]) -> Vec<Taken> {
        if !self.are_new() {
            return vec![];
        }
        let own = |(_, v): &(FuncId, Version)| {
            let f = self.lend(*v);
            (f.insts.len(), Mutex::new(Some(f)))
        };
        which.iter().map(own).collect()
    }
    pub fn weight(&self, taken: &[Taken], which: &[(FuncId, Version)], i: usize) -> usize {
        taken.get(i).map_or_else(|| self.size(which[i].1), |t| t.0)
    }
    pub fn taken(&self, taken: &[Taken], which: &[(FuncId, Version)], i: usize) -> (Function, Packed) {
        let Some((_, f)) = taken.get(i) else { return (self.copy(which[i].1), None) };
        let f = f.lock().unwrap().take().expect("a body is worked on once");
        let packed = self.keep.then(|| pack(&f));
        (f, packed)
    }
    pub fn give_all_packed<T>(&mut self, which: &[(FuncId, Version)], done: Vec<(T, Packed)>) -> Vec<T> {
        let mut give = |((made, packed), (_, v)): ((T, Packed), &(FuncId, Version))| {
            packed.into_iter().for_each(|p| self.give_packed(*v, p));
            made
        };
        done.into_iter().zip(which).map(&mut give).collect()
    }

    pub fn settle<'a>(&mut self, stages: impl Iterator<Item = &'a [Version]>) {
        const ROOM: usize = 1 << 14;
        fn with_room<T>(from: impl ExactSizeIterator<Item = T>, more: usize) -> Vec<T> {
            let mut to = Vec::with_capacity(from.len() + more);
            to.extend(from);
            to
        }
        let old = std::mem::take(self);
        self.keep = old.keep;
        self.settled.before = before_each(old.fresh.len(), stages);
        let mut finder = likeness::Finder::default();
        let packed: Vec<Cow<[u8]>> = old.fresh.iter().map(|body| match body.whole.get() {
            Some(f) if body.packed.is_empty() => Cow::Owned(pack(f).into_vec()),
            _ => Cow::Borrowed(&body.packed[..]),
        }).collect();
        for (i, body) in packed.iter().enumerate() {
            match self.settled.before[i] {
                NOTHING => self.settled.packed.extend_from_slice(body),
                before => finder.put(&packed[before as usize], body, &mut self.settled.packed),
            }
            self.settled.ends.push(self.settled.packed.len());
        }
        self.settled = self.settled.clone();
        self.links = with_room(old.links.iter().copied(), ROOM);
        self.targets = with_room(old.targets.iter().copied(), 8 * ROOM);
    }
}

const NOTHING: u32 = u32::MAX;

fn before_each<'a>(count: usize, stages: impl Iterator<Item = &'a [Version]>) -> Vec<u32> {
    let of_stage = |stage: &'a [Version]| stage.iter().enumerate().filter(|(_, v)| v.is_some()).map(|(f, v)| (f as u32, v.0));
    let mut all: Vec<(u32, u32)> = stages.flat_map(of_stage).collect();
    all.sort_unstable();
    all.dedup();
    let mut before = vec![NOTHING; count];
    for (a, b) in all.windows(2).map(|w| (w[0], w[1])).filter(|(a, b)| a.0 == b.0) {
        if before[b.1 as usize] == NOTHING {
            before[b.1 as usize] = a.1;
        }
    }
    before
}
