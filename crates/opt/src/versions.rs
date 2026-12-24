use crate::ipo::graph::{Links, scan};
use dream_ir::compact::{pack, unpack};
use dream_base::par;
use dream_ir::{FuncId, Function};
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
    whole: Vec<OnceLock<Box<Function>>>,
}
impl Settled {
    fn packed(&self, i: usize) -> &[u8] {
        &self.packed[if i == 0 { 0 } else { self.ends[i - 1] }..self.ends[i]]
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
            Some(whole) => whole.get_or_init(|| Box::new(unpack(self.settled.packed(i)))),
            None => {
                let body = &self.fresh[i - self.settled.whole.len()];
                body.whole.get_or_init(|| Box::new(unpack(&body.packed)))
            }
        }
    }
    pub fn copy(&self, v: Version) -> Function {
        match self.settled.whole.get(v.0 as usize) {
            Some(whole) if whole.get().is_none() => unpack(self.settled.packed(v.0 as usize)),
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
        let mut out = Vec::with_capacity(bodies.len());
        for (f, links) in bodies.into_iter().zip(links) {
            let Some(links) = links else {
                out.push(Version::NONE);
                continue;
            };
            out.push(Version(self.links.len() as u32));
            self.links.push(Linked { start: self.targets.len() as u32, calls: links.calls.len() as u32, refs: links.refs.len() as u32 });
            self.targets.extend(links.calls);
            self.targets.extend(links.refs);
            self.fresh.push(Body { whole: f.map_or_else(OnceLock::new, |f| OnceLock::from(Box::new(f))), packed: Box::default() });
        }
        out
    }

    pub fn change(&mut self, which: &[(FuncId, Version)], run: impl Fn(usize, FuncId, Function) -> Function + Sync) -> Vec<Function> {
        if !self.are_new() {
            return par::par_map(which.len(), 4, |i| run(i, which[i].0, self.copy(which[i].1)));
        }
        let taken: Vec<Mutex<Option<Function>>> = which.iter().map(|(_, v)| Mutex::new(Some(self.lend(*v)))).collect();
        let keep = self.keep;
        let done = par::par_map(which.len(), 4, |i| {
            let f = taken[i].lock().unwrap().take().unwrap();
            let packed = keep.then(|| pack(&f));
            (run(i, which[i].0, f), packed)
        });
        let give = |((f, packed), (_, v)): ((Function, Option<Box<[u8]>>), &(FuncId, Version))| {
            packed.into_iter().for_each(|p| self.give_packed(*v, p));
            f
        };
        done.into_iter().zip(which).map(give).collect()
    }

    pub fn settle(&mut self) {
        const ROOM: usize = 1 << 14;
        fn with_room<T>(from: impl ExactSizeIterator<Item = T>, more: usize) -> Vec<T> {
            let mut to = Vec::with_capacity(from.len() + more);
            to.extend(from);
            to
        }
        let old = std::mem::take(self);
        self.keep = old.keep;
        for body in &old.fresh {
            match body.whole.get() {
                Some(f) if body.packed.is_empty() => self.settled.packed.extend_from_slice(&pack(f)),
                _ => self.settled.packed.extend_from_slice(&body.packed),
            }
            self.settled.ends.push(self.settled.packed.len());
        }
        self.settled = self.settled.clone();
        self.links = with_room(old.links.iter().copied(), ROOM);
        self.targets = with_room(old.targets.iter().copied(), 8 * ROOM);
    }
}
