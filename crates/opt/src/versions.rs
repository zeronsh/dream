use crate::ipo::graph::{Links, scan};
use dream_base::par;
use dream_ir::{FuncId, Function};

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
pub struct Versions {
    settled: Vec<Option<Function>>,
    fresh: Vec<Option<Function>>,
    links: Vec<Linked>,
    targets: Vec<u32>,
    pub keep: bool,
}

impl Versions {
    pub fn new(keep: bool) -> Versions {
        Versions { keep, ..Versions::default() }
    }

    fn slot(&mut self, v: Version) -> &mut Option<Function> {
        let i = v.0 as usize;
        match i.checked_sub(self.settled.len()) {
            Some(i) => &mut self.fresh[i],
            None => &mut self.settled[i],
        }
    }
    pub fn get(&self, v: Version) -> &Function {
        let i = v.0 as usize;
        let slot = self.settled.get(i).unwrap_or_else(|| &self.fresh[i - self.settled.len()]);
        slot.as_ref().expect("a version that is used is kept")
    }
    pub fn lend(&mut self, v: Version) -> Function {
        self.slot(v).take().expect("a version is lent once")
    }
    pub fn give_back(&mut self, v: Version, f: Function) {
        *self.slot(v) = Some(f);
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
            self.fresh.push(f);
        }
        out
    }

    pub fn change(&mut self, which: &[(FuncId, Version)], run: impl Fn(usize, FuncId, Function) -> Function + Sync) -> Vec<Function> {
        if self.keep {
            return par::par_map(which.len(), 4, |i| run(i, which[i].0, self.get(which[i].1).clone()));
        }
        let taken: Vec<std::sync::Mutex<Option<Function>>> = which.iter().map(|(_, v)| std::sync::Mutex::new(Some(self.lend(*v)))).collect();
        par::par_map(which.len(), 4, |i| run(i, which[i].0, taken[i].lock().unwrap().take().unwrap()))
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
        self.settled = Vec::with_capacity(old.settled.len() + old.fresh.len());
        self.settled.extend(old.settled.iter().chain(&old.fresh).cloned());
        self.links = with_room(old.links.iter().copied(), ROOM);
        self.targets = with_room(old.targets.iter().copied(), 8 * ROOM);
        std::mem::forget(old);
    }
}
