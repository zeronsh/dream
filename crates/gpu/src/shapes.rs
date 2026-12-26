use crate::legal::MOST_TERMS;
use crate::shader::Home;
use dream_base::FxHashMap;
use dream_ir::{Block, Function, Inst, InstId, Type, Value};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct At {
    pub home: Home,
    pub terms: [(Value, u32); MOST_TERMS],
    pub disp: i32,
}

impl At {
    pub fn start(home: Home, disp: i32) -> At {
        At { home, terms: [(Value::NONE, 0); MOST_TERMS], disp }
    }
    pub fn terms(&self) -> impl Iterator<Item = (Value, u32)> + use<> {
        self.terms.into_iter().filter(|t| t.0.is_some())
    }
    pub fn moved(mut self, index: Value, scale: u32, disp: i32) -> Option<At> {
        self.disp = self.disp.checked_add(disp / 4)?;
        if index.is_some() {
            let free = self.terms.iter().position(|t| t.0.is_none())?;
            self.terms[free] = (index, scale / 4);
        }
        (disp % 4 == 0 && (index.is_none() || scale % 4 == 0)).then_some(self)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Part {
    pub at: u32,
    pub lanes: u8,
    pub ty: Type,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Shape {
    pub stride: u32,
    pub parts: Vec<Part>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reached {
    pub element: i32,
    pub part: usize,
    pub lane: u8,
}

fn common(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { common(b, a % b) }
}

impl Shape {
    pub fn plain(ty: Type) -> Shape {
        Shape { stride: 1, parts: vec![Part { at: 0, lanes: 1, ty }] }
    }
    pub fn is_one(&self) -> bool {
        matches!(&self.parts[..], [p] if p.lanes as u32 == self.stride)
    }
    pub fn reached(&self, at: &At) -> Reached {
        let (element, within) = (at.disp.div_euclid(self.stride as i32), at.disp.rem_euclid(self.stride as i32) as u32);
        let part = self.parts.iter().position(|p| (p.at..p.at + p.lanes as u32).contains(&within)).expect("every word that is read has a part");
        Reached { element, part, lane: (within - self.parts[part].at) as u8 }
    }
    pub fn found(size: u32, all: &[(At, Type)], packs: bool) -> Option<Shape> {
        let stride = all.iter().flat_map(|a| a.0.terms()).fold(size, |s, t| common(s, t.1));
        if stride < 2 || stride > MOST_WORDS {
            return None;
        }
        let mut words: Vec<Option<Type>> = vec![None; stride as usize];
        for (at, ty) in all {
            let own = &mut words[at.disp.rem_euclid(stride as i32) as usize];
            *own = Some(if own.is_some_and(|o| o != *ty) { Type::I32 } else { *ty });
        }
        for four in words.chunks_exact_mut(4) {
            if stride % 4 == 0 && four.iter().all(|w| w.is_some()) && four.iter().any(|w| *w != four[0]) {
                four.fill(Some(Type::I32));
            }
        }
        let mut parts = vec![];
        let mut at = 0;
        while at < stride {
            let Some(ty) = words[at as usize] else {
                at += 1;
                continue;
            };
            let most = if packs || at % 4 == 0 && stride % 4 == 0 { 4 } else { 1 + (at % 2 == 0 && stride % 2 == 0) as u32 };
            let lanes = (1..most).take_while(|k| words.get((at + k) as usize) == Some(&Some(ty))).count() as u32 + 1;
            parts.push(Part { at, lanes: lanes as u8, ty });
            at += lanes;
        }
        Some(Shape { stride, parts })
    }
}

const MOST_WORDS: u32 = 256;

#[derive(Clone, Copy, Debug)]
pub struct Whole {
    pub at: At,
    pub lanes: [InstId; 4],
    pub shown_at: InstId,
}

#[derive(Default)]
pub struct Wholes {
    pub all: Vec<Whole>,
    pub of: FxHashMap<InstId, (usize, u8)>,
}

struct Open {
    at: At,
    part: usize,
    stores: bool,
    lanes: Vec<Option<InstId>>,
    more: Vec<(InstId, u8)>,
    first: InstId,
}

fn same_element(a: &At, b: &At, stride: i32) -> bool {
    a.home == b.home && a.terms == b.terms && a.disp.div_euclid(stride) == b.disp.div_euclid(stride)
}

fn is_elsewhere(a: &At, b: &At) -> bool {
    a.home != b.home || a.terms == b.terms && a.disp != b.disp
}

impl Wholes {
    pub fn find(f: &Function, block: Block, place_of: &dyn Fn(Value) -> Option<At>, shape_of: &dyn Fn(Home) -> Option<Shape>, changes: &dyn Fn(&Inst) -> Option<Option<Home>>, out: &mut Wholes) {
        let mut open: Vec<Open> = vec![];
        let close = |o: Open, out: &mut Wholes| {
            if o.lanes.iter().any(|l| l.is_none()) {
                return;
            }
            let own: Vec<InstId> = o.lanes.iter().map(|l| l.unwrap()).collect();
            let shown_at = if o.stores { o.more.last().unwrap().0 } else { o.first };
            let mut lanes = [own[0]; 4];
            lanes[..own.len()].copy_from_slice(&own);
            for (i, lane) in o.more {
                out.of.insert(i, (out.all.len(), lane));
            }
            out.all.push(Whole { at: o.at, lanes, shown_at });
        };
        let without = |open: Vec<Open>, home: Option<Home>, out: &mut Wholes| {
            let (gone, kept): (Vec<_>, Vec<_>) = open.into_iter().partition(|o| home.is_none_or(|h| h == o.at.home));
            gone.into_iter().for_each(|o| close(o, out));
            kept
        };
        for &i in &f.blocks[block].insts {
            let op = f.insts[i].op;
            let (p, stores) = match op {
                Inst::Load(_, p, ..) => (p, false),
                Inst::Store(_, p, ..) => (p, true),
                Inst::AtomicLoad(_, p, _) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) => {
                    let home = place_of(p).map(|a| a.home);
                    open = without(open, home, out);
                    continue;
                }
                _ => {
                    if let Some(home) = changes(&op) {
                        open = without(open, home, out);
                    }
                    continue;
                }
            };
            let Some(at) = place_of(p) else {
                open.drain(..).for_each(|o| close(o, out));
                continue;
            };
            let shape = shape_of(at.home);
            let reached = shape.as_ref().map(|s| s.reached(&at));
            let mut kept = vec![];
            for o in open {
                let is_apart = !stores && !o.stores || is_elsewhere(&o.at, &at) && {
                    let own = |k: usize| At { disp: o.at.disp - o.at.disp.rem_euclid(shape.as_ref().map_or(1, |s| s.stride as i32)) + shape.as_ref().map_or(0, |s| s.parts[o.part].at as i32) + k as i32, ..o.at };
                    o.at.home != at.home || (0..o.lanes.len()).all(|k| o.stores && o.lanes[k].is_none() || is_elsewhere(&own(k), &at))
                };
                if is_apart { kept.push(o) } else { close(o, out) }
            }
            open = kept;
            let (Some(shape), Some(reached)) = (shape, reached) else { continue };
            let lanes = shape.parts[reached.part].lanes as usize;
            if lanes < 2 {
                continue;
            }
            let mine = |o: &Open| o.stores == stores && o.part == reached.part && same_element(&o.at, &at, shape.stride as i32);
            match open.iter_mut().find(|o| mine(o)) {
                Some(o) => {
                    o.lanes[reached.lane as usize].get_or_insert(i);
                    o.more.push((i, reached.lane));
                }
                None => {
                    let mut own = vec![None; lanes];
                    own[reached.lane as usize] = Some(i);
                    open.push(Open { at, part: reached.part, stores, lanes: own, more: vec![(i, reached.lane)], first: i });
                }
            }
        }
        open.into_iter().for_each(|o| close(o, out));
    }
}
