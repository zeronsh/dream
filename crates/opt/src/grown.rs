use crate::ipo::inline::{copies_of, is_too_large};
use crate::ipo::summarize::{Cost, Gain};
use crate::ipo::ways::Ways;
use crate::pipeline::middle;
use crate::pm::{Inliner, ModCx, Noted, Read};
use crate::stored::{Bodies, Facts, Numbered, Stage, Table, bodies_of, cells, differs, hash_of};
use crate::summary::Summary;
use crate::Opts;
use dream_base::compact::{Compact, Reader, Writer};
use dream_base::{FxHashSet, Hash128};
use dream_ir::*;
use std::sync::OnceLock;

const MOST_WAYS: usize = 6;

pub struct Grown<'a> {
    bodies: &'a dyn Bodies,
    facts: Facts<'a>,
    done: Vec<OnceLock<(Hash128, Table)>>,
    costs: Vec<OnceLock<Hash128>>,
    summaries: Vec<OnceLock<Hash128>>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Told {
    Body(Hash128),
    Summary(Hash128),
    Cost(Hash128),
    TooLarge,
    Global,
    Finished(bool),
    Copies(i64, i64),
}

type Made = (Function, Summary, Cost);

struct Joined {
    table: Table,
    places: Option<Numbered>,
    ranges: Vec<(u32, u32)>,
}
impl Joined {
    fn new(own: Table, places: Option<Numbered>) -> Joined {
        let mut j = Joined { table: Table::default(), places: None, ranges: vec![] };
        j.add(&own);
        j.places = places;
        j
    }
    fn add(&mut self, t: &Table) {
        let places = || t.spans.iter().filter(|s| !s.is_none());
        if let (Some(lo), Some(hi)) = (places().map(|s| s.lo).min(), places().map(|s| s.hi).max()) {
            self.ranges.push((lo, hi));
        }
        if let Some(places) = &mut self.places {
            places.add(&self.table, t);
        }
        self.table.spans.extend(&t.spans);
        self.table.symbols.extend(&t.symbols);
        self.table.sigs.extend(&t.sigs);
    }
    fn likeness(&mut self) -> Hash128 {
        self.ranges.sort_unstable();
        let overlap = self.ranges.windows(2).any(|w| w[1].0 <= w[0].1);
        self.places.get_or_insert_with(|| self.table.numbered(overlap)).likeness(&self.table, overlap)
    }
}

impl<'a> Grown<'a> {
    pub fn new(m: &'a Module, opts: &Opts<'a>) -> Option<Grown<'a>> {
        let n = m.decls.len();
        Some(Grown { bodies: bodies_of(opts)?, facts: Facts::new(m, opts, Stage::Middle), done: cells(n), costs: cells(n), summaries: cells(n) })
    }

    fn describe(&self, inliner: &Inliner, id: FuncId, f: &Function) -> (Hash128, Table, Numbered) {
        self.facts.describe(id, f, std::iter::empty(), |g, out| {
            let laws = &self.facts.m.decls[g].attrs.laws;
            let flags = (inliner.graph.defined[g.0 as usize] as u64) << 1 | (self.facts.m.entry == Some(g)) as u64;
            out.0.u64(flags).u64(laws.hold as u64).u64(laws.defined_alike as u64).u64(laws.name as u64).u64(laws.undoes as u64).u64(laws.identity.len() as u64);
            laws.identity.iter().for_each(|x| _ = out.0.u64(*x as u64));
        })
    }

    fn body(&self, inliner: &Inliner, g: FuncId) -> Option<&(Hash128, Table)> {
        let f = inliner.finished.body(g)?;
        Some(self.done[g.0 as usize].get_or_init(|| {
            let (key, table, _) = self.describe(inliner, g, f);
            (key, table)
        }))
    }

    fn told(&self, cx: &ModCx, inliner: &Inliner, r: Read) -> Option<Told> {
        let once = |of: &[OnceLock<Hash128>], g: FuncId, hash: &dyn Fn() -> Hash128| if inliner.finished.has(g) { *of[g.0 as usize].get_or_init(hash) } else { hash() };
        Some(match r {
            Read::Summary(g) => Told::Summary(once(&self.summaries, g, &|| hash_of(cx.summaries.get(g)))),
            Read::Cost(g) => Told::Cost(once(&self.costs, g, &|| hash_of(inliner.finished.cost(g)))),
            Read::TooLarge(_) => Told::TooLarge,
            Read::Body(g) => Told::Body(self.body(inliner, g)?.0),
            Read::Global(_) => Told::Global,
        })
    }

    fn still(&self, cx: &ModCx, inliner: &Inliner, sym: Sym, told: Told) -> Option<Read> {
        let g = match (sym, told) {
            (Sym::Func(g), _) => g,
            (Sym::Global(g), Told::Global) => return Some(Read::Global(g)),
            _ => return None,
        };
        let is_large = || is_too_large(cx.m, g, inliner.finished.cost(g), inliner.graph.copies(g));
        let read = match told {
            Told::Finished(_) | Told::Copies(..) | Told::Global => return None,
            Told::Summary(_) => Read::Summary(g),
            Told::Body(_) => Read::Body(g),
            _ if !inliner.finished.has(g) => return None,
            Told::Cost(_) => (!is_large()).then_some(Read::Cost(g))?,
            Told::TooLarge => is_large().then_some(Read::TooLarge(g))?,
        };
        (self.told(cx, inliner, read)? == told).then_some(read)
    }

    fn holds(&self, cx: &ModCx, inliner: &Inliner, sym: Sym, told: Told) -> Option<bool> {
        let Sym::Func(g) = sym else { return None };
        match told {
            Told::Finished(was) => Some(inliner.finished.has(g) == was),
            Told::Copies(least, most) => Some((least..=most).contains(&copies_of(cx, g))),
            _ => None,
        }
    }

    fn found(&self, cx: &ModCx, inliner: &Inliner, own: &Table, f: &Function, way: &[u8]) -> Option<(Made, Vec<Read>)> {
        let mut r = Reader::new(way);
        let likeness = Hash128::take(&mut r);
        let count = r.len();
        let mut joined = Joined::new(own.clone(), None);
        let mut reads = Vec::with_capacity(count);
        for _ in 0..count {
            let (at, told) = (r.small(), Told::take(&mut r));
            let sym = *joined.table.symbols.get(at as usize)?;
            match self.holds(cx, inliner, sym, told) {
                Some(holds) => holds.then_some(())?,
                None => reads.push(self.still(cx, inliner, sym, told)?),
            }
            if let (Told::Body(_), Sym::Func(g)) = (told, sym) {
                joined.add(&self.body(inliner, g)?.1);
            }
        }
        if joined.likeness() != likeness {
            return None;
        }
        let (summary, cost) = (Summary::take(&mut r), Cost::take(&mut r));
        Some(((joined.table.unpacked(f, &way[r.at..])?, summary, cost), reads))
    }

    fn packed(&self, cx: &ModCx, inliner: &Inliner, (own, places): (Table, Numbered), like: &Function, made: &Made) -> Option<Vec<u8>> {
        let (reads, notes) = (cx.reads.as_ref()?.borrow(), cx.notes.borrow());
        let mut all: Vec<(Sym, Told)> = Vec::with_capacity(reads.len() + notes.len());
        for r in reads.iter() {
            let sym = match r {
                Read::Summary(g) | Read::Cost(g) | Read::TooLarge(g) | Read::Body(g) => Sym::Func(*g),
                Read::Global(g) => Sym::Global(*g),
            };
            all.push((sym, self.told(cx, inliner, *r)?));
        }
        all.extend(notes.iter().map(|n| match *n {
            Noted::Finished(g, is) => (Sym::Func(g), Told::Finished(is)),
            Noted::Copies(g, least, most) => (Sym::Func(g), Told::Copies(least, most)),
        }));
        let mut joined = Joined::new(own, Some(places));
        let mut next = 0;
        let mut seen = FxHashSet::default();
        while let Some(sym) = joined.table.symbols.get(next).copied() {
            if let Sym::Func(g) = sym
                && reads.contains(&Read::Body(g))
                && seen.insert(g)
            {
                joined.add(&self.body(inliner, g)?.1);
            }
            next += 1;
        }
        let likeness = joined.likeness();
        let mut places = joined.places?;
        let mut told = all.into_iter().map(|(sym, t)| Some((places.place(sym)?, t))).collect::<Option<Vec<_>>>()?;
        told.sort_unstable_by_key(|(at, t)| (*at, t.kind(), t.words()));
        let mut w = Writer::default();
        likeness.put(&mut w);
        w.len(told.len());
        for (at, t) in told {
            w.small(at);
            t.put(&mut w);
        }
        made.1.put(&mut w);
        made.2.put(&mut w);
        w.out.extend(places.packed(like, &made.0)?);
        Some(w.out)
    }

    pub fn middle(&self, cx: &ModCx, inliner: &Inliner, id: FuncId, f: Function) -> Made {
        let (key, own, places) = self.describe(inliner, id, &f);
        let ways = self.bodies.get(key).map_or(vec![], ways);
        for way in &ways {
            if let Some((made, reads)) = self.found(cx, inliner, &own, &f, way) {
                if cx.opts.verify {
                    let anew = middle(cx, id, f);
                    assert!(anew.0 == made.0, "{}", differs(cx.m, id, &made.0, &anew.0));
                    assert!(anew == made, "what is known of @{} is not what is found anew: {:?} {:?}", cx.m.decls[id].name, (made.1, made.2), (anew.1, anew.2));
                } else {
                    reads.into_iter().for_each(|r| cx.read(r));
                }
                return made;
            }
        }
        let like = Function { sig: f.sig.clone(), attrs: f.attrs, ..Function::default() };
        let made = middle(cx, id, f);
        if let Some(new) = self.packed(cx, inliner, (own, places), &like, &made) {
            let mut all = vec![];
            for way in std::iter::once(&new[..]).chain(ways).take(MOST_WAYS) {
                all.extend((way.len() as u32).to_le_bytes());
                all.extend(way);
            }
            self.bodies.put(key, &all);
        }
        made
    }
}

fn ways(mut all: &[u8]) -> Vec<&[u8]> {
    let mut ways = vec![];
    while let Some((len, rest)) = all.split_first_chunk::<4>() {
        let (way, rest) = rest.split_at(u32::from_le_bytes(*len) as usize);
        ways.push(way);
        all = rest;
    }
    ways
}

impl Told {
    fn kind(self) -> u8 {
        match self {
            Told::Summary(_) => 0,
            Told::Cost(_) => 1,
            Told::TooLarge => 2,
            Told::Global => 3,
            Told::Finished(_) => 4,
            Told::Copies(..) => 5,
            Told::Body(_) => 6,
        }
    }
    fn words(self) -> (u64, u64) {
        match self {
            Told::Summary(h) | Told::Cost(h) | Told::Body(h) => (h.0, h.1),
            Told::TooLarge | Told::Global => (0, 0),
            Told::Finished(is) => (is as u64, 0),
            Told::Copies(least, most) => (least as u64, most as u64),
        }
    }
}
impl Compact for Told {
    fn put(&self, w: &mut Writer) {
        w.out.push(self.kind());
        let (a, b) = self.words();
        if !matches!(self, Told::TooLarge | Told::Global) {
            a.put(w);
            b.put(w);
        }
    }
    fn take(r: &mut Reader) -> Told {
        let kind = r.byte();
        let mut hash = || Hash128(r.large(), r.large());
        match kind {
            0 => Told::Summary(hash()),
            1 => Told::Cost(hash()),
            2 => Told::TooLarge,
            3 => Told::Global,
            4 => Told::Finished(hash().0 != 0),
            5 => Some(hash()).map(|h| Told::Copies(h.0 as i64, h.1 as i64)).unwrap(),
            _ => Told::Body(hash()),
        }
    }
}
impl Compact for Ways {
    fn put(&self, w: &mut Writer) {
        let Ways { param, field, bits, sizes } = self;
        param.put(w);
        field.put(w);
        bits.put(w);
        sizes.put(w);
    }
    fn take(r: &mut Reader) -> Ways {
        Ways { param: Compact::take(r), field: Compact::take(r), bits: Compact::take(r), sizes: Compact::take(r) }
    }
}
impl Compact for Cost {
    fn put(&self, w: &mut Writer) {
        let Cost { size, live, gains, slot_bytes, recursive, head, ways } = self;
        size.put(w);
        w.len(*live);
        gains.put(w);
        slot_bytes.put(w);
        recursive.put(w);
        head.put(w);
        ways.put(w);
    }
    fn take(r: &mut Reader) -> Cost {
        Cost { size: Compact::take(r), live: r.len(), gains: Compact::take(r), slot_bytes: Compact::take(r), recursive: Compact::take(r), head: Compact::take(r), ways: Compact::take(r) }
    }
}
dream_base::compact_fields! { Gain { constant, slot, func } }
