use crate::apart::{Known, Look, known_at};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{Block, Function, Inst, InstId, Module, Slot, Value};
use dream_opt::loops::scev::{Nest, Scev};

#[derive(Clone)]
struct Place {
    slot: usize,
    at: i64,
    spread: i64,
    steps: Vec<(Value, u32)>,
}

#[derive(Clone)]
struct Copy {
    at: InstId,
    from: Option<Place>,
    to: Option<Place>,
    bytes: i64,
}

type Range = (i64, i64);

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Reads,
    Holds,
}

fn joined(mut all: Vec<Range>) -> Vec<Range> {
    all.retain(|r| r.0 < r.1);
    all.sort();
    let mut out: Vec<Range> = vec![];
    for r in all {
        match out.last_mut() {
            Some(l) if r.0 <= l.1 => l.1 = l.1.max(r.1),
            _ => out.push(r),
        }
    }
    out
}

impl Place {
    fn range(&self, bytes: i64) -> Range {
        (self.at, self.at + self.spread + bytes)
    }
}

struct Places<'a, 'b> {
    f: &'a Function,
    look: &'a mut Look<'b>,
    known: Option<(Block, Known)>,
    nest: &'a Nest,
    scev: &'a Scev<'a>,
}

impl Places<'_, '_> {
    fn escape(&mut self, b: Block, v: Value, whole: &mut [bool]) {
        match self.of(b, v) {
            Ok(Some(p)) => whole[p.slot] = true,
            Ok(None) => {}
            Err(slot) => whole[slot] = true,
        }
    }
    fn of(&mut self, b: Block, mut p: Value) -> Result<Option<Place>, usize> {
        let (mut at, mut spread, mut steps, mut is_open) = (0, 0i64, vec![], false);
        loop {
            match self.f.def_inst(p) {
                Some(Inst::SlotAddr(slot, o)) => {
                    let at = at + o as i64;
                    let size = self.f.slots[slot].size as i64;
                    if is_open || at < 0 || at + spread >= size {
                        return Err(slot.0 as usize);
                    }
                    steps.reverse();
                    return Ok(Some(Place { slot: slot.0 as usize, at, spread, steps }));
                }
                Some(Inst::Addr { base, index, scale, disp }) => {
                    at += disp as i64;
                    if !index.is_none() {
                        if let Some(k) = self.f.as_iconst(index) {
                            at += k * scale as i64;
                        } else {
                            if self.known.as_ref().is_none_or(|k| k.0 != b) {
                                self.known = Some((b, known_at(self.f, self.nest, self.scev, b)));
                            }
                            match self.look.most_in(index, &self.known.as_ref().unwrap().1) {
                                Some(most) => spread += most * scale as i64,
                                None => is_open = true,
                            }
                            steps.push((index, scale));
                        }
                    }
                    p = base;
                }
                _ => return Ok(None),
            }
        }
    }
}

pub fn copy_what_is_read(m: &Module, f: &mut Function) {
    let n = f.slots.len();
    if n == 0 {
        return;
    }
    let mut whole = vec![false; n];
    let mut read: Vec<Vec<Range>> = vec![vec![]; n];
    let mut uses: Vec<(InstId, Place, i64, Way)> = vec![];
    let mut copies: Vec<Copy> = vec![];
    let mut gone: FxHashSet<InstId> = FxHashSet::default();
    {
        let nest = Nest::compute(f);
        let scev = Scev::new(f, &nest);
        let mut look = Look::over(m, f, &[], &nest, &scev);
        let mut places = Places { f, look: &mut look, known: None, nest: &nest, scev: &scev };
        for &b in &nest.cfg.rpo {
            for &i in &f.blocks[b].insts {
                let (p, bytes, way) = match f.insts[i].op {
                    Inst::SlotAddr(..) | Inst::Addr { .. } | Inst::Nop => continue,
                    Inst::Valid(p, ..) if !matches!(places.of(b, p), Ok(None)) => {
                        gone.insert(i);
                        continue;
                    }
                    Inst::Load(ty, p, o, _) => (p, (o as i64, ty.bytes() as i64), Way::Reads),
                    Inst::Store(v, p, o, _) => {
                        places.escape(b, v, &mut whole);
                        (p, (o as i64, f.ty(v).bytes() as i64), Way::Holds)
                    }
                    Inst::MemCopy(to, from, n, _) if let Some(bytes) = f.as_iconst(n) => {
                        let [to, from] = [to, from].map(|v| {
                            places.of(b, v).unwrap_or_else(|slot| {
                                whole[slot] = true;
                                None
                            })
                        });
                        copies.push(Copy { at: i, from, to, bytes });
                        continue;
                    }
                    op => {
                        f.operands(&op, |v| places.escape(b, v, &mut whole));
                        continue;
                    }
                };
                match places.of(b, p) {
                    Ok(Some(mut place)) => {
                        place.at += bytes.0;
                        if place.at < 0 || place.at + place.spread + bytes.1 > f.slots[Slot(place.slot as u32)].size as i64 {
                            whole[place.slot] = true;
                        }
                        uses.push((i, place, bytes.1, way));
                    }
                    Ok(None) => {}
                    Err(slot) => whole[slot] = true,
                }
            }
            f.term_operands(&f.blocks[b].term, |v| places.escape(b, v, &mut whole));
        }
    }
    for c in &copies {
        for p in [&c.from, &c.to].into_iter().flatten() {
            if p.at + p.spread + c.bytes > f.slots[Slot(p.slot as u32)].size as i64 {
                whole[p.slot] = true;
            }
        }
    }
    for (k, all) in whole.iter().enumerate() {
        if *all {
            read[k] = vec![(0, f.slots[Slot(k as u32)].size as i64)];
        }
    }
    for (_, p, bytes, _) in uses.iter().filter(|u| u.3 == Way::Reads) {
        read[p.slot].push(p.range(*bytes));
    }
    read.iter_mut().for_each(|r| *r = joined(std::mem::take(r)));
    let wanted = |read: &[Vec<Range>], c: &Copy| -> Vec<Range> {
        match &c.to {
            Some(p) if p.spread == 0 && p.steps.is_empty() => read[p.slot].iter().map(|r| ((r.0 - p.at).max(0), (r.1 - p.at).min(c.bytes))).filter(|r| r.0 < r.1).collect(),
            Some(p) if !read[p.slot].iter().any(|r| r.0 < p.range(c.bytes).1 && p.at < r.1) => vec![],
            _ => vec![(0, c.bytes)],
        }
    };
    loop {
        let mut more = false;
        for c in &copies {
            let parts = wanted(&read, c);
            let mut add = |p: &Place, r: Range| {
                let all = joined([&read[p.slot][..], &[r]].concat());
                more |= all != read[p.slot];
                read[p.slot] = all;
            };
            if let Some(p) = &c.from {
                parts.iter().for_each(|r| add(p, (p.at + r.0, p.at + p.spread + r.1)));
            }
            if let Some(p) = c.to.as_ref().filter(|p| !parts.is_empty() && !p.steps.is_empty()) {
                add(p, p.range(c.bytes));
            }
        }
        for (_, p, bytes, way) in &uses {
            let (from, to) = p.range(*bytes);
            if *way == Way::Holds && read[p.slot].iter().any(|r| r.0 < to && from < r.1) {
                let all = joined([&read[p.slot][..], &[(from, to)]].concat());
                more |= all != read[p.slot];
                read[p.slot] = all;
            }
        }
        if !more {
            break;
        }
    }
    let pointer = m.pointer();
    let mut starts: Vec<Vec<i64>> = vec![];
    for (k, all) in read.iter().enumerate() {
        let slot = &mut f.slots[Slot(k as u32)];
        let one = 1i64 << slot.align_log2;
        let (mut at, mut own) = (0, vec![]);
        for r in all {
            at = (at + one - 1) / one * one + r.0 % one;
            own.push(at);
            at += r.1 - r.0;
        }
        slot.size = ((at.max(1) + one - 1) / one * one) as u32;
        starts.push(own);
    }
    let moved = |slot: usize, at: i64| read[slot].iter().zip(&starts[slot]).find(|(r, _)| (r.0..r.1).contains(&at)).map(|(r, s)| at - r.0 + s);
    let mut new: FxHashMap<InstId, Vec<InstId>> = FxHashMap::default();
    let point = |f: &mut Function, before: &mut Vec<InstId>, p: &Place, at: i64, span: Span| -> Value {
        let mut i = f.make_inst(Inst::SlotAddr(Slot(p.slot as u32), at as i32), &[pointer], span);
        before.push(i);
        for (index, scale) in &p.steps {
            i = f.make_inst(Inst::Addr { base: f.insts[i].first, index: *index, scale: *scale, disp: 0 }, &[pointer], span);
            before.push(i);
        }
        f.insts[i].first
    };
    for (i, p, _, _) in &uses {
        if whole[p.slot] {
            continue;
        }
        let Some(at) = moved(p.slot, p.at) else {
            gone.insert(*i);
            continue;
        };
        let to = point(f, new.entry(*i).or_default(), p, at, f.spans[*i]);
        match &mut f.insts[*i].op {
            Inst::Load(_, p, o, _) | Inst::Store(_, p, o, _) => (*p, *o) = (to, 0),
            _ => unreachable!(),
        }
    }
    for c in &copies {
        let Inst::MemCopy(d, s, n, align) = f.insts[c.at].op else { unreachable!() };
        let parts = wanted(&read, c);
        let is_plain = |p: &Option<Place>| p.as_ref().is_none_or(|p| whole[p.slot]);
        gone.insert(c.at);
        let (ty, span) = (f.ty(n), f.spans[c.at]);
        let before = new.entry(c.at).or_default();
        for (from, to) in parts {
            let mut end = |f: &mut Function, p: &Option<Place>, own: Value| {
                if is_plain(p) {
                    if from == 0 {
                        return own;
                    }
                    let i = f.make_inst(Inst::Addr { base: own, index: Value::NONE, scale: 1, disp: from as i32 }, &[pointer], span);
                    before.push(i);
                    return f.insts[i].first;
                }
                let p = p.as_ref().unwrap();
                point(f, before, p, moved(p.slot, p.at + from).unwrap(), span)
            };
            let (d, s) = (end(f, &c.to, d), end(f, &c.from, s));
            let n = f.make_inst(Inst::Iconst(ty, to - from), &[ty], span);
            before.push(n);
            let align = if from == 0 { align } else { align.min(from.trailing_zeros() as u8) };
            let i = f.make_inst(Inst::MemCopy(d, s, f.insts[n].first, align), &[], span);
            before.push(i);
        }
    }
    for b in f.blocks.iter_mut() {
        let old = std::mem::take(&mut b.insts);
        for i in old {
            b.insts.extend(new.remove(&i).into_iter().flatten());
            if !gone.contains(&i) {
                b.insts.push(i);
            }
        }
    }
}
