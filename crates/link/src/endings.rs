use crate::image::Reachable;
use crate::pieces::Pieces;
use crate::{LinkError, Program};
use dream_base::par::par_map;
use dream_base::{FxHashMap, Hash128, Span, StableHasher};
use dream_ir::{FuncId, Sym};
use dream_obj::{Arch, Code, End, Endings, Jump, Reloc, RelocKind, RelocTarget, distance_in, put_height};

#[derive(Clone, Copy)]
struct Jumps {
    near: u32,
    far: u32,
    gain: u32,
    reach: u32,
    fixed: bool,
}
const X64: Jumps = Jumps { near: 2, far: 5, gain: 2, reach: 120, fixed: false };
const A64: Jumps = Jumps { near: 4, far: 4, gain: 4, reach: 0, fixed: true };

const AT_ONCE: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Place {
    function: u32,
    end: u32,
}

#[derive(Clone, Copy)]
struct Cut {
    start: u32,
    end: u32,
    size: u32,
    to: Place,
}

struct Ending {
    place: Place,
    steps: Vec<(Hash128, u32)>,
}

struct Order {
    functions: Vec<u32>,
    globals: Vec<u32>,
}

impl Order {
    fn of_what_is_reached(p: &Program<'_>, live: &Reachable) -> Order {
        let mut order = Order { functions: vec![u32::MAX; p.module.decls.len()], globals: vec![u32::MAX; p.module.globals.len()] };
        let functions = live.functions.iter().chain(&live.externs);
        functions.zip(0..).for_each(|(f, n)| order.functions[f.0 as usize] = n);
        live.globals.iter().zip(live.functions.len() as u32 + live.externs.len() as u32..).for_each(|(g, n)| order.globals[g.0 as usize] = n);
        order
    }
    fn of(&self, s: Sym) -> u32 {
        let n = match s {
            Sym::Func(f) => self.functions[f.0 as usize],
            Sym::Global(g) => self.globals[g.0 as usize],
        };
        assert_ne!(n, u32::MAX, "what reachable code names is reached");
        n
    }
}

fn equal_steps(a: &[(Hash128, u32)], b: &[(Hash128, u32)]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

fn bytes_of(steps: &[(Hash128, u32)], n: usize) -> u32 {
    n.checked_sub(1).map_or(0, |last| steps[last].1)
}

fn known_steps(code: &Code, end: &End, order: &Order) -> Vec<(Hash128, u32)> {
    let mut at = end.at;
    let step = |n: &u8| {
        at -= *n as u32;
        let mut h = StableHasher::default();
        h.bytes(&code.bytes[at as usize..][..*n as usize]);
        for r in relocs_within(code, at, at + *n as u32) {
            h.u64((r.offset - at) as u64).u64(r.kind as u64).u64(r.addend as u64);
            match r.target {
                RelocTarget::Sym(s) => h.u64(order.of(s) as u64),
                RelocTarget::Rodata(_) | RelocTarget::Code(_) | RelocTarget::ThreadSlot | RelocTarget::TrapOfLibrary => h.u64(u64::MAX),
            };
        }
        (h.finish(), end.at - at)
    };
    end.steps.iter().map(step).collect()
}

fn relocs_within(code: &Code, start: u32, end: u32) -> &[Reloc] {
    let first = code.relocs.partition_point(|r| r.offset < start);
    &code.relocs[first..first + code.relocs[first..].partition_point(|r| r.offset < end)]
}

fn is_entered(endings: &Endings, at: u32, by: Jumps) -> bool {
    if by.fixed {
        return false;
    }
    let first = endings.jumps.partition_point(|j| j.target < at);
    endings.jumps[first..].iter().take_while(|j| j.target == at).any(|j| !j.is_wide)
}

fn joined_within(function: u32, code: &Code, endings: &Endings, order: &Order, by: Jumps) -> (Vec<Ending>, Vec<Cut>) {
    let mut kept: Vec<Ending> = vec![];
    let mut cuts = vec![];
    for (end, e) in endings.ends.iter().enumerate() {
        let place = Place { function, end: end as u32 };
        let steps = known_steps(code, e, order);
        let shared = |k: &Ending| {
            let n = equal_steps(&steps, &k.steps);
            let size = if e.at - endings.ends[k.place.end as usize].at < by.reach { by.near } else { by.far };
            (bytes_of(&steps, n).saturating_sub(size), n, size)
        };
        let best = kept.iter().enumerate().map(|(i, k)| (shared(k), std::cmp::Reverse(i))).max();
        match best {
            Some(((gain, n, size), std::cmp::Reverse(i))) if gain >= by.gain && !is_entered(endings, e.at - bytes_of(&steps, n), by) => {
                cuts.push(Cut { start: e.at - bytes_of(&steps, n), end: e.at, size, to: kept[i].place });
                kept[i].steps.truncate(n);
            }
            _ => kept.push(Ending { place, steps }),
        }
    }
    (kept, cuts)
}

fn joined_across(mut kept: Vec<Ending>, order: &Order, by: Jumps) -> Vec<(Place, u32, Place)> {
    let least = by.far + by.gain;
    kept.retain(|k| bytes_of(&k.steps, k.steps.len()) >= least);
    let place = |e: &Ending| (order.functions[e.place.function as usize], e.place.end);
    kept.sort_unstable_by(|a, b| a.steps.cmp(&b.steps).then_with(|| place(a).cmp(&place(b))));
    let shared = |a: usize, b: usize| bytes_of(&kept[a].steps, equal_steps(&kept[a].steps, &kept[b].steps));
    let mut pairs: Vec<(u32, u32)> = (1..kept.len()).map(|i| (shared(i - 1, i), i as u32)).filter(|p| p.0 >= least).collect();
    pairs.sort_unstable_by_key(|p| (std::cmp::Reverse(p.0), p.1));
    let mut home: Vec<u32> = (0..kept.len() as u32).collect();
    let mut cuts = vec![];
    for (bytes, i) in pairs {
        let [a, b] = [i as usize - 1, i as usize].map(|mut k| {
            while home[k] as usize != k {
                home[k] = home[home[k] as usize];
                k = home[k] as usize;
            }
            k
        });
        debug_assert_eq!(shared(a, b), bytes);
        home[b] = a as u32;
        cuts.push((kept[b].place, bytes, kept[a].place));
    }
    cuts
}

fn at(cuts: &[Cut], p: u32) -> u32 {
    let before = &cuts[..cuts.partition_point(|c| c.start < p)];
    let gone: u32 = before.iter().map(|c| if p < c.end { p - c.start } else { c.end - c.start - c.size }).sum();
    p - gone
}

fn without(code: &Code, cuts: &[Cut], by: Jumps, entry: impl Fn(&Cut) -> u32) -> Code {
    let endings = code.endings.as_deref().expect("what is cut has endings");
    let moved = |p: u32| at(cuts, p);
    let is_gone = |p: u32| cuts[..cuts.partition_point(|c| c.start <= p)].last().is_some_and(|c| p < c.end);
    let mut bytes = Vec::with_capacity(code.bytes.len());
    let mut relocs: Vec<Reloc> = vec![];
    let mut from = 0;
    let keep = |r: &&Reloc| !is_gone(r.offset);
    let place = |r: &Reloc| Reloc { offset: moved(r.offset), target: if let RelocTarget::Code(to) = r.target { RelocTarget::Code(moved(to)) } else { r.target }, ..*r };
    relocs.extend(code.relocs.iter().filter(keep).map(place));
    for c in cuts {
        bytes.extend(&code.bytes[from as usize..c.start as usize]);
        let next = bytes.len() as u32 + c.size;
        let to = entry(c);
        let mut goes = |field: u32, kind: RelocKind, addend: i64| relocs.push(Reloc { offset: field, kind, target: RelocTarget::Sym(Sym::Func(FuncId(c.to.function))), addend });
        if by.fixed {
            bytes.extend(0x1400_0000u32.to_le_bytes());
            goes(next - 4, RelocKind::Branch26, to as i64);
        } else if c.size == by.near {
            bytes.extend([0xeb, i8::try_from(to as i32 - next as i32).expect("an ending is near") as u8]);
        } else {
            bytes.extend([0xe9, 0, 0, 0, 0]);
            goes(next - 4, RelocKind::Pc32, to as i64 - 4);
        }
        from = c.end;
    }
    bytes.extend(&code.bytes[from as usize..]);
    let goes_on = |j: &Jump| j.is_wide && (code.bytes[j.field as usize - 1] == 0xe9 || code.bytes[j.field as usize - 2] == 0x0f && code.bytes[j.field as usize - 1] & 0xf0 == 0x80);
    for j in &endings.jumps {
        let (old, new) = (j.field as usize, moved(j.field) as usize);
        if by.fixed {
            let word = u32::from_le_bytes(code.bytes[old..old + 4].try_into().unwrap());
            let (at, bits) = distance_in(word).expect("a branch");
            let mask = ((1u32 << bits) - 1) << at;
            let distance = (moved(j.target) as i32 - new as i32) >> 2;
            bytes[new..new + 4].copy_from_slice(&(word & !mask | (distance as u32) << at & mask).to_le_bytes());
            let known = code.relocs.binary_search_by_key(&j.field, |r| r.offset).is_ok();
            if let Ok(k) = cuts.binary_search_by_key(&j.target, |c| c.start)
                && !known
            {
                let kind = match bits { 26 => RelocKind::Branch26, 19 => RelocKind::Shortcut19, _ => RelocKind::Shortcut14 };
                relocs.push(Reloc { offset: new as u32, kind, target: RelocTarget::Sym(Sym::Func(FuncId(cuts[k].to.function))), addend: entry(&cuts[k]) as i64 });
            }
            continue;
        }
        if let Ok(k) = cuts.binary_search_by_key(&j.target, |c| c.start)
            && goes_on(j)
        {
            bytes[new..new + 4].fill(0);
            relocs.push(Reloc { offset: new as u32, kind: RelocKind::Pc32, target: RelocTarget::Sym(Sym::Func(FuncId(cuts[k].to.function))), addend: entry(&cuts[k]) as i64 - 4 });
            continue;
        }
        let by = (moved(j.target) as i32 - j.target as i32) - (new as i32 - old as i32);
        if j.is_wide {
            let v = i32::from_le_bytes(code.bytes[old..old + 4].try_into().unwrap());
            bytes[new..new + 4].copy_from_slice(&(v + by).to_le_bytes());
        } else {
            bytes[new] = i8::try_from(code.bytes[old] as i8 as i32 + by).expect("jumps only become shorter") as u8;
        }
    }
    relocs.sort_by_key(|r| r.offset);
    let mut lines: Vec<(u32, Span)> = Vec::with_capacity(code.lines.len());
    for &(p, span) in &code.lines {
        let inside = cuts[..cuts.partition_point(|c| c.start < p)].last().filter(|c| p < c.end);
        let p = inside.map_or_else(|| moved(p), |c| moved(c.end));
        lines.pop_if(|l| l.0 == p);
        lines.push((p, span));
    }
    lines.pop_if(|l| l.0 as usize >= bytes.len());
    let mut heights = vec![];
    for &(p, height) in &code.heights {
        let inside = cuts[..cuts.partition_point(|c| c.start < p)].last().filter(|c| p < c.end);
        put_height(&mut heights, inside.map_or_else(|| moved(p), |c| moved(c.end)), height);
    }
    heights.pop_if(|h| h.0 as usize >= bytes.len());
    let ranges = |all: &[(u32, u32)]| all.iter().map(|r| (moved(r.0), moved(r.1))).filter(|r| r.0 < r.1).collect();
    Code {
        bytes,
        relocs,
        rodata_relocs: code.rodata_relocs.iter().map(|r| Reloc { offset: r.offset, ..place(&Reloc { offset: 0, ..*r }) }).collect(),
        traps: code.traps.iter().map(|t| (moved(t.0), t.1, t.2)).collect(),
        lines,
        prologue: moved(code.prologue),
        unframed: ranges(&code.unframed),
        heights,
        whole: ranges(&code.whole),
        endings: None,
        ..code.clone()
    }
}

pub(crate) fn shared(p: &Program<'_>, pieces: &Pieces, across: bool) -> Result<Option<Vec<(FuncId, Code)>>, LinkError> {
    let live = pieces.live.as_ref().map_err(LinkError::clone)?;
    let by = if p.target.arch == Arch::A64 { A64 } else { X64 };
    let code_of = |f: u32| p.code[f as usize].as_ref();
    let marked: Vec<u32> = live.functions.iter().map(|f| f.0).filter(|f| code_of(*f).is_some_and(|c| c.endings.is_some())).collect();
    let order = Order::of_what_is_reached(p, live);
    let end_of = |e: Place| code_of(e.function).and_then(|c| c.endings.as_deref()).map_or(0, |all| all.ends[e.end as usize].at);
    let found = par_map(marked.len(), AT_ONCE, |i| {
        let code = code_of(marked[i]).expect("only what has code is marked");
        joined_within(marked[i], code, code.endings.as_deref().expect("it is marked"), &order, by)
    });
    let mut cuts: FxHashMap<u32, Vec<Cut>> = FxHashMap::default();
    let mut kept = vec![];
    for (f, (rest, own)) in marked.iter().zip(found) {
        kept.extend(rest);
        if !own.is_empty() {
            cuts.insert(*f, own);
        }
    }
    if across {
        let stays = |f: u32, start: u32| code_of(f).and_then(|c| c.endings.as_deref()).is_some_and(|e| is_entered(e, start, by));
        let mut joined = joined_across(kept, &order, by);
        joined.retain(|&(from, bytes, _)| !stays(from.function, end_of(from) - bytes));
        let next: FxHashMap<Place, (u32, Place)> = joined.iter().map(|&(from, bytes, to)| (from, (bytes, to))).collect();
        let straight = |f: u32, c: Cut| {
            let (mut bytes, mut to) = (c.end - c.start, c.to);
            while let Some(&(fewer, beyond)) = next.get(&to).filter(|n| n.0 + by.far + by.gain > bytes) {
                (bytes, to) = (bytes.min(fewer), beyond);
            }
            if to == c.to || stays(f, c.end - bytes) { c } else { Cut { start: c.end - bytes, end: c.end, size: by.far, to } }
        };
        for (f, own) in &mut cuts {
            own.iter_mut().for_each(|c| *c = straight(*f, *c));
        }
        for (from, bytes, to) in joined {
            let end = end_of(from);
            cuts.entry(from.function).or_default().push(straight(from.function, Cut { start: end - bytes, end, size: by.far, to }));
        }
    }
    if cuts.is_empty() {
        return Ok(None);
    }
    cuts.values_mut().for_each(|c| c.sort_unstable_by_key(|c| c.start));
    let entry = |c: &Cut| {
        let entry = end_of(c.to) - (c.end - c.start);
        cuts.get(&c.to.function).map_or(entry, |cuts| at(cuts, entry))
    };
    let mut which: Vec<u32> = cuts.keys().copied().collect();
    which.sort_unstable();
    let made = par_map(which.len(), AT_ONCE, |i| without(code_of(which[i]).expect("what is cut has code"), &cuts[&which[i]], by, entry));
    Ok(Some(which.into_iter().map(FuncId).zip(made).collect()))
}
