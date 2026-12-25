use super::factors::rebuild;
use super::vector::turned;
use crate::expand::splat_bits;
use dream_base::FxHashMap;
use dream_ir::*;

const ROUNDS: u32 = 10;
const WHOLE: u32 = 16;

type Place = (Value, u32);

struct Moved {
    sources: Vec<Value>,
    lanes: Vec<u8>,
}

pub fn in_one_move(f: &Function) -> Option<Function> {
    let mut found: FxHashMap<InstId, Moved> = FxHashMap::default();
    for b in f.blocks.iter() {
        for &i in &b.insts {
            if let Some(m) = moved_at_once(f, i) {
                found.insert(i, m);
            }
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut f = f.clone();
    rebuild(&mut f, |e, i| {
        let Some(m) = found.get(&i) else { return };
        let ty = e.f.ty(e.f.insts[i].first);
        let kept = m.sources.len() == 1 && m.lanes.iter().enumerate().all(|(k, l)| *l as usize == k);
        if kept && e.f.ty(m.sources[0]) != ty {
            e.f.insts[i].op = Inst::Cast(CastOp::Bitcast, ty, m.sources[0]);
            return;
        }
        let bytes = Type::I8.vec(WHOLE);
        let mut as_bytes = |v: Value| if e.f.ty(v) == bytes { v } else { e.cast(CastOp::Bitcast, bytes, v) };
        let x = as_bytes(m.sources[0]);
        let y = m.sources.get(1).map_or(x, |v| as_bytes(*v));
        let lanes = e.f.consts.push(m.lanes.clone().into());
        e.f.insts[i].op = if ty == bytes {
            Inst::Shuffle(x, y, lanes)
        } else {
            let v = e.ins(Inst::Shuffle(x, y, lanes));
            Inst::Cast(CastOp::Bitcast, ty, v)
        };
    });
    Some(f)
}

fn moved_at_once(f: &Function, i: InstId) -> Option<Moved> {
    let Inst::Shuffle(..) = f.insts[i].op else { return None };
    let r = f.insts[i].first;
    let whole = |v: Value| f.ty(v).bytes() == WHOLE && f.ty(v).scalar() != Type::B1;
    if !whole(r) {
        return None;
    }
    let mut places: Vec<Place> = (0..WHOLE).map(|k| came_from(f, (r, k))).collect::<Option<_>>()?;
    let mut crossed = false;
    let mut best = None;
    for _ in 0..ROUNDS {
        let mut sources: Vec<Value> = vec![];
        for (v, _) in &places {
            if !sources.contains(v) {
                sources.push(*v);
            }
        }
        if crossed
            && sources.len() <= 2
            && sources.iter().all(|v| whole(*v))
            && let wanted = places.iter().map(|p| ((p.0 != sources[0]) as u32, p.1)).collect::<Vec<_>>()
            && (sources.len() == 1 && wanted.iter().enumerate().all(|(k, w)| w.1 == k as u32) || turned(&wanted, WHOLE).is_some())
        {
            best = Some(Moved { lanes: wanted.iter().map(|w| (w.0 * WHOLE + w.1) as u8).collect(), sources: sources.clone() });
        }
        let mut advanced = false;
        for v in sources {
            let before: Option<Vec<Place>> = places.iter().filter(|p| p.0 == v).map(|p| came_from(f, *p)).collect();
            let Some(before) = before else { continue };
            places.iter_mut().filter(|p| p.0 == v).zip(before).for_each(|(p, b)| *p = b);
            crossed |= matches!(f.def_inst(v), Some(Inst::Shuffle(..)));
            advanced = true;
        }
        if !advanced {
            break;
        }
    }
    best
}

fn came_from(f: &Function, (v, byte): Place) -> Option<Place> {
    let ty = f.ty(v);
    let size = ty.scalar_bytes();
    match f.def_inst(v)? {
        Inst::Shuffle(a, b, m) if ty.scalar() != Type::B1 => {
            let lanes = f.ty(a).lanes();
            let lane = f.consts[m][(byte / size) as usize] as u32;
            Some((if lane < lanes { a } else { b }, lane % lanes * size + byte % size))
        }
        Inst::Cast(CastOp::Bitcast, _, x) if f.ty(x).bytes() == ty.bytes() && f.ty(x).is_vector() && f.ty(x).scalar() != Type::B1 && ty.scalar() != Type::B1 => Some((x, byte)),
        Inst::Bin(o @ (BinOp::Shl | BinOp::LShr | BinOp::AShr), x, k) if ty.is_vector() && ty.scalar() != Type::B1 => {
            let k = splat_bits(f, k)? as u32 & (ty.scalar_bits() - 1);
            let at = if o == BinOp::Shl { (byte % size).checked_sub(k / 8)? } else { byte % size + k / 8 };
            (k % 8 == 0 && at < size).then_some((x, byte / size * size + at))
        }
        _ => None,
    }
}

pub fn narrow_sizes(f: &Function) -> Option<Function> {
    let found: Vec<InstId> = f.blocks.iter().flat_map(|b| &b.insts).copied().filter(|i| widened_size(f, *i).is_some()).collect();
    if found.is_empty() {
        return None;
    }
    let mut f = f.clone();
    let mut sizes: FxHashMap<Value, (Block, Value)> = FxHashMap::default();
    rebuild(&mut f, |e, i| {
        let Some((to, x)) = widened_size(e.f, i) else { return };
        let (from, part) = match e.f.def_inst(x) {
            Some(Inst::Shuffle(w, _, m)) if e.f.ty(w).bytes() == WHOLE && e.f.consts[m].iter().all(|l| (*l as u32) < e.f.ty(w).lanes()) => (w, Some(m)),
            _ => (x, None),
        };
        let mut size = match sizes.get(&from) {
            Some((b, v)) if *b == e.cur => *v,
            _ => e.un(UnOp::Abs, from),
        };
        sizes.insert(from, (e.cur, size));
        if let Some(m) = part {
            size = e.ins(Inst::Shuffle(size, size, m));
        }
        e.f.insts[i].op = Inst::Cast(CastOp::Zext, to, size);
    });
    Some(f)
}
fn widened_size(f: &Function, i: InstId) -> Option<(Type, Value)> {
    let Inst::Un(UnOp::Abs, v) = f.insts[i].op else { return None };
    match f.def_inst(v)? {
        Inst::Cast(CastOp::Sext, to, x) if to.is_vector() && f.ty(x).scalar() != Type::B1 => Some((to, x)),
        _ => None,
    }
}

pub struct Third {
    pub loads: [(InstId, Value); 3],
    pub place: (Value, i32),
    pub log2: u32,
    pub which: usize,
}
pub fn third(f: &Function, v: Value) -> Option<Third> {
    let is_moved = |v: Value| matches!(f.def_inst(v), Some(Inst::Shuffle(..) | Inst::Cast(CastOp::Bitcast, ..)));
    if f.ty(v).bytes() != WHOLE || f.ty(v).scalar() == Type::B1 || !matches!(f.def_inst(v), Some(Inst::Shuffle(..))) {
        return None;
    }
    let mut loads: Vec<(i32, InstId, Value)> = vec![];
    let mut base = Value::NONE;
    let mut places = [(Value::NONE, 0); WHOLE as usize];
    for (k, to) in places.iter_mut().enumerate() {
        let mut at = (v, k as u32);
        for _ in 0..ROUNDS {
            match is_moved(at.0).then(|| came_from(f, at)).flatten() {
                Some(before) => at = before,
                None => break,
            }
        }
        *to = at;
        if loads.iter().any(|l| l.2 == at.0) {
            continue;
        }
        let Def::Inst(i, _) = f.values[at.0].def else { return None };
        let Inst::Load(ty, p, off, m) = f.insts[i].op else { return None };
        if loads.len() == 3 || ty.bytes() != WHOLE || ty.scalar() == Type::B1 || m.has(Mem::VOLATILE | Mem::ONCE) || base != p && !loads.is_empty() {
            return None;
        }
        base = p;
        loads.push((off, i, at.0));
    }
    loads.sort_unstable_by_key(|l| l.0);
    let [a, b, c] = loads[..] else { return None };
    if a.0.checked_add(WHOLE as i32) != Some(b.0) || b.0.checked_add(WHOLE as i32) != Some(c.0) || [b, c].iter().any(|l| f.ty(l.2) != f.ty(a.2)) {
        return None;
    }
    let lane = f.ty(a.2).scalar_bytes().ilog2();
    let at = |(v, byte): Place| (v == b.2) as u32 * WHOLE + (v == c.2) as u32 * 2 * WHOLE + byte;
    let first = at(places[0]);
    let log2 = (lane..3).rev().find(|s| first >> s < 3 && places.iter().enumerate().all(|(k, p)| at(*p) == from_a_third(k as u32, *s, first >> s)))?;
    Some(Third { loads: [(a.1, a.2), (b.1, b.2), (c.1, c.2)], place: (base, a.0), log2, which: (first >> log2) as usize })
}
fn from_a_third(byte: u32, log2: u32, which: u32) -> u32 {
    ((3 * (byte >> log2) + which) << log2) + (byte & ((1 << log2) - 1))
}

pub fn joined_thirds(f: &Function, parts: [Value; 3], is_own: impl Fn(Value) -> bool) -> Option<([Value; 3], u32)> {
    let is_moved = |v: Value| is_own(v) && matches!(f.def_inst(v), Some(Inst::Shuffle(..) | Inst::Cast(CastOp::Bitcast, ..)));
    let whole = |v: Value| f.ty(v).bytes() == WHOLE && f.ty(v).scalar() != Type::B1;
    if !parts.iter().all(|v| whole(*v) && is_moved(*v)) {
        return None;
    }
    let mut places = [(Value::NONE, 0); 3 * WHOLE as usize];
    for (k, to) in places.iter_mut().enumerate() {
        let mut at = (parts[k / WHOLE as usize], k as u32 % WHOLE);
        for _ in 0..ROUNDS {
            match is_moved(at.0).then(|| came_from(f, at)).flatten() {
                Some(before) => at = before,
                None => break,
            }
        }
        *to = at;
    }
    (0..=3).rev().find_map(|log2| {
        let all = [0, 1, 2].map(|k: usize| places[k << log2].0);
        let fits = |(k, p): (usize, &Place)| {
            let lane = k as u32 >> log2;
            *p == (all[lane as usize % 3], (lane / 3 << log2) + (k as u32 & ((1 << log2) - 1)))
        };
        (all.iter().all(|v| whole(*v)) && places.iter().enumerate().all(fits)).then_some((all, log2))
    })
}

pub fn thirds_together(f: &Function) -> Option<Function> {
    let mut found: Vec<(InstId, Third, [Value; 3])> = vec![];
    for b in f.blocks.iter() {
        let mut open: Vec<(u32, usize, InstId, Third, [Value; 3])> = vec![];
        let mut writes = 0;
        let mut seen: FxHashMap<InstId, u32> = FxHashMap::default();
        for &i in &b.insts {
            let op = &f.insts[i].op;
            writes += op.writes_mem() as u32;
            if matches!(op, Inst::Load(ty, ..) if ty.bytes() == WHOLE) {
                seen.insert(i, writes);
            }
            if seen.len() < 3 {
                continue;
            }
            let v = f.insts[i].first;
            let Some(t) = matches!(op, Inst::Shuffle(..)).then(|| third(f, v)).flatten() else { continue };
            if t.loads.iter().any(|l| seen.get(&l.0) != Some(&writes)) {
                continue;
            }
            match open.iter_mut().find(|o| o.3.loads == t.loads && o.3.log2 == t.log2) {
                Some(o) if o.4[t.which].is_none() => {
                    o.4[t.which] = v;
                    o.1 += 1;
                }
                Some(_) => {}
                None => {
                    let mut all = [Value::NONE; 3];
                    all[t.which] = v;
                    open.push((writes, 1, i, t, all));
                }
            }
        }
        found.extend(open.into_iter().filter(|o| o.1 == 3).map(|o| (o.2, o.3, o.4)));
    }
    if found.is_empty() {
        return None;
    }
    let mut f = f.clone();
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    rebuild(&mut f, |e, i| {
        let Some((_, t, all)) = found.iter().find(|g| g.0 == i) else { return };
        let ty = e.f.ty(t.loads[0].1);
        let (size, lanes) = (ty.scalar_bytes(), ty.lanes());
        for (which, v) in all.iter().enumerate() {
            let from = |k: u32| from_a_third(k * size, t.log2, which as u32) / size;
            let first: Vec<u8> = (0..lanes).map(|k| if from(k) < 2 * lanes { from(k) as u8 } else { 0 }).collect();
            let last: Vec<u8> = (0..lanes).map(|k| if from(k) < 2 * lanes { k as u8 } else { (from(k) - lanes) as u8 }).collect();
            let (first, last) = (e.f.consts.push(first.into()), e.f.consts.push(last.into()));
            let part = e.ins(Inst::Shuffle(t.loads[0].1, t.loads[1].1, first));
            let mut out = e.ins(Inst::Shuffle(part, t.loads[2].1, last));
            if e.f.ty(*v) != ty {
                out = e.cast(CastOp::Bitcast, e.f.ty(*v), out);
            }
            now.insert(*v, out);
        }
    });
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| now.get(&v).copied().unwrap_or(v));
        }
        f.map_term_operands(b, |v| now.get(&v).copied().unwrap_or(v));
    }
    Some(f)
}
