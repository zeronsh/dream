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
