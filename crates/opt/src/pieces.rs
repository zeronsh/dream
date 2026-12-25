use crate::bytes::{Place, place};
use crate::fold::sext;
use crate::moves::{part, shared, special};
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::Arch;
use dream_ir::*;

pub const JOIN_PIECES: Pass = Pass { name: "join-pieces", run: |b| run(b, What::Pieces) };
pub const JOIN_CONSTANTS: Pass = Pass { name: "join-constants", run: |b| run(b, What::Constants) };
pub const JOIN_ZEROS: Pass = Pass { name: "join-zeros", run: |b| run(b, What::Zeros) };

const DEEPEST: usize = 8;
const FAR: i64 = 1 << 62;
const FAR_IN_WORDS: i64 = 1 << 30;
const ROW: u32 = 16;
const LONGEST_RUN: usize = 256;

#[derive(Clone, Copy, PartialEq)]
enum What {
    Pieces,
    Constants,
    Zeros,
}

#[derive(Clone, Copy, PartialEq)]
enum Byte {
    Is(u8),
    Of(Value, u32),
}

struct Store {
    inst: InstId,
    value: Value,
    place: Place,
    at: i64,
    bytes: u32,
}

enum Whole {
    Constant(i64),
    Cut { from: Value, first: u32, bytes: u32, swapped: bool },
    Zeros,
}

fn stored(f: &Function, i: InstId, what: What) -> bool {
    let fits = |ty: Type| if what == What::Zeros { !ty.is_vector() && ty.bytes() <= 8 } else { part(ty) && ty.is_int() };
    matches!(f.insts[i].op, Inst::Store(v, ..) if fits(f.ty(v)))
}

pub fn stores_parts(f: &Function) -> bool {
    several(f, What::Pieces)
}
fn is_zero(f: &Function, v: Value) -> bool {
    f.as_iconst(v) == Some(0) || matches!(f.def_inst(v), Some(Inst::Fconst(_, 0)))
}
pub fn stores_zeros(body: &Body) -> bool {
    let (f, cpu) = (&body.f, body.cx.opts.cpu);
    let has_rows = cpu.arch == Arch::X64 && cpu.vector_bytes() >= ROW && !f.attrs.scalar;
    let zero = |i: &InstId| matches!(f.insts[*i].op, Inst::Store(v, ..) if stored(f, *i, What::Zeros) && is_zero(f, v));
    has_rows && f.blocks.iter().any(|b| (b.cold || body.is_small()) && b.insts.iter().filter(|i| zero(i)).nth(1).is_some())
}
fn several(f: &Function, what: What) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().filter(|i| stored(f, **i, what)).nth(1).is_some())
}

fn run(body: &mut Body, what: What) -> Change {
    let all_small = body.is_small();
    if what == What::Zeros && !stores_zeros(body) || !several(&body.f, what) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let far = if f.attrs.narrow { FAR_IN_WORDS } else { FAR };
    let mut changed = false;
    for &b in &cfg.rpo {
        if what == What::Zeros && !all_small && !f.blocks[b].cold || f.blocks[b].insts.iter().filter(|i| stored(f, **i, what)).nth(1).is_none() {
            continue;
        }
        let mut found = vec![];
        let mut run: Vec<Store> = vec![];
        for i in &f.blocks[b].insts {
            let op = &f.insts[*i].op;
            match *op {
                Inst::Store(value, p, off, ref m) if stored(f, *i, what) && !special(m) && (-far..far).contains(&place(f, p, off).at()) => {
                    let place = place(f, p, off);
                    let same = run.first().is_none_or(|s| s.place == place.beyond(s.at - place.at()));
                    let (at, bytes) = (place.at(), f.ty(value).bytes());
                    if !same || run.len() == LONGEST_RUN || run.iter().any(|s| at < s.at + s.bytes as i64 && s.at < at + bytes as i64) {
                        join(f, &mut run, what, &mut found);
                    }
                    run.push(Store { inst: *i, value, place, at, bytes });
                }
                _ if op.reads_mem() || op.writes_mem() || op.has_effect() => join(f, &mut run, what, &mut found),
                _ => {}
            }
        }
        join(f, &mut run, what, &mut found);
        if found.is_empty() {
            continue;
        }
        changed = true;
        replace(f, b, found);
    }
    Change::insts(changed)
}

fn join(f: &Function, run: &mut Vec<Store>, what: What, found: &mut Vec<(Vec<InstId>, InstId, Whole)>) {
    if run.len() < 2 {
        run.clear();
        return;
    }
    let last = run.last().map(|s| s.inst);
    run.sort_by_key(|s| s.at);
    let mut rest = &run[..];
    while !rest.is_empty() {
        let mut next = 0;
        let mut bytes = 0;
        let mut best = None;
        let most = if what == What::Zeros { ROW } else { 8 };
        while let Some(s) = rest.get(next).filter(|s| s.at == rest[0].at + bytes as i64 && bytes + s.bytes <= most) {
            bytes += s.bytes;
            next += 1;
            if what == What::Zeros {
                if !is_zero(f, s.value) {
                    break;
                }
                best = (bytes == ROW).then_some((next, Whole::Zeros));
            } else if next > 1 && matches!(bytes, 2 | 4 | 8) && let Some(w) = whole(f, &rest[..next], bytes, what == What::Constants) {
                best = Some((next, w));
            }
        }
        let taken = best.as_ref().map_or(1, |b| b.0);
        if let Some((n, w)) = best {
            found.push((rest[..n].iter().map(|s| s.inst).collect(), last.unwrap(), w));
        }
        rest = &rest[taken..];
    }
    run.clear();
}

fn trace(f: &Function, mut v: Value, mut k: u32, all: &mut Vec<Byte>) {
    let last = all.len() + DEEPEST;
    all.push(Byte::Of(v, k));
    while all.len() < last {
        let bytes = f.ty(v).bytes();
        if let Some(c) = f.as_iconst(v) {
            all.push(Byte::Is((c >> (8 * k)) as u8));
            break;
        }
        let Some(op) = f.def_inst(v) else { break };
        let whole = |c: Value| f.as_iconst(c).filter(|c| (0..bytes as i64 * 8).contains(c) && c % 8 == 0).map(|c| c as u32 / 8);
        let zero = Byte::Is(0);
        let step = match op {
            Inst::Cast(CastOp::Trunc, _, a) if f.ty(a).is_int() => Ok((a, k)),
            Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) if f.ty(a) != Type::B1 && k < f.ty(a).bytes() => Ok((a, k)),
            Inst::Cast(CastOp::Zext, _, a) if f.ty(a) != Type::B1 => Err(zero),
            Inst::Bin(BinOp::LShr | BinOp::AShr, a, c) if whole(c).is_some_and(|s| k + s < bytes) => Ok((a, k + whole(c).unwrap())),
            Inst::Bin(BinOp::LShr, _, c) if whole(c).is_some() => Err(zero),
            Inst::Bin(BinOp::Shl, a, c) => match whole(c) {
                Some(s) if s <= k => Ok((a, k - s)),
                Some(_) => Err(zero),
                None => break,
            },
            Inst::Bin(BinOp::And, a, c) => match f.as_iconst(c).map(|m| m >> (8 * k) & 0xff) {
                Some(0xff) => Ok((a, k)),
                Some(0) => Err(zero),
                _ => break,
            },
            Inst::Un(UnOp::Bswap, a) => Ok((a, bytes - 1 - k)),
            _ => break,
        };
        match step {
            Ok((a, at)) => {
                (v, k) = (a, at);
                all.push(Byte::Of(v, k));
            }
            Err(byte) => {
                all.push(byte);
                break;
            }
        }
    }
}

fn whole(f: &Function, stores: &[Store], bytes: u32, constants: bool) -> Option<Whole> {
    if !constants && stores.iter().all(|s| f.as_iconst(s.value).is_some()) {
        return None;
    }
    let mut traces: Vec<Byte> = Vec::with_capacity(4 * bytes as usize);
    let mut ends = [0; 8];
    for (at, (s, k)) in stores.iter().flat_map(|s| (0..s.bytes).map(move |k| (s, k))).enumerate() {
        trace(f, s.value, k, &mut traces);
        ends[at] = traces.len();
    }
    let mut all: [&[Byte]; 8] = std::array::from_fn(|k| &traces[if k == 0 { 0 } else { ends[k - 1].min(ends[k]) }..ends[k]]);
    let all = &mut all[..bytes as usize];
    let known = |b: &&[Byte]| if let Some(Byte::Is(c)) = b.last() { Some(*c) } else { None };
    if all.iter().all(|b| known(b).is_some()) {
        let c = all.iter().rev().fold(0u64, |c, b| c << 8 | known(b).unwrap() as u64);
        return constants.then(|| Whole::Constant(sext(c, 8 * bytes)));
    }
    for swapped in [false, true] {
        if swapped {
            all.reverse();
        }
        let filled = all.iter().position(|b| b.contains(&Byte::Is(0))).unwrap_or(all.len());
        if filled < 2 || filled < all.len() && !matches!(filled, 2 | 4) || all[filled..].iter().any(|b| !b.contains(&Byte::Is(0))) {
            continue;
        }
        for b in all[0] {
            let Byte::Of(from, first) = *b else { continue };
            if first + filled as u32 <= f.ty(from).bytes() && all[..filled].iter().zip(first..).all(|(b, k)| b.contains(&Byte::Of(from, k))) {
                return Some(Whole::Cut { from, first, bytes: filled as u32, swapped });
            }
        }
    }
    None
}

fn replace(f: &mut Function, b: Block, found: Vec<(Vec<InstId>, InstId, Whole)>) {
    let mut gone: FxHashSet<InstId> = FxHashSet::default();
    let mut after: FxHashMap<InstId, Vec<InstId>> = FxHashMap::default();
    let mut new_zeros: Option<(InstId, Value)> = None;
    for (stores, last, whole) in found {
        let span = f.spans[stores[0]];
        let Inst::Store(_, p, off, m) = f.insts[stores[0]].op else { unreachable!() };
        let mem = shared(f, &stores, m.align_log2);
        let bytes = stores.iter().map(|i| if let Inst::Store(v, ..) = f.insts[*i].op { f.ty(v).bytes() } else { 0 }).sum();
        let ty = if bytes > 8 { Type::I64.vec(2) } else { Type::int_of_bytes(bytes) };
        let new = after.entry(last).or_default();
        let mut make = |f: &mut Function, op: Inst, ty: Type| {
            let i = f.make_inst(op, &[ty], span);
            new.push(i);
            f.insts[i].first
        };
        let value = match whole {
            Whole::Constant(c) => make(f, Inst::Iconst(ty, c), ty),
            Whole::Zeros if new_zeros.is_some_and(|(at, _)| at == last) => new_zeros.unwrap().1,
            Whole::Zeros => {
                let c = f.consts.push(vec![0; ROW as usize].into());
                let v = make(f, Inst::Vconst(ty, c), ty);
                new_zeros = Some((last, v));
                v
            }
            Whole::Cut { from, first, bytes, swapped } => {
                let (all, cut) = (f.ty(from), Type::int_of_bytes(bytes));
                let mut v = from;
                if first != 0 {
                    let by = make(f, Inst::Iconst(all, 8 * first as i64), all);
                    v = make(f, Inst::Bin(BinOp::LShr, v, by), all);
                }
                if cut != all {
                    v = make(f, Inst::Cast(CastOp::Trunc, cut, v), cut);
                }
                if cut != ty {
                    v = make(f, Inst::Cast(CastOp::Zext, ty, v), ty);
                }
                if swapped {
                    v = make(f, Inst::Un(UnOp::Bswap, v), ty);
                }
                v
            }
        };
        let store = f.make_inst(Inst::Store(value, p, off, mem), &[], span);
        after.get_mut(&last).unwrap().push(store);
        gone.extend(stores);
    }
    for i in std::mem::take(&mut f.blocks[b].insts) {
        if !gone.contains(&i) {
            f.blocks[b].insts.push(i);
        }
        f.blocks[b].insts.extend(after.remove(&i).into_iter().flatten());
    }
}
