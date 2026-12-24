use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{Cc, Function, Inst, InstId, Mem, Slot, Type, Value};
use dream_opt::loops::edit::Emit;

const MOST_WORDS: i64 = 4;
const WORD: i64 = 4;

struct Place {
    slot: Slot,
    at: i64,
    by: Option<(Value, i64)>,
}

fn place(f: &Function, mut p: Value) -> Option<Place> {
    let (mut at, mut by) = (0i64, None);
    loop {
        match f.def_inst(p)? {
            Inst::SlotAddr(slot, o) => return Some(Place { slot, at: at + o as i64, by }),
            Inst::Addr { base, index, scale, disp } => {
                if index.is_some() {
                    if by.is_some() {
                        return None;
                    }
                    by = Some((index, scale as i64));
                }
                at += disp as i64;
                p = base;
            }
            _ => return None,
        }
    }
}

fn is_word(ty: Type) -> bool {
    matches!(ty, Type::I32 | Type::F32)
}

fn fits(f: &Function, p: &Place) -> bool {
    let size = f.slots[p.slot].size as i64;
    size <= MOST_WORDS * WORD && size % WORD == 0 && p.at % WORD == 0 && match p.by {
        Some((_, scale)) => scale == WORD && p.at >= 0 && p.at < size,
        None => p.at >= 0 && p.at + WORD <= size,
    }
}

pub fn choose_among_few(f: &mut Function) {
    let mut kinds: FxHashMap<Slot, Type> = FxHashMap::default();
    let mut out: FxHashSet<Slot> = FxHashSet::default();
    let mut sites: Vec<(InstId, Slot)> = vec![];
    for b in f.blocks.iter() {
        let mut lost: Vec<Value> = vec![];
        for &i in &b.insts {
            let (ty, p, o, m) = match f.insts[i].op {
                Inst::Addr { .. } | Inst::SlotAddr(..) | Inst::Valid(..) => continue,
                Inst::Load(ty, p, o, m) => (ty, p, o, m),
                Inst::Store(v, p, o, m) => {
                    lost.push(v);
                    (f.ty(v), p, o, m)
                }
                op => {
                    f.operands(&op, |v| lost.push(v));
                    continue;
                }
            };
            let Some(mut x) = place(f, p) else { continue };
            x.at += o as i64;
            if m.has(Mem::VOLATILE) || !is_word(ty) || !fits(f, &x) || *kinds.entry(x.slot).or_insert(ty) != ty {
                out.insert(x.slot);
            } else if x.by.is_some() {
                sites.push((i, x.slot));
            }
        }
        f.term_operands(&b.term, |v| lost.push(v));
        out.extend(lost.into_iter().filter_map(|v| place(f, v)).map(|p| p.slot));
    }
    sites.retain(|(_, s)| !out.contains(s));
    if sites.is_empty() {
        return;
    }
    let sites: FxHashSet<InstId> = sites.into_iter().map(|s| s.0).collect();
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    for b in f.blocks.ids() {
        if !f.blocks[b].insts.iter().any(|i| sites.contains(i)) {
            continue;
        }
        let mut all = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            if !sites.contains(&i) {
                all.push(i);
                continue;
            }
            let (op, was) = (f.insts[i].op, f.insts[i].first);
            let mut e = Emit::new(f, Span::NONE);
            let (Inst::Load(_, p, o, _) | Inst::Store(_, p, o, _)) = op else { unreachable!() };
            let mut x = place(e.f, p).unwrap();
            x.at += o as i64;
            let (by, _) = x.by.unwrap();
            let words = e.f.slots[x.slot].size as i64 / WORD;
            let index = e.f.ty(by);
            let first = x.at / WORD;
            let mut chosen = None;
            for k in (first..words).rev() {
                let here = e.ins(Inst::SlotAddr(x.slot, (k * WORD) as i32));
                let ty = if let Inst::Load(ty, ..) = op { ty } else { kinds[&x.slot] };
                let held = e.ins(Inst::Load(ty, here, 0, Mem::natural(ty)));
                let is_this = |e: &mut Emit| {
                    let k = e.ins(Inst::Iconst(index, k - first));
                    e.ins(Inst::Cmp(Cc::Eq, by, k))
                };
                match op {
                    Inst::Store(v, ..) => {
                        let c = is_this(&mut e);
                        let v = e.ins(Inst::Select(c, v, held));
                        _ = e.ins(Inst::Store(v, here, 0, Mem::natural(ty)));
                    }
                    _ => {
                        chosen = Some(match chosen {
                            None => held,
                            Some(rest) => {
                                let c = is_this(&mut e);
                                e.ins(Inst::Select(c, held, rest))
                            }
                        })
                    }
                }
            }
            all.extend(e.out);
            if let Some(v) = chosen {
                now.insert(was, v);
            }
        }
        f.blocks[b].insts = all;
    }
    let to = |mut v: Value| {
        while let Some(x) = now.get(&v) {
            v = *x;
        }
        v
    };
    for b in f.blocks.ids() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(b, to);
    }
}
