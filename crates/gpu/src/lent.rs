use crate::places::{Places, Root};
use dream_base::FxHashMap;
use dream_ir::{Def, Function, Inst, Slot, Value};

fn steady(f: &Function, mut p: Value) -> Option<(Value, i32)> {
    let mut at = 0i32;
    loop {
        match f.def_inst(p) {
            Some(Inst::Addr { base, index, disp, .. }) if index.is_none() => {
                at = at.checked_add(disp)?;
                p = base;
            }
            Some(_) => return None,
            None => return matches!(f.values[p].def, Def::Param(Function::ENTRY, _)).then_some((p, at)),
        }
    }
}

pub fn read_in_place(f: &mut Function, rooms: &[Value]) {
    while !f.slots.is_empty() && read_copies_in_place(f, rooms) {}
}

fn read_copies_in_place(f: &mut Function, rooms: &[Value]) -> bool {
    let places = Places::among(f, rooms);
    let slots_of = |p: Value| places.of[p].roots.iter().filter_map(|r| if let Root::Slot(s) = r { Some(*s) } else { None }).collect::<Vec<_>>();
    let mut from: FxHashMap<Slot, Option<(Value, i32)>> = FxHashMap::default();
    let mut written: Vec<Root> = vec![];
    let mut is_lost = false;
    for b in f.blocks.ids() {
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            let to = match op {
                Inst::Store(_, p, ..) | Inst::MaskStore(_, p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MemSet(p, ..) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) => p,
                _ => {
                    if !matches!(op, Inst::Load(..) | Inst::Addr { .. } | Inst::MemEq(..) | Inst::MemCmp(..)) {
                        f.operands(&op, |v| {
                            if f.ty(v).is_ptr() {
                                slots_of(v).into_iter().for_each(|s| _ = from.insert(s, None));
                            }
                        });
                    }
                    continue;
                }
            };
            is_lost |= places.lost[to];
            written.extend(&places.of[to].roots);
            if let Inst::Store(v, ..) = op
                && f.ty(v).is_ptr()
            {
                is_lost = true;
            }
            let whole = match op {
                Inst::MemCopy(d, s, n, _) => match (f.def_inst(d), steady(f, s), f.as_iconst(n)) {
                    (Some(Inst::SlotAddr(slot, 0)), Some(at), Some(n)) if n >= f.slots[slot].size as i64 => Some(at),
                    _ => None,
                },
                _ => None,
            };
            for s in slots_of(to) {
                let old = from.entry(s).or_insert(whole);
                if *old != whole {
                    *old = None;
                }
            }
        }
        f.term_operands(&f.blocks[b].term, |v| {
            if f.ty(v).is_ptr() {
                slots_of(v).into_iter().for_each(|s| _ = from.insert(s, None));
            }
        });
    }
    if is_lost {
        return false;
    }
    from.retain(|_, at| {
        at.is_some_and(|(p, _)| {
            let Def::Param(_, k) = f.values[p].def else { return false };
            !written.contains(&Root::Param(k))
        })
    });
    let copies: Vec<_> = f.blocks.iter().flat_map(|b| &b.insts).copied().filter(|i| matches!(f.insts[*i].op, Inst::MemCopy(d, ..) if matches!(f.def_inst(d), Some(Inst::SlotAddr(s, 0)) if from.contains_key(&s)))).collect();
    if copies.is_empty() {
        return false;
    }
    copies.into_iter().for_each(|i| f.insts[i].op = Inst::Nop);
    for b in f.blocks.ids() {
        for i in f.blocks[b].insts.clone() {
            match f.insts[i].op {
                Inst::SlotAddr(s, o) if let Some(Some((base, at))) = from.get(&s) => f.insts[i].op = Inst::Addr { base: *base, index: Value::NONE, scale: 1, disp: at + o },
                _ => {}
            }
        }
    }
    true
}
