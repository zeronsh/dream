use dream_ir::{Function, Inst, InstId, Slot, Value};

struct Place {
    slot: Slot,
    at: Option<i64>,
}

struct Reach {
    read: Vec<i64>,
    held: Vec<i64>,
}

fn place(f: &Function, mut p: Value) -> Option<Place> {
    let mut at = Some(0);
    loop {
        match f.def_inst(p)? {
            Inst::SlotAddr(slot, o) => return Some(Place { slot, at: at.map(|x| x + o as i64) }),
            Inst::Addr { base, index, disp, .. } => {
                at = at.filter(|_| index.is_none()).map(|x| x + disp as i64);
                p = base;
            }
            _ => return None,
        }
    }
}

impl Reach {
    fn reads(&mut self, f: &Function, p: Value, bytes: Option<i64>) -> bool {
        let Some(Place { slot, at }) = place(f, p) else { return false };
        let to = at.zip(bytes).filter(|(at, n)| *at >= 0 && *n >= 0).map_or(i64::MAX, |(at, n)| if n == 0 { 0 } else { at + n });
        let k = slot.0 as usize;
        let more = to > self.read[k];
        self.read[k] = self.read[k].max(to);
        self.held[k] = self.held[k].max(to);
        more
    }
    fn holds(&mut self, f: &Function, p: Value, bytes: Option<i64>) {
        if let Some(Place { slot, at }) = place(f, p) {
            let k = slot.0 as usize;
            self.held[k] = self.held[k].max(at.zip(bytes).map_or(i64::MAX, |(at, n)| at + n));
        }
    }
    fn wanted(&self, f: &Function, d: Value, n: i64) -> i64 {
        match place(f, d) {
            Some(Place { slot, at: Some(at) }) if at >= 0 && self.read[slot.0 as usize] < i64::MAX => (self.read[slot.0 as usize] - at).clamp(0, n),
            _ => n,
        }
    }
}

pub fn copy_what_is_read(f: &mut Function) {
    let n = f.slots.len();
    let mut r = Reach { read: vec![0; n], held: vec![0; n] };
    let mut copies: Vec<InstId> = vec![];
    for b in f.blocks.iter() {
        for &i in &b.insts {
            match f.insts[i].op {
                Inst::SlotAddr(..) | Inst::Addr { .. } | Inst::Nop => {}
                Inst::Load(ty, p, o, _) => _ = r.reads(f, p, Some(o as i64 + ty.bytes() as i64)),
                Inst::Store(v, p, o, _) => {
                    r.reads(f, v, None);
                    r.holds(f, p, Some(o as i64 + f.ty(v).bytes() as i64));
                }
                Inst::MemCopy(..) => copies.push(i),
                op => f.operands(&op, |v| _ = r.reads(f, v, None)),
            }
        }
        f.term_operands(&b.term, |v| _ = r.reads(f, v, None));
    }
    loop {
        let mut more = false;
        for &i in &copies {
            let Inst::MemCopy(d, s, n, _) = f.insts[i].op else { continue };
            let bytes = f.as_iconst(n).map(|n| r.wanted(f, d, n));
            more |= r.reads(f, s, bytes);
        }
        if !more {
            break;
        }
    }
    for i in copies {
        let Inst::MemCopy(d, s, n, align) = f.insts[i].op else { continue };
        let Some(all) = f.as_iconst(n) else {
            r.holds(f, d, None);
            continue;
        };
        let few = r.wanted(f, d, all);
        r.holds(f, d, Some(few));
        if few == 0 {
            f.insts[i].op = Inst::Nop;
        } else if few < all {
            let ty = f.ty(n);
            let n = f.make_inst(Inst::Iconst(ty, few), &[ty], f.spans[i]);
            let b = f.blocks.ids().find(|b| f.blocks[*b].insts.contains(&i)).unwrap();
            let k = f.blocks[b].insts.iter().position(|x| *x == i).unwrap();
            f.blocks[b].insts.insert(k, n);
            f.insts[i].op = Inst::MemCopy(d, s, f.insts[n].first, align);
        }
    }
    for (k, slot) in f.slots.iter_mut().enumerate() {
        if r.held[k] < slot.size as i64 {
            slot.size = (r.held[k].max(1) as u32).next_multiple_of(1 << slot.align_log2);
        }
    }
}
