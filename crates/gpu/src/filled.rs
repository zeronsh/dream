use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Function, Inst, InstId, Slot, Target, Term, Value};

const MOST_VALUES: usize = 64;

#[derive(Clone, Copy)]
struct At {
    slot: Slot,
    index: Value,
    scale: i64,
    disp: i64,
}

#[derive(Clone, Copy)]
struct Touch {
    block: Block,
    order: usize,
    at: At,
    bytes: i64,
    stores: bool,
}

fn at(f: &Function, mut p: Value, off: i64) -> Option<At> {
    let (mut index, mut scale, mut disp) = (Value::NONE, 1, off);
    loop {
        match f.def_inst(p)? {
            Inst::SlotAddr(slot, o) => return Some(At { slot, index, scale, disp: disp + o as i64 }),
            Inst::Addr { base, index: i, scale: s, disp: d } => {
                if i.is_some() {
                    if index.is_some() {
                        return None;
                    }
                    (index, scale) = (i, s as i64);
                }
                (p, disp) = (base, disp + d as i64);
            }
            _ => return None,
        }
    }
}

fn root(f: &Function, mut p: Value) -> Option<Slot> {
    loop {
        match f.def_inst(p)? {
            Inst::SlotAddr(slot, _) => return Some(slot),
            Inst::Addr { base, .. } => p = base,
            _ => return None,
        }
    }
}

fn narrow(f: &Function, mut v: Value) -> Value {
    while let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(v) {
        v = x;
    }
    v
}

fn moved(f: &Function, v: Value) -> Option<(Value, i64)> {
    let bits = 64 - f.ty(v).scalar_bits();
    let known = |k: Value| f.as_iconst(k).map(|k| k << bits >> bits);
    match f.def_inst(v)? {
        Inst::Bin(BinOp::Add, x, k) => known(k).map(|k| (x, k)),
        Inst::Bin(BinOp::Sub, x, k) => known(k).map(|k| (x, k.wrapping_neg())),
        _ => None,
    }
}

struct Stack<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
    touches: &'a [Touch],
    load: Touch,
}

impl Stack<'_> {
    fn is_some(&self, v: Value, here: Block) -> bool {
        let f = self.f;
        self.cfg.rpo.iter().any(|&b| {
            let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return false };
            let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond) else { return false };
            let is = |v: Value, k: i64| f.as_iconst(v) == Some(k);
            let holds = |t: Target, o: Target| t.block != o.block && self.cfg.preds[t.block].len() == 1 && self.cfg.dominates(t.block, here);
            let (yes, no) = match cc {
                _ if x != v => return cc == Cc::Ult && y == v && is(x, 0) && holds(then, els),
                Cc::Eq if is(y, 0) => (false, true),
                Cc::Ne | Cc::Ugt if is(y, 0) => (true, false),
                Cc::Ult if is(y, 1) => (false, true),
                Cc::Uge if is(y, 1) => (true, false),
                _ => return false,
            };
            yes && holds(then, els) || no && holds(els, then)
        })
    }
    fn is_written(&self, v: Value, block: Block, order: usize) -> bool {
        let from = self.load.at.disp.rem_euclid(self.load.at.scale);
        self.touches.iter().any(|t| {
            let own = t.at.disp.div_euclid(t.at.scale) == 0 && t.at.disp <= from && t.at.disp + t.bytes >= from + self.load.bytes;
            let before = if t.block == block { t.order < order } else { self.cfg.dominates(t.block, block) };
            t.stores && t.at.scale == self.load.at.scale && t.at.index.is_some() && narrow(self.f, t.at.index) == v && own && before
        })
    }
    fn lies_below(&self, v: Value, block: Block, order: usize, seen: &mut Vec<(Value, Block)>) -> bool {
        let f = self.f;
        let v = narrow(f, v);
        if f.as_iconst(v) == Some(0) || seen.contains(&(v, block)) {
            return true;
        }
        if seen.len() == MOST_VALUES {
            return false;
        }
        seen.push((v, block));
        if let Def::Param(b, k) = f.values[v].def {
            return b != Function::ENTRY
                && self.cfg.preds[b].iter().all(|p| {
                    let mut all = true;
                    f.successors(*p, |t| all &= t.block != b || self.lies_below(f.vals[t.args][k as usize], *p, usize::MAX, seen));
                    all
                });
        }
        match moved(f, v) {
            Some((x, 1)) => self.is_written(narrow(f, x), block, order) && self.lies_below(x, block, order, seen),
            Some((x, -1)) => self.is_some(x, block) && self.lies_below(x, block, order, seen),
            _ => match f.def_inst(v) {
                Some(Inst::Select(_, a, b)) => self.lies_below(a, block, order, seen) && self.lies_below(b, block, order, seen),
                _ => false,
            },
        }
    }
    fn is_filled(&self) -> bool {
        let Touch { at, bytes, block, order, .. } = self.load;
        if at.index.is_none() || at.disp.rem_euclid(at.scale) + bytes > at.scale {
            return false;
        }
        let index = narrow(self.f, at.index);
        let (x, k) = match at.disp.div_euclid(at.scale) {
            0 => moved(self.f, index).unwrap_or((index, 0)),
            k => (index, k),
        };
        k == -1 && self.is_some(x, block) && self.lies_below(x, block, order, &mut vec![])
    }
}

pub fn leave_out_what_is_written_first(f: &mut Function) {
    if f.slots.is_empty() {
        return;
    }
    let mut touches: Vec<Touch> = vec![];
    let mut set: Vec<(Slot, InstId)> = vec![];
    let mut lost: Vec<Slot> = vec![];
    for b in f.blocks.ids() {
        for (order, i) in f.blocks[b].insts.iter().enumerate() {
            let op = f.insts[*i].op;
            let mut lose = |p: Value| lost.extend(root(f, p));
            let (p, off, ty, stores) = match op {
                Inst::Load(ty, p, off, _) => (p, off, ty, false),
                Inst::Store(v, p, off, _) => {
                    lose(v);
                    (p, off, f.ty(v), true)
                }
                Inst::MemSet(p, _, n, _) if let (Some(Inst::SlotAddr(s, 0)), Some(_)) = (f.def_inst(p), f.as_iconst(n)) => {
                    set.push((s, *i));
                    continue;
                }
                Inst::Addr { .. } => continue,
                op => {
                    f.operands(&op, |v| {
                        if f.ty(v).is_ptr() {
                            lose(v);
                        }
                    });
                    continue;
                }
            };
            match at(f, p, off as i64) {
                Some(at) => touches.push(Touch { block: b, order, at, bytes: ty.bytes() as i64, stores }),
                None => lose(p),
            }
        }
        f.term_operands(&f.blocks[b].term, |v| lost.extend(root(f, v)));
    }
    if set.is_empty() {
        return;
    }
    let cfg = Cfg::compute(f);
    set.retain(|(s, _)| {
        let own: Vec<Touch> = touches.iter().filter(|t| t.at.slot == *s).copied().collect();
        !lost.contains(s) && own.iter().filter(|t| !t.stores).all(|t| Stack { f, cfg: &cfg, touches: &own, load: *t }.is_filled())
    });
    set.into_iter().for_each(|(_, i)| f.insts[i].op = Inst::Nop);
}
