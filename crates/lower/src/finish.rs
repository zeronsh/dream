use dream_base::{FxHashMap, IndexVec, List};
use crate::homes::Record;
use dream_ir::*;

pub fn successors(f: &Function, t: &Term, mut each: impl FnMut(Target)) {
    match *t {
        Term::Jump(t) => each(t),
        Term::Br { then, els, .. } => {
            each(then);
            each(els);
        }
        Term::Switch { cases, default, .. } => {
            each(default);
            f.cases[cases].iter().for_each(|c| each(c.1));
        }
        Term::Invoke { ok, err, .. } => {
            each(ok);
            each(err);
        }
        _ => {}
    }
}

struct Finish<'a> {
    f: &'a Function,
    live: Vec<bool>,
    work: Vec<Value>,
    preds: Vec<Vec<(Block, List<Value>)>>,
}

impl Finish<'_> {
    fn mark(&mut self, v: Value) {
        if v.is_some() && !self.live[v.0 as usize] {
            self.live[v.0 as usize] = true;
            self.work.push(v);
        }
    }
    fn drain(&mut self) {
        while let Some(v) = self.work.pop() {
            match self.f.values[v].def {
                Def::Inst(i, _) => {
                    let op = self.f.insts[i].op;
                    if !op.has_effect() {
                        self.operands(&op);
                    }
                }
                Def::Param(b, n) => {
                    for k in 0..self.preds[b.0 as usize].len() {
                        let (_, args) = self.preds[b.0 as usize][k];
                        if !args.is_empty() {
                            self.mark(self.f.vals[args][n as usize]);
                        }
                    }
                }
            }
        }
    }
    fn operands(&mut self, op: &Inst) {
        let f = self.f;
        f.operands(op, |v| self.mark(v));
    }
}

pub fn finish(f: Function, forward: &FxHashMap<Value, Value>, tracked: &mut [Block], homes: &mut Vec<(Value, u32)>) -> Function {
    finish_with(f, forward, tracked, homes, None)
}

pub fn finish_with(mut f: Function, forward: &FxHashMap<Value, Value>, tracked: &mut [Block], homes: &mut Vec<(Value, u32)>, mut record: Option<&mut Record>) -> Function {
    let n = f.blocks.len();
    let resolve = |mut v: Value| {
        while let Some(x) = forward.get(&v) {
            v = *x;
        }
        v
    };
    f.vals.raw.iter_mut().for_each(|v| {
        if v.is_some() {
            *v = resolve(*v)
        }
    });
    for i in 0..f.insts.len() as u32 {
        let i = InstId(i);
        let mut op = f.insts[i].op;
        dream_ir::visit_direct(&mut op, |v| *v = resolve(*v));
        f.insts[i].op = op;
    }
    for b in f.blocks.iter_mut() {
        match &mut b.term {
            Term::Br { cond, .. } => *cond = resolve(*cond),
            Term::Switch { val, .. } => *val = resolve(*val),
            Term::Invoke { callee: Callee::Indirect(v, _), .. } | Term::TailCall(Callee::Indirect(v, _), _) => *v = resolve(*v),
            _ => {}
        }
    }

    skip_empty(&mut f, tracked);

    let mut reach = vec![false; n];
    let mut order = vec![Function::ENTRY];
    reach[0] = true;
    let mut preds: Vec<Vec<(Block, List<Value>)>> = vec![vec![]; n];
    let mut at = 0;
    while at < order.len() {
        let b = order[at];
        at += 1;
        successors(&f, &f.blocks[b].term, |t| {
            preds[t.block.0 as usize].push((b, t.args));
            if !reach[t.block.0 as usize] {
                reach[t.block.0 as usize] = true;
                order.push(t.block);
            }
        });
    }

    let mut s = Finish { f: &f, live: vec![false; f.values.len()], work: vec![], preds };
    for b in &order {
        let d = &f.blocks[*b];
        for i in &d.insts {
            let op = f.insts[*i].op;
            if op.has_effect() {
                s.operands(&op);
            }
        }
        match d.term {
            Term::Br { cond, .. } => s.mark(cond),
            Term::Switch { val, .. } => s.mark(val),
            Term::Ret(l) | Term::Fail(l) => f.vals[l].iter().for_each(|v| s.mark(*v)),
            Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => {
                if let Callee::Indirect(v, _) = callee {
                    s.mark(v);
                }
                f.vals[args].iter().for_each(|v| s.mark(*v));
            }
            _ => {}
        }
    }
    s.drain();
    let (live, preds) = (s.live, s.preds);

    let mut subst: Vec<Value> = vec![Value::NONE; f.values.len()];
    let mut moved: Vec<Value> = vec![];
    let mut absorbed = vec![Block::NONE; n];
    let mut next = vec![Block::NONE; n];
    for (i, reached) in reach.iter().enumerate().skip(1) {
        let b = Block(i as u32);
        if !*reached {
            continue;
        }
        let [(p, args)] = preds[i][..] else { continue };
        if matches!(f.blocks[p].term, Term::Jump(_)) && p != b {
            absorbed[i] = p;
            next[p.0 as usize] = b;
            for (q, a) in f.blocks[b].params.iter().zip(&f.vals[args]) {
                subst[q.0 as usize] = *a;
                moved.push(*q);
            }
        }
    }
    let mut out = Function { sig: f.sig.clone(), attrs: f.attrs, slots: std::mem::take(&mut f.slots), consts: std::mem::take(&mut f.consts), alias: std::mem::take(&mut f.alias), ..Function::default() };
    out.insts = IndexVec::with_capacity(f.insts.len());
    out.values = IndexVec::with_capacity(f.values.len());
    let mut blocks = vec![Block::NONE; n];
    let mut renamed: Vec<Value> = vec![Value::NONE; f.values.len()];
    let heads: Vec<Block> = (0..n as u32).map(Block).filter(|b| reach[b.0 as usize] && absorbed[b.0 as usize].is_none()).collect();
    for b in &heads {
        let nb = out.add_block();
        blocks[b.0 as usize] = nb;
        out.blocks[nb].cold = f.blocks[*b].cold;
        let fixed = *b == Function::ENTRY || matches!(preds[b.0 as usize][..], [(p, _)] if matches!(f.blocks[p].term, Term::Invoke { .. }));
        for p in &f.blocks[*b].params {
            if fixed || live[p.0 as usize] {
                renamed[p.0 as usize] = out.add_param(nb, f.ty(*p));
            }
        }
    }
    let mut results: Vec<Type> = vec![];
    for b in &heads {
        let nb = blocks[b.0 as usize];
        let mut c = *b;
        loop {
            blocks[c.0 as usize] = nb;
            for i in &f.blocks[c].insts {
                let node = f.insts[*i];
                let keep = node.op.has_effect() || node.results().any(|v| live[v.0 as usize]);
                if !keep || node.op == Inst::Nop {
                    continue;
                }
                results.clear();
                results.extend(node.results().map(|v| f.ty(v)));
                let id = out.make_inst(node.op, &results, f.spans[*i]);
                for (o, w) in node.results().zip(out.insts[id].results()) {
                    renamed[o.0 as usize] = w;
                }
                out.blocks[nb].insts.push(id);
                if let Some(r) = &mut record {
                    r.insts.push(r.made.insts[i.0 as usize]);
                }
            }
            match next[c.0 as usize] {
                Block::NONE => break,
                n => c = n,
            }
        }
        out.blocks[nb].term = f.blocks[c].term;
        out.blocks[nb].term_span = f.blocks[c].term_span;
        if let Some(r) = &mut record {
            r.terms.push(r.made.terms.iter().rev().find(|t| t.0 == c).map_or(0, |t| t.1));
        }
    }
    for v in moved {
        renamed[v.0 as usize] = renamed[last(&mut subst, v).0 as usize];
    }
    let name = |v: Value| if v.is_none() { v } else { renamed[v.0 as usize] };
    for i in 0..out.insts.len() as u32 {
        let i = InstId(i);
        let mut op = out.insts[i].op;
        let list = dream_ir::visit_direct(&mut op, |v| *v = name(*v));
        if let Some(l) = list {
            let new = out.vals.extend(f.vals[l].iter().map(|v| name(*v)));
            match &mut op {
                Inst::Call(_, l) | Inst::Syscall(l) => *l = new,
                _ => unreachable!(),
            }
        }
        out.insts[i].op = op;
    }
    for nb in out.blocks.ids() {
        let term = out.blocks[nb].term;
        let target = |vals: &mut dream_base::Pool<Value>, t: Target| {
            let params = &f.blocks[t.block].params;
            let args = vals.extend(params.iter().zip(&f.vals[t.args]).filter(|(p, _)| live[p.0 as usize]).map(|(_, a)| name(*a)));
            Target { block: blocks[t.block.0 as usize], args }
        };
        let vals = &mut out.vals;
        let new = match term {
            Term::Jump(t) => Term::Jump(target(vals, t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond: name(cond), then: target(vals, then), els: target(vals, els), hint },
            Term::Switch { val, cases, default } => {
                let list: Vec<(i64, Target)> = f.cases[cases].iter().map(|(k, t)| (*k, target(vals, *t))).collect();
                Term::Switch { val: name(val), cases: out.cases.extend(list), default: target(vals, default) }
            }
            Term::Ret(l) => Term::Ret(vals.extend(f.vals[l].iter().map(|v| name(*v)))),
            Term::Fail(l) => Term::Fail(vals.extend(f.vals[l].iter().map(|v| name(*v)))),
            Term::TailCall(c, l) => Term::TailCall(callee(c, name), vals.extend(f.vals[l].iter().map(|v| name(*v)))),
            Term::Invoke { callee: c, args, ok, err } => Term::Invoke {
                callee: callee(c, name),
                args: vals.extend(f.vals[args].iter().map(|v| name(*v))),
                ok: target(vals, ok),
                err: target(vals, err),
            },
            t => t,
        };
        out.blocks[nb].term = new;
    }
    for h in homes.iter_mut() {
        h.0 = name(resolve(h.0));
    }
    homes.retain(|h| h.0.is_some());
    for t in tracked {
        *t = if reach[t.0 as usize] { blocks[t.0 as usize] } else { Block::NONE };
    }
    let slots = drop_slots(&mut out);
    if let (Some(r), Some(map)) = (record, slots) {
        r.homes.retain_mut(|h| {
            h.slot = map[h.slot.0 as usize];
            h.slot.is_some()
        });
    }
    out
}
fn last(next: &mut [Value], v: Value) -> Value {
    let mut end = v;
    while next[end.0 as usize].is_some() {
        end = next[end.0 as usize];
    }
    let mut v = v;
    while v != end {
        v = std::mem::replace(&mut next[v.0 as usize], end);
    }
    end
}
fn callee(c: Callee, name: impl Fn(Value) -> Value) -> Callee {
    match c {
        Callee::Indirect(v, s) => Callee::Indirect(name(v), s),
        c => c,
    }
}

pub fn drop_slots(f: &mut Function) -> Option<Vec<Slot>> {
    let mut used = vec![false; f.slots.len()];
    for i in f.insts.iter() {
        if let Inst::SlotAddr(s, _) = i.op {
            used[s.0 as usize] = true;
        }
    }
    if used.iter().all(|u| *u) {
        return None;
    }
    let mut map = vec![Slot::NONE; used.len()];
    let old = std::mem::take(&mut f.slots);
    for (i, s) in old.iter().enumerate() {
        if used[i] {
            map[i] = f.slots.push(*s);
        }
    }
    for i in f.insts.iter_mut() {
        if let Inst::SlotAddr(s, _) = &mut i.op {
            *s = map[s.0 as usize];
        }
    }
    Some(map)
}

fn skip_empty(f: &mut Function, fixed: &[Block]) {
    let mut kept = vec![false; f.blocks.len()];
    fixed.iter().filter(|b| b.is_some()).for_each(|b| kept[b.0 as usize] = true);
    let through = |f: &Function, mut t: Target| {
        for _ in 0..8 {
            let b = &f.blocks[t.block];
            match b.term {
                Term::Jump(n) if b.insts.is_empty() && b.params.is_empty() && n.block != t.block && !kept[t.block.0 as usize] => t = n,
                _ => break,
            }
        }
        t
    };
    for i in 0..f.blocks.len() as u32 {
        let b = Block(i);
        let new = match f.blocks[b].term {
            Term::Jump(t) => Term::Jump(through(f, t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond, then: through(f, then), els: through(f, els), hint },
            Term::Switch { val, cases, default } => {
                for k in cases.range() {
                    let t = f.cases.raw[k].1;
                    f.cases.raw[k].1 = through(f, t);
                }
                Term::Switch { val, cases, default: through(f, default) }
            }
            t => t,
        };
        f.blocks[b].term = new;
    }
}
