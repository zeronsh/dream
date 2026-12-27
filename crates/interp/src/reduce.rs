use crate::fuzz::Case;
use dream_base::{List, Span};
use dream_ir::*;
use std::time::Instant;

pub fn reduce(c: &Case, until: Instant, fails: &dyn Fn(&Case) -> bool) -> Case {
    let mut r = Reducer { best: c.clone(), fails, budget: 20_000, until };
    if !fails(c) {
        return c.clone();
    }
    loop {
        let before = r.size();
        r.round();
        if r.size() >= before || r.is_spent() {
            return r.best;
        }
    }
}

struct Reducer<'a> {
    best: Case,
    fails: &'a dyn Fn(&Case) -> bool,
    budget: usize,
    until: Instant,
}

type Edit<'e> = &'e dyn Fn(&mut Function) -> bool;

impl Reducer<'_> {
    fn is_spent(&self) -> bool {
        self.budget == 0 || Instant::now() >= self.until
    }
    fn size(&self) -> usize {
        let m = &self.best.module;
        let consts = |f: &Function| f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, Inst::Iconst(_, c) if c != 0)).count();
        let params = |f: &Function| f.blocks.iter().map(|b| b.params.len()).sum::<usize>();
        m.bodies.iter().flatten().map(|f| f.live_insts() * 4 + f.blocks.len() * 4 + consts(f) + params(f) * 2 + f.slots.len()).sum::<usize>() + m.globals.len() + self.best.mem.iter().filter(|b| **b != 0).count()
    }
    fn attempt(&mut self, edit: impl FnOnce(&mut Case) -> bool) -> bool {
        if self.is_spent() {
            return false;
        }
        let mut c = self.best.clone();
        if !edit(&mut c) {
            return false;
        }
        self.budget -= 1;
        if verify::module(&c.module).is_err() || !(self.fails)(&c) {
            return false;
        }
        self.best = c;
        true
    }
    fn on(&mut self, f: FuncId, edit: Edit) -> bool {
        self.attempt(|c| {
            let body = c.module.bodies[f].as_mut().unwrap();
            let ok = edit(body);
            c.module.decls[f].attrs = body.attrs;
            ok
        })
    }
    fn body(&self, f: FuncId) -> Option<&Function> {
        self.best.module.bodies[f].as_ref()
    }

    fn round(&mut self) {
        self.attempt(|c| {
            c.mem.fill(0);
            true
        });
        for w in [256, 64, 8] {
            for k in 0..self.best.mem.len() / w {
                self.attempt(|c| {
                    let s = &mut c.mem[k * w..k * w + w];
                    let any = s.iter().any(|b| *b != 0);
                    s.fill(0);
                    any
                });
            }
        }
        for f in self.best.module.bodies.ids().rev() {
            if self.body(f).is_none_or(|b| b.attrs.grows != 0) {
                continue;
            }
            if f != self.best.entry {
                self.attempt(|c| {
                    c.module.bodies[f] = None;
                    true
                });
                if self.body(f).is_none() {
                    continue;
                }
                self.on(f, &|b| set_return(b, Function::ENTRY, 0));
            }
            self.function(f);
        }
        for g in self.best.module.globals.ids() {
            self.attempt(|c| {
                let d = &mut c.module.globals[g];
                let any = d.data.iter().any(|b| *b != 0);
                d.data.fill(0);
                any && d.relocs.is_empty()
            });
        }
    }

    fn function(&mut self, id: FuncId) {
        self.on(id, &|f| {
            f.compact();
            true
        });
        for b in self.blocks(id) {
            if b.0 as usize >= self.body(id).unwrap().blocks.len() {
                break;
            }
            for n in 0..9 {
                if self.on(id, &|f| jump_only(f, b, n)) {
                    break;
                }
            }
            if self.on(id, &|f| set_return(f, b, usize::MAX)) {
                for keep in [0, 1, 2, 4, 8, 16, 32] {
                    if self.on(id, &|f| set_return(f, b, keep)) {
                        break;
                    }
                }
            }
        }
        self.clean(id);
        for chunk in [64, 16, 4, 1] {
            for b in self.blocks(id) {
                let mut end = self.body(id).unwrap().blocks.raw.get(b.0 as usize).map_or(0, |b| b.insts.len());
                while end > 0 {
                    let start = end.saturating_sub(chunk);
                    self.on(id, &|f| neutralize(f, b, start, end));
                    end = start;
                }
            }
            self.clean(id);
        }
        for b in self.blocks(id) {
            let Some(bd) = self.body(id).unwrap().blocks.get(b) else { break };
            for k in (0..bd.insts.len()).rev() {
                for n in 0..3 {
                    if self.on(id, &|f| forward_operand(f, b, k, n)) {
                        break;
                    }
                }
                self.on(id, &|f| simplify_attrs(f, b, k));
                for n in 0..4 {
                    if self.on(id, &|f| shrink_const(f, b, k, n)) {
                        break;
                    }
                }
            }
        }
        for b in self.blocks(id).into_iter().skip(1) {
            let Some(bd) = self.body(id).unwrap().blocks.get(b) else { break };
            for k in (0..bd.params.len()).rev() {
                self.on(id, &|f| drop_param(f, b, k));
            }
        }
        for b in self.blocks(id) {
            while self.on(id, &|f| merge_jump(f, b)) {}
        }
        self.on(id, &|f| {
            let any = f.sig.params.is_empty() || f.attrs != FuncAttrs::default();
            f.attrs = FuncAttrs { export: f.attrs.export, ..FuncAttrs::default() };
            any
        });
        for k in 0..self.body(id).unwrap().sig.params.len() {
            self.attempt(|c| {
                let p = Param::new(c.module.decls[id].sig.params[k].ty);
                let any = c.module.decls[id].sig.params[k] != p;
                c.module.decls[id].sig.params[k] = p;
                c.module.bodies[id].as_mut().unwrap().sig.params[k] = p;
                any
            });
        }
        self.clean(id);
    }
    fn blocks(&self, id: FuncId) -> Vec<Block> {
        self.body(id).unwrap().blocks.ids().collect()
    }
    fn clean(&mut self, id: FuncId) {
        self.on(id, &|f| {
            remove_dead(f);
            f.compact();
            true
        });
    }
}

fn zero(f: &mut Function, ty: Type) -> InstId {
    let op = if ty.is_vector() {
        Inst::Vconst(ty, f.consts.push(vec![0; ty.bytes() as usize].into()))
    } else if ty.is_float() {
        Inst::Fconst(ty, 0)
    } else {
        Inst::Iconst(ty, 0)
    };
    f.make_inst(op, &[ty], Span::NONE)
}
fn substitute(f: &mut Function, from: Value, to: Value) {
    for i in f.insts.ids() {
        f.map_operands(i, |v| if v == from { to } else { v });
    }
    for b in f.blocks.ids() {
        f.map_term_operands(b, |v| if v == from { to } else { v });
    }
}
fn set_return(f: &mut Function, b: Block, keep: usize) -> bool {
    if b.0 as usize >= f.blocks.len() || matches!(f.blocks[b].term, Term::Ret(_)) && f.blocks[b].insts.len() <= f.sig.rets.len().max(keep) {
        return false;
    }
    if keep != usize::MAX && f.blocks[b].insts.len() <= keep {
        return false;
    }
    f.blocks[b].insts.truncate(keep);
    let mut vals = vec![];
    for ty in f.sig.rets.clone() {
        let i = zero(f, ty);
        f.blocks[b].insts.push(i);
        vals.push(f.insts[i].first);
    }
    let l = f.vals.extend(vals);
    f.blocks[b].term = Term::Ret(l);
    f.compact_if_valid()
}
fn jump_only(f: &mut Function, b: Block, n: usize) -> bool {
    if b.0 as usize >= f.blocks.len() || !matches!(f.blocks[b].term, Term::Br { .. } | Term::Switch { .. } | Term::Invoke { .. }) {
        return false;
    }
    let mut ts = vec![];
    f.successors(b, |t| ts.push(t));
    let Some(&t) = ts.get(n) else { return false };
    let lead = f.blocks[t.block].params.len() - t.args.len();
    let mut args = vec![];
    for k in 0..lead {
        let i = zero(f, f.ty(f.blocks[t.block].params[k]));
        f.blocks[b].insts.push(i);
        args.push(f.insts[i].first);
    }
    args.extend_from_slice(&f.vals[t.args]);
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: t.block, args });
    f.compact_if_valid()
}
fn neutralize(f: &mut Function, b: Block, start: usize, end: usize) -> bool {
    let mut any = false;
    let mut out = f.blocks[b].insts[..start].to_vec();
    for k in start..end {
        let i = f.blocks[b].insts[k];
        let n = f.insts[i];
        if n.op.is_const() {
            out.push(i);
            continue;
        }
        any = true;
        for r in n.results() {
            let z = zero(f, f.ty(r));
            out.push(z);
            let to = f.insts[z].first;
            substitute(f, r, to);
        }
    }
    out.extend_from_slice(&f.blocks[b].insts[end..]);
    f.blocks[b].insts = out;
    any
}
fn forward_operand(f: &mut Function, b: Block, k: usize, n: usize) -> bool {
    let Some(&i) = f.blocks[b].insts.get(k) else { return false };
    let node = f.insts[i];
    if node.count == 0 || node.op.is_const() {
        return false;
    }
    let ty = f.ty(node.first);
    let mut same = vec![];
    f.operands(&node.op, |v| if f.ty(v) == ty { same.push(v) });
    let Some(&to) = same.get(n) else { return false };
    if node.count > 1 {
        return false;
    }
    substitute(f, node.first, to);
    f.blocks[b].insts.remove(k);
    true
}
fn simplify_attrs(f: &mut Function, b: Block, k: usize) -> bool {
    let Some(&i) = f.blocks[b].insts.get(k) else { return false };
    let (Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m)) = &mut f.insts[i].op else { return false };
    let plain = Mem { flags: 0, alias: AliasId::NONE, ..*m };
    let any = plain != *m;
    *m = plain;
    any
}
fn shrink_const(f: &mut Function, b: Block, k: usize, n: usize) -> bool {
    let Some(&i) = f.blocks[b].insts.get(k) else { return false };
    match &mut f.insts[i].op {
        Inst::Iconst(ty, c) => {
            let to = [0, 1, *c / 16, *c / 2][n];
            if to == *c || *c == 0 || *c == 1 || ty.is_ptr() {
                return false;
            }
            *c = to;
            true
        }
        Inst::Fconst(ty, c) if n < 2 => {
            let one = if *ty == Type::F32 { 1f32.to_bits() as u64 } else { 1f64.to_bits() };
            let to = [0, one][n];
            if *c == 0 || *c == one {
                return false;
            }
            *c = to;
            true
        }
        Inst::Vconst(_, c) if n == 0 => {
            let c = *c;
            let any = f.consts[c].iter().any(|b| *b != 0);
            f.consts[c].fill(0);
            any
        }
        _ => false,
    }
}
fn drop_param(f: &mut Function, b: Block, k: usize) -> bool {
    if f.blocks.get(b).is_none_or(|d| k >= d.params.len()) {
        return false;
    }
    let mut lead = 0;
    for p in f.blocks.ids() {
        if let Term::Invoke { ok, err, .. } = f.blocks[p].term {
            for t in [ok, err] {
                if t.block == b {
                    lead = lead.max(f.blocks[b].params.len() - t.args.len());
                }
            }
        }
    }
    if k < lead {
        return false;
    }
    let v = f.blocks[b].params.remove(k);
    for (n, p) in f.blocks[b].params.clone().into_iter().enumerate() {
        f.values[p].def = Def::Param(b, n as u32);
    }
    let total = f.blocks[b].params.len() + 1;
    for p in f.blocks.ids() {
        let mut lists = vec![];
        f.successors(p, |t| if t.block == b { lists.push(t.args) });
        let mut new = lists.iter().map(|l| {
            let mut a = f.vals[*l].to_vec();
            a.remove(k - (total - a.len()));
            a
        }).collect::<Vec<_>>().into_iter();
        let news: Vec<List<Value>> = new.by_ref().map(|a| f.vals.extend(a)).collect();
        let mut it = news.into_iter();
        f.map_targets(p, |t| if t.block == b { Target { block: b, args: it.next().unwrap() } } else { t });
    }
    let z = zero(f, f.ty(v));
    f.blocks[b].insts.insert(0, z);
    let to = f.insts[z].first;
    substitute(f, v, to);
    true
}
fn merge_jump(f: &mut Function, b: Block) -> bool {
    let Some(Term::Jump(t)) = f.blocks.get(b).map(|d| d.term) else { return false };
    let mut preds = 0;
    for p in f.blocks.ids() {
        f.successors(p, |s| preds += (s.block == t.block) as usize);
    }
    if preds != 1 || t.block == b {
        return false;
    }
    let args = f.vals[t.args].to_vec();
    let bd = std::mem::take(&mut f.blocks[t.block]);
    f.blocks[t.block].term = Term::Unreachable;
    f.blocks[b].insts.extend(bd.insts);
    f.blocks[b].term = bd.term;
    f.blocks[b].term_span = bd.term_span;
    for (p, a) in bd.params.iter().zip(args) {
        substitute(f, *p, a);
    }
    true
}
pub fn remove_dead(f: &mut Function) {
    loop {
        let mut used = vec![false; f.values.len()];
        for b in f.blocks.iter() {
            for &i in &b.insts {
                f.operands(&f.insts[i].op, |v| used[v.0 as usize] = true);
            }
            f.term_operands(&b.term, |v| used[v.0 as usize] = true);
        }
        let Function { blocks, insts, .. } = f;
        let mut any = false;
        for b in blocks.iter_mut() {
            b.insts.retain(|i| {
                let n = &insts[*i];
                let keep = n.op.has_effect() || n.results().any(|r| used[r.0 as usize]);
                any |= !keep;
                keep
            });
        }
        if !any {
            return;
        }
    }
}

trait CompactIfValid {
    fn compact_if_valid(&mut self) -> bool;
}
impl CompactIfValid for Function {
    fn compact_if_valid(&mut self) -> bool {
        self.compact();
        true
    }
}
