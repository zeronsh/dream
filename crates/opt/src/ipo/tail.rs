use crate::alias::{Pointers, Root};
use crate::edit::Emitter;
use crate::fold;
use crate::ipo::summarize::classify;
use crate::pm::{Body, Change, Pass};
use dream_asm::Template;
use dream_base::{FxHashMap, List, Span};
use dream_ir::claims::Claims;
use dream_ir::*;

pub const TAIL_RECURSION: Pass = Pass { name: "tail-recursion", run: loop_back };
pub const TAIL_CALLS: Pass = Pass { name: "tail-calls", run: form };

const MAX_HOPS: u32 = 3;

#[derive(Clone, Copy, PartialEq)]
enum Sum {
    Plain(BinOp),
    Checked(Span),
}

#[derive(Clone)]
struct Pending {
    sum: Sum,
    others: Vec<Value>,
    adds: Vec<InstId>,
}

struct Site {
    block: Block,
    callee: Callee,
    args: List<Value>,
    pending: Option<Pending>,
}

fn hands_back(f: &Function, b: Block, results: &mut FxHashMap<Value, usize>, n: usize, fails: bool, hops: u32) -> bool {
    match f.blocks[b].term {
        Term::Ret(l) if !fails => exactly(f, l, results, n),
        Term::Fail(l) if fails => exactly(f, l, results, n),
        Term::Jump(t) => enters(f, t, 0, results, n, fails, hops),
        _ => false,
    }
}
fn exactly(f: &Function, l: List<Value>, results: &FxHashMap<Value, usize>, n: usize) -> bool {
    l.len() == n && f.vals[l].iter().enumerate().all(|(k, v)| results.get(v) == Some(&k))
}
fn enters(f: &Function, t: Target, lead: usize, results: &mut FxHashMap<Value, usize>, n: usize, fails: bool, hops: u32) -> bool {
    let to = &f.blocks[t.block];
    if hops == 0 || !to.insts.is_empty() {
        return false;
    }
    for k in 0..to.params.len() {
        let result = if k < lead { Some(k) } else { results.get(&f.vals[t.args][k - lead]).copied() };
        match result {
            Some(r) => results.insert(to.params[k], r),
            None => results.remove(&to.params[k]),
        };
    }
    hands_back(f, t.block, results, n, fails, hops - 1)
}

fn site(f: &Function, m: &Module, b: Block) -> Option<Site> {
    let returns_alike = |c: Callee| {
        let s = m.callee_sig(c);
        s.rets == f.sig.rets && s.errs == f.sig.errs && s.conv == f.sig.conv && !matches!(c, Callee::Func(g) if Template::is_name(&m.decls[g].name))
    };
    let bd = &f.blocks[b];
    match bd.term {
        Term::TailCall(callee, args) => Some(Site { block: b, callee, args, pending: None }),
        Term::Invoke { callee, args, ok, err, .. } => {
            let (rets, errs) = (f.sig.rets.len(), f.sig.errs.as_ref()?.len());
            let tail = returns_alike(callee) && enters(f, ok, rets, &mut FxHashMap::default(), rets, false, MAX_HOPS) && enters(f, err, errs, &mut FxHashMap::default(), errs, true, MAX_HOPS);
            tail.then_some(Site { block: b, callee, args, pending: None })
        }
        Term::Ret(_) | Term::Jump(_) => {
            let node = &f.insts[*bd.insts.last()?];
            let Inst::Call(callee, args) = node.op else { return combined(f, b).filter(|s| returns_alike(s.callee)) };
            let mut results = node.results().enumerate().map(|(k, v)| (v, k)).collect();
            (returns_alike(callee) && hands_back(f, b, &mut results, node.count as usize, false, MAX_HOPS)).then_some(Site { block: b, callee, args, pending: None })
        }
        _ => None,
    }
}

fn combined(f: &Function, b: Block) -> Option<Site> {
    let (last, before) = f.blocks[b].insts.split_last()?;
    let sum = match f.insts[*last].op {
        Inst::Bin(op, ..) if op.associative() && op.commutative() => Sum::Plain(op),
        Inst::Ck(CkOp::UAdd, ..) => Sum::Checked(f.spans[*last]),
        _ => return None,
    };
    let at = before.iter().rposition(|i| matches!(f.insts[*i].op, Inst::Call(..)))?;
    let call = f.insts[before[at]];
    let Inst::Call(callee, args) = call.op else { return None };
    let mut total = call.first;
    if call.count != 1 || !f.ty(total).is_gpr() || f.ty(total).is_ptr() {
        return None;
    }
    let mut pending = Pending { sum, others: vec![], adds: vec![] };
    for i in &f.blocks[b].insts[at + 1..] {
        let node = f.insts[*i];
        let mut uses = 0;
        f.operands(&node.op, |v| uses += (v == total) as usize);
        let (is_next, x, y) = match node.op {
            Inst::Bin(op, x, y) => (sum == Sum::Plain(op), x, y),
            Inst::Ck(CkOp::UAdd, x, y) => (i == last && matches!(sum, Sum::Checked(_)), x, y),
            _ => (false, total, total),
        };
        if uses == 1 && is_next {
            pending.others.push(if x == total { y } else { x });
            pending.adds.push(*i);
            total = node.first;
        } else if uses != 0 || !node.op.is_pure() || node.op.may_ub() {
            return None;
        }
    }
    let mut results = FxHashMap::from_iter([(total, 0)]);
    (pending.adds.last() == Some(last) && hands_back(f, b, &mut results, 1, false, MAX_HOPS)).then_some(Site { block: b, callee, args, pending: Some(pending) })
}

fn goes_to_the_end(f: &Function, mut b: Block) -> bool {
    (0..=MAX_HOPS).any(|_| match f.blocks[b].term {
        Term::Ret(_) | Term::Fail(_) | Term::TailCall(..) => true,
        Term::Jump(t) => {
            b = t.block;
            false
        }
        _ => false,
    })
}

fn sites(body: &mut Body, wanted: impl Fn(&Site) -> bool) -> Vec<Site> {
    let cfg = body.cfg();
    let mut found: Vec<Site> = cfg.rpo.iter().filter_map(|b| site(&body.f, body.cx.m, *b)).filter(wanted).collect();
    if let Some(sum) = found.iter().find_map(|s| s.pending.as_ref()).map(|p| p.sum) {
        let leaves = cfg.rpo.iter().any(|b| matches!(body.f.blocks[*b].term, Term::TailCall(c, _) if c != Callee::Func(body.id)));
        found.retain(|s| s.pending.as_ref().is_none_or(|p| p.sum == sum && !leaves));
    }
    if !found.is_empty() && !body.f.slots.is_empty() {
        let ptrs = Pointers::compute(&body.f, &cfg, body.cx);
        if body.f.slots.ids().any(|s| ptrs.is_captured(Root::Slot(s))) {
            return vec![];
        }
        found.retain(|s| !body.f.vals[s.args].iter().any(|v| matches!(ptrs.root(*v), Root::Slot(_))));
    }
    found
}

fn leave(f: &mut Function, block: Block, s: &Site, term: Term) {
    let bd = &mut f.blocks[block];
    if matches!(bd.term, Term::Ret(_) | Term::Jump(_)) {
        if let Some(p) = &s.pending {
            bd.insts.retain(|i| !p.adds.contains(i));
        }
        let at = bd.insts.iter().rposition(|i| matches!(f.insts[*i].op, Inst::Call(..))).unwrap();
        bd.term_span = f.spans[bd.insts.remove(at)];
    }
    bd.term = term;
}

fn form(body: &mut Body) -> Change {
    if body.f.attrs.own_stack {
        return Change::None;
    }
    let found: Vec<Site> = sites(body, |s| s.pending.is_none()).into_iter().filter(|s| !matches!(body.f.blocks[s.block].term, Term::TailCall(..))).collect();
    for s in &found {
        leave(&mut body.f, s.block, s, Term::TailCall(s.callee, s.args));
    }
    Change::cfg(!found.is_empty())
}

fn loop_back(body: &mut Body) -> Change {
    let id = body.id;
    if !body.f.sig.conv.is_own() {
        return Change::None;
    }
    let claims = Claims::such(&body.f, |b, _| goes_to_the_end(&body.f, b));
    let whole = (!claims.are_none()).then(|| body.f.clone());
    claims.forget(&mut body.f);
    let found = sites(body, |s| s.callee == Callee::Func(id));
    let promised = body.f.sig.params.iter().any(|p| p.has(Param::NOALIAS) || p.has(Param::READONLY));
    if found.is_empty() || promised && found.iter().any(|s| matches!(body.f.blocks[s.block].term, Term::TailCall(..))) {
        whole.into_iter().for_each(|f| body.f = f);
        return Change::None;
    }
    let cfg = body.cfg();
    let ptrs = Pointers::compute(&body.f, &cfg, body.cx);
    classify(&mut body.f, &cfg, &ptrs);
    let f = &mut body.f;
    let context = f.sig.params.iter().position(|p| p.has(Param::CTX));
    let same_context = context.is_some_and(|k| found.iter().all(|s| f.vals[s.args][k] == f.blocks[Function::ENTRY].params[k]));
    let dropped = Mem::INVARIANT | Mem::DEREF | if same_context { 0 } else { Mem::APART };
    f.alias.iter_mut().for_each(|a| a.depth += 1);
    for node in f.insts.iter_mut() {
        if let Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = &mut node.op {
            m.flags &= !dropped;
        }
    }
    let header = f.add_block();
    let old = f.blocks[Function::ENTRY].params.clone();
    let new: Vec<Value> = old.iter().map(|v| f.add_param(header, f.ty(*v))).collect();
    let entry = &mut f.blocks[Function::ENTRY];
    let (insts, term, span) = (std::mem::take(&mut entry.insts), entry.term, entry.term_span);
    f.blocks[header].insts = insts;
    f.blocks[header].term = term;
    f.blocks[header].term_span = span;
    let renamed = |v: Value| old.iter().position(|o| *o == v).map_or(v, |k| new[k]);
    for b in f.blocks.ids().skip(1) {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, renamed);
        }
        f.map_term_operands(b, renamed);
    }
    let sum = found.iter().find_map(|s| s.pending.as_ref()).map(|p| Total::new(f, header, p.sum));
    for s in &found {
        let block = if s.block == Function::ENTRY { header } else { s.block };
        leave(f, block, s, Term::Jump(Target { block: header, args: s.args }));
        if let Some(t) = &sum {
            let more = s.pending.as_ref().map_or_else(|| t.at.clone(), |p| t.add(f, block, p.others.iter().map(|v| renamed(*v))));
            let args = f.vals.extend(f.vals[s.args].to_vec().into_iter().chain(more));
            f.blocks[block].term = Term::Jump(Target { block: header, args });
        }
    }
    let mut first = old;
    if let Some(t) = &sum {
        let left: Vec<Block> = cfg.rpo.iter().map(|b| if *b == Function::ENTRY { header } else { *b }).collect();
        for b in left {
            if let Term::Ret(l) = f.blocks[b].term {
                let v = t.close(f, b, f.vals[l][0]);
                f.blocks[b].term = Term::Ret(f.vals.extend([v]));
            }
        }
        let mut e = Emitter::new(f);
        first.extend(t.none().into_iter().map(|(ty, bits)| e.constant(ty, bits)));
        e.flush_leaves();
    }
    let args = f.vals.extend(first);
    f.blocks[Function::ENTRY].term = Term::Jump(Target { block: header, args });
    Change::Cfg
}

struct Total {
    sum: Sum,
    ty: Type,
    at: Vec<Value>,
}

impl Total {
    fn new(f: &mut Function, header: Block, sum: Sum) -> Total {
        let ty = f.sig.rets[0];
        let mut t = Total { sum, ty, at: vec![] };
        t.at = t.none().into_iter().map(|(ty, _)| f.add_param(header, ty)).collect();
        t
    }
    fn fits_twice(&self) -> bool {
        self.ty.scalar_bits() <= 32
    }
    fn none(&self) -> Vec<(Type, u64)> {
        let bits = self.ty.scalar_bits();
        let ones = fold::mask(bits);
        match self.sum {
            Sum::Checked(_) if self.fits_twice() => vec![(Type::I64, 0)],
            Sum::Checked(_) => vec![(self.ty, 0), (Type::B1, 0)],
            Sum::Plain(op) => vec![(
                self.ty,
                match op {
                    BinOp::Mul => 1,
                    BinOp::And | BinOp::UMin => ones,
                    BinOp::SMin => ones >> 1,
                    BinOp::SMax => ones ^ (ones >> 1),
                    _ => 0,
                },
            )],
        }
    }
    fn append(&self, f: &mut Function, b: Block, make: impl FnOnce(&mut Emitter) -> Vec<Value>) -> Vec<Value> {
        let mut e = Emitter::new(f);
        if let Sum::Checked(at) = self.sum {
            e.span = at;
        }
        let made = make(&mut e);
        let (leaves, out) = (e.leaves, e.out);
        f.blocks[b].insts.extend(leaves.into_iter().chain(out));
        made
    }
    fn add(&self, f: &mut Function, b: Block, others: impl Iterator<Item = Value>) -> Vec<Value> {
        self.append(f, b, |e| {
            others.fold(self.at.clone(), |at, v| match self.sum {
                Sum::Plain(op) => vec![e.bin(op, at[0], v)],
                Sum::Checked(_) if self.fits_twice() => {
                    let v = e.cast(CastOp::Zext, Type::I64, v);
                    vec![e.bin(BinOp::UAddSat, at[0], v)]
                }
                Sum::Checked(_) => {
                    let sum = e.emit(Inst::Ovf(CkOp::UAdd, at[0], v));
                    vec![sum, e.bin(BinOp::Or, at[1], Value(sum.0 + 1))]
                }
            })
        })
    }
    fn close(&self, f: &mut Function, b: Block, v: Value) -> Value {
        if matches!(self.sum, Sum::Plain(_)) {
            return self.add(f, b, [v].into_iter())[0];
        }
        self.append(f, b, |e| {
            if self.fits_twice() {
                let most = e.constant(Type::I64, fold::mask(self.ty.scalar_bits()));
                let fits = e.emit(Inst::Cmp(Cc::Ule, self.at[0], most));
                e.emit(Inst::Check(fits, TrapCode::Overflow));
                let before = e.cast(CastOp::Trunc, self.ty, self.at[0]);
                return vec![e.emit(Inst::Ck(CkOp::UAdd, before, v))];
            }
            let sum = e.emit(Inst::Ovf(CkOp::UAdd, self.at[0], v));
            let lost = e.bin(BinOp::Or, self.at[1], Value(sum.0 + 1));
            let yes = e.constant(Type::B1, 1);
            let fits = e.bin(BinOp::Xor, lost, yes);
            e.emit(Inst::Check(fits, TrapCode::Overflow));
            vec![sum]
        })[0]
    }
}
