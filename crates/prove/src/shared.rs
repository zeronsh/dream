use crate::keys::Settled;
use crate::visit::children;
use dream_base::{FxHashMap, FxHashSet, Slots, Symbol, sym};
use dream_thir::reads::{Reads, separately};
use dream_thir::*;
use std::sync::Mutex;

pub struct Ids {
    pub vec: DefId,
    pub string: DefId,
    pub option: DefId,
    pub result: DefId,
    pub ordering: DefId,
    pub range: DefId,
    pub range_inclusive: DefId,
    pub eq: DefId,
    pub ord: DefId,
    pub iter: DefId,
    pub sorted: DefId,
    pub permutation: DefId,
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct FnInfo {
    pub deterministic: bool,
    pub inline: bool,
    pub recursive: bool,
}

pub struct Shared<'p> {
    before: Option<Before<'p>>,
    pub p: &'p Program,
    pub ids: Ids,
    std_modules: Vec<bool>,
    infos: Slots<(FnInfo, Reads)>,
    demands: Slots<bool>,
    pub lawful: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub terminates: Mutex<FxHashMap<DefId, crate::law::Answer>>,
}

#[derive(Clone, Copy)]
pub struct Source<'p> {
    pub def: DefId,
    pub body: &'p Body,
    pub targs: Tys,
    pub requires: bool,
    pub skip: usize,
}

const INLINE_LIMIT: usize = 160;

pub struct Before<'p> {
    pub summaries: &'p [(DefId, FnInfo, Reads)],
    pub touched: FxHashSet<u32>,
    pub settled: &'p Settled,
}
impl Before<'_> {
    fn info(&self, d: DefId) -> Option<FnInfo> {
        let i = self.summaries.binary_search_by_key(&d, |s| s.0).ok()?;
        (!self.touched.contains(&(i as u32))).then(|| self.summaries[i].1)
    }
}

impl<'p> Shared<'p> {
    pub fn after(p: &'p Program, before: Before<'p>) -> Shared<'p> {
        Shared { before: Some(before), ..Shared::new(p) }
    }
    pub fn new(p: &'p Program) -> Shared<'p> {
        let id = |s: Symbol| p.lang.items.get(&s).copied().unwrap_or(DefId::NONE);
        let ids = Ids {
            vec: id(sym::VEC),
            string: id(sym::STRING),
            option: id(sym::OPTION),
            result: id(sym::RESULT_TYPE),
            ordering: id(sym::ORDERING),
            range: id(Symbol::intern("Range")),
            range_inclusive: id(Symbol::intern("RangeInclusive")),
            eq: id(sym::EQ),
            ord: id(sym::ORD),
            iter: id(sym::ITER),
            sorted: id(sym::SORTED),
            permutation: id(sym::PERMUTATION),
        };
        let mut std_modules = vec![false; p.defs.len()];
        for (d, def) in p.defs.iter_enumerated() {
            let i = d.0 as usize;
            std_modules[i] = if def.parent.is_some() { def.parent < d && std_modules[def.parent.0 as usize] || def.parent > d && climbs_to_std(p, d) } else { def.name == sym::STD };
        }
        Shared { p, ids, std_modules, infos: Slots::new(p.defs.len()), demands: Slots::new(p.defs.len()), lawful: Mutex::default(), terminates: Mutex::default(), before: None }
    }
    pub fn settled(&self) -> Option<&'p Settled> {
        self.before.as_ref().map(|b| b.settled).filter(|s| s.paths.len() == self.p.defs.len())
    }
    pub fn is_std(&self, d: DefId) -> bool {
        self.std_modules[d.0 as usize]
    }
    pub fn trait_method(&self, trait_: DefId, name: Symbol) -> Option<DefId> {
        self.p.traits.get(&trait_)?.methods.iter().find(|m| m.0 == name).map(|m| m.1)
    }

    pub fn info(&self, d: DefId) -> FnInfo {
        self.p.changeable.note_summary(d);
        if let Some(i) = self.infos.get(d.0 as usize) {
            return i.0;
        }
        if let Some(i) = self.before.as_ref().and_then(|b| b.info(d)) {
            return i;
        }
        let known = separately(|| self.compute(d));
        self.infos.get_or_init(d.0 as usize, || known).0
    }
    pub fn summaries(self) -> Vec<(DefId, FnInfo, Reads)> {
        self.infos.iter().filter(|(_, known)| !known.1.is_empty()).map(|(i, known)| (DefId(i as u32), known.0, known.1.clone())).collect()
    }
    fn compute(&self, d: DefId) -> FnInfo {
        let Some(sig) = self.p.fns.get(&d) else { return FnInfo::default() };
        if let Some(op) = sig.intrinsic {
            return FnInfo { deterministic: steady(op), inline: false, recursive: false };
        }
        let Some(b) = self.p.body(d) else { return FnInfo::default() };
        let mut reach = Reach { sh: self, target: d, seen: FxHashSet::default(), recursive: false, deterministic: true };
        reach.visit(d);
        let shape = sig.needs.is_empty()
            && sig.generator.is_none()
            && !sig.ret.has(flags::OPAQUE)
            && sig.params.iter().all(|p| p.mode != Mode::Mut && !p.ty.any(&mut |t| matches!(t.kind(), TyKind::Fn(_) | TyKind::MutRef(_) | TyKind::Closure(..) | TyKind::Opaque(..))))
            && !sig.generics.params.iter().any(|g| matches!(g.kind, GenericKind::Implicit(_)));
        let deterministic = shape && reach.deterministic;
        let inline = deterministic && b.value.0.is_some() && b.exprs.len() <= INLINE_LIMIT && sig.fails.is_empty() && simple(b, b.value.0);
        FnInfo { deterministic, inline, recursive: reach.recursive }
    }

    pub fn demands(&self, d: DefId) -> bool {
        *self.demands.get_or_init(d.0 as usize, || self.contracts(d, &[]).iter().any(|s| !s.body.requires.is_empty()))
    }
    pub fn owes_proof(&self, d: DefId) -> bool {
        let Some(b) = self.p.body(d) else { return false };
        if self.p.fns.get(&d).is_none_or(|s| s.flavor != FnFlavor::Normal) {
            return true;
        }
        let promises = || !self.contracts(d, &[]).is_empty();
        b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. } | StmtKind::Assume(_)))
            || b.exprs.raw.iter().any(|e| match e.kind {
                ExprKind::Call { callee: Callee::Fn { def: d, .. } | Callee::Trait { method: d, .. } | Callee::Service { method: d, .. }, .. } => self.demands(d) && !self.p.sig(d).checked,
                ExprKind::FnItem(d, _) => self.demands(d),
                ExprKind::While { invariants, decreases, .. } => !b.expr_lists[invariants].is_empty() || !b.expr_lists[decreases].is_empty(),
                ExprKind::For { invariants, .. } => !b.expr_lists[invariants].is_empty(),
                _ => false,
            })
            || promises()
    }

    pub fn contracts(&self, def: DefId, targs: Tys) -> Vec<Source<'p>> {
        let mut out = vec![];
        let own = self.p.contract(def).filter(|b| !b.requires.is_empty() || !b.ensures.is_empty());
        if let Some(body) = own {
            out.push(Source { def, body, targs, requires: true, skip: 0 });
        }
        if let Some((t, args)) = self.promised(def, targs)
            && let Some(body) = self.p.contract(t).filter(|b| !b.requires.is_empty() || !b.ensures.is_empty())
        {
            let receivers = |d: DefId| self.p.fns[&d].has_self as usize;
            out.push(Source { def: t, body, targs: args, requires: own.is_none_or(|b| b.requires.is_empty()), skip: receivers(def) - receivers(t) });
        }
        out
    }
    pub fn promised(&self, def: DefId, targs: Tys) -> Option<(DefId, Tys)> {
        let parent = self.p.defs[def].parent;
        let im = self.p.impls.get(&parent)?;
        let name = self.p.defs[def].name;
        let own_args = |targs: Tys| targs.get(im.generics.params.len()..).unwrap_or(&[]);
        let subst = |t: Ty| if targs.is_empty() { t } else { t.subst(targs) };
        match im.of {
            ImplOf::Inherent => None,
            ImplOf::Trait(t) => {
                let m = self.trait_method(t.def, name)?;
                let mut v = vec![subst(im.ty)];
                v.extend(t.args.iter().map(|x| subst(*x)));
                v.extend_from_slice(own_args(targs));
                Some((m, intern_tys(&v)))
            }
            ImplOf::Service(s, a) => {
                let m = self.p.services.get(&s)?.methods.iter().find(|m| m.0 == name)?.1;
                let mut v: Vec<Ty> = a.iter().map(|x| subst(*x)).collect();
                v.extend_from_slice(own_args(targs));
                Some((m, intern_tys(&v)))
            }
        }
    }
    pub fn comparison_impl(&self, def: DefId) -> Option<(DefId, &'p Impl)> {
        let im = self.p.impls.get(&self.p.defs[def].parent)?;
        let named = self.is_std(def) || matches!(self.p.defs[def].name.as_str(), "eq" | "cmp");
        if let (ImplOf::Trait(t), true) = (im.of, named) { Some((t.def, im)) } else { None }
    }
    pub fn may_run(&self, method: DefId, args: Tys) -> Vec<DefId> {
        let trait_ = self.p.defs[method].parent;
        if !args[0].has(flags::PARAM)
            && let Some((def, _)) = dream_sema::resolve::resolve_method(self.p, method, args)
        {
            return vec![def];
        }
        if [self.ids.eq, self.ids.ord].contains(&trait_) {
            return vec![];
        }
        let name = self.p.defs[method].name;
        let mut all: Vec<DefId> = self.p.impls_of_trait.get(&trait_).into_iter().flatten().filter_map(|i| self.p.impls[i].methods.get(&name).copied()).collect();
        all.extend(self.p.fns.get(&method).filter(|s| s.has_body).map(|_| method));
        all
    }
    pub fn reaches(&self, from: DefId, to: DefId) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![from];
        while let Some(d) = stack.pop() {
            if d == to {
                return true;
            }
            if !seen.insert(d) {
                continue;
            }
            for e in self.p.body(d).iter().flat_map(|b| &b.exprs.raw) {
                if let ExprKind::Call { callee, .. } = e.kind {
                    match callee {
                        Callee::Fn { def, .. } => stack.push(def),
                        Callee::Trait { method, args, .. } => stack.extend(self.may_run(method, args)),
                        _ => {}
                    }
                }
            }
        }
        false
    }
}

fn climbs_to_std(p: &Program, mut d: DefId) -> bool {
    while p.defs[d].parent.is_some() {
        d = p.defs[d].parent;
    }
    p.defs[d].name == sym::STD
}

fn steady(op: Intrinsic) -> bool {
    use Intrinsic::*;
    !matches!(
        op,
        AtomicLoad | AtomicStore | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | Fence | Syscall | ThreadPtr | SwitchStack | CallAddr | StackNeed | EntryStack | CycleCount | BlackBox | ServiceData | PtrLoad | PtrPeek | PtrStore | PtrCopy | PtrMove | PtrSet
    )
}

struct Reach<'a, 'p> {
    sh: &'a Shared<'p>,
    target: DefId,
    seen: FxHashSet<DefId>,
    recursive: bool,
    deterministic: bool,
}
impl Reach<'_, '_> {
    fn visit(&mut self, d: DefId) {
        if !self.seen.insert(d) {
            return;
        }
        if self.seen.len() > 200 {
            self.recursive = true;
            self.deterministic = false;
            return;
        }
        if let Some(op) = self.sh.p.fns.get(&d).and_then(|s| s.intrinsic) {
            self.deterministic &= steady(op);
            return;
        }
        let Some(b) = self.sh.p.body(d) else {
            self.deterministic = false;
            return;
        };
        for e in &b.exprs.raw {
            match e.kind {
                ExprKind::Call { callee, .. } => match callee {
                    Callee::Fn { def, .. } => {
                        self.recursive |= def == self.target;
                        self.visit(def);
                    }
                    Callee::Trait { method, args, .. } => {
                        for def in self.sh.may_run(method, args) {
                            self.recursive |= def == self.target;
                            self.visit(def);
                        }
                    }
                    Callee::Service { .. } | Callee::Value(_) => self.deterministic = false,
                },
                ExprKind::Intrinsic { op, .. } => self.deterministic &= steady(op),
                _ => {}
            }
        }
    }
}

pub fn simple(b: &Body, e: ExprId) -> bool {
    let ok = match b.exprs[e].kind {
        ExprKind::Loop { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::Break { .. }
        | ExprKind::Continue { .. }
        | ExprKind::Return(_)
        | ExprKind::Fail { .. }
        | ExprKind::Yield(_)
        | ExprKind::Propagate { .. }
        | ExprKind::PropagateOption(_)
        | ExprKind::PropagateResult { .. }
        | ExprKind::Catch { .. }
        | ExprKind::CatchResult { .. }
        | ExprKind::ElseFail { .. }
        | ExprKind::ElseOption { .. }
        | ExprKind::ElseResult { .. }
        | ExprKind::ToResult(_)
        | ExprKind::Closure(_)
        | ExprKind::Assign { .. }
        | ExprKind::AssignOp { .. }
        | ExprKind::Interp { .. }
        | ExprKind::Error => false,
        ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().all(|s| matches!(s.kind, StmtKind::Let { els, .. } if els.is_none())),
        ExprKind::Call { args, callee, .. } => b.args[args].iter().all(|a| a.mode != Mode::Mut) && !matches!(callee, Callee::Value(_)),
        _ => true,
    };
    let mut all = ok;
    if ok {
        children(b, e, &mut |c| all = all && simple(b, c));
    }
    all
}
