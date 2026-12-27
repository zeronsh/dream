use crate::cx::Cx;
use crate::scan::{Size, children, only_states};
use dream_sema::resolve;
use dream_thir::*;

#[derive(Default)]
pub struct Stops {
    itself: bool,
    is_checked: bool,
    calls: Vec<Callee>,
}

type Reached = (DefId, Option<Tys>);

impl Cx<'_> {
    pub fn may_stop_in_std(&self, def: DefId, args: Tys) -> bool {
        if !self.p.is_std(def) {
            return false;
        }
        let (mut reached, mut next) = (vec![(def, Some(args))], 0);
        while let Some((d, args)) = reached.get(next).copied() {
            let found = self.shared.stops.get_or_init(d.0 as usize, || self.stops(d));
            if found.itself || found.is_checked && !args.map_or_else(|| self.leans_on_nothing(d), |a| self.facts_hold(d, a)) {
                return true;
            }
            for callee in &found.calls {
                self.may_write_in(d, args, *callee, &mut reached);
            }
            next += 1;
        }
        false
    }

    fn leans_on_nothing(&self, d: DefId) -> bool {
        self.p.fns.get(&d).is_none_or(|s| !s.generics.bounds.iter().any(|b| self.p.promises_something(b.trait_.def)))
    }

    fn stops(&self, def: DefId) -> Stops {
        let Some(b) = self.bodies.body(def).filter(|b| b.value.0.is_some()) else { return Stops::default() };
        let facts = self.bodies.facts(def);
        let is_open = |e: ExprId, f: u8| !holds(facts, e, f);
        let (mut found, mut left) = (Stops::default(), vec![b.value.0]);
        while let Some(e) = left.pop() {
            if !is_open(e, fact::UNREACHABLE) {
                continue;
            }
            let x = &b.exprs[e];
            let asked = checks(b, x);
            found.itself |= asked != 0 && is_open(e, asked);
            found.is_checked |= asked != 0;
            match x.kind {
                ExprKind::Comptime(_) => continue,
                ExprKind::Intrinsic { op: Intrinsic::Trap, .. } => found.itself = true,
                ExprKind::Call { callee, .. } => {
                    if let Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } = callee {
                        found.itself |= self.p.sig(def).checked && is_open(e, fact::REQUIREMENTS_MET);
                        found.is_checked |= self.bodies.contract(def).is_some_and(|b| !b.requires.is_empty());
                    }
                    found.calls.push(callee);
                }
                ExprKind::Interp { parts, .. } => found.calls.extend(b.interp[parts].iter().filter_map(|p| if let InterpPart::Expr { method, .. } = p { Some(*method) } else { None })),
                ExprKind::For { source: IterSource::Next { method, args }, .. } => found.calls.push(Callee::Fn { def: method, args }),
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        if let StmtKind::Assert { cond, .. } = s.kind
                            && !only_states(self.p, b, cond)
                        {
                            found.itself |= is_open(cond, fact::HOLDS);
                            found.is_checked = true;
                        }
                    }
                }
                _ => {}
            }
            children(b, e, &mut |c| left.push(c));
        }
        found
    }

    fn may_write_in(&self, by: DefId, args: Option<Tys>, callee: Callee, reached: &mut Vec<Reached>) {
        let given = |own: Tys| args.map(|a| intern_tys(&own.iter().map(|t| self.mono_inside(by, *t, a)).collect::<Vec<_>>()));
        let mut add = |d: DefId, args: Option<Tys>| {
            if self.p.is_std(d) && *self.shared.written_in.get_or_init(d.0 as usize, || self.may_be_written_in(d)) && !reached.contains(&(d, args)) {
                reached.push((d, args));
            }
        };
        let (method, impls) = match callee {
            Callee::Fn { def, args } => return add(def, given(args)),
            Callee::Trait { method, args, .. } => {
                if let Some(args) = given(args)
                    && let Some((d, args)) = resolve::resolve_method(self.p, method, args)
                {
                    return add(d, Some(args));
                }
                (method, self.p.impls_of_trait.get(&self.p.defs[method].parent))
            }
            Callee::Service { method, .. } => (method, self.p.impls_of_service.get(&self.p.defs[method].parent)),
            Callee::Value(_) => return,
        };
        let name = self.p.defs[method].name;
        let all = impls.into_iter().flatten().filter_map(|i| self.p.impls.get(i)?.methods.get(&name)).copied();
        all.chain([method]).for_each(|d| add(d, None));
    }

    fn may_be_written_in(&self, d: DefId) -> bool {
        const OF_THE_SYSTEM: [&str; 3] = ["std.sys.", "std.alloc.", "std.task."];
        let sig = self.p.sig(d);
        if sig.flavor == FnFlavor::Ghost || sig.inline == InlineHint::Never || sig.cold || !self.bodies.is_there(d) {
            return false;
        }
        let takes_code = |t: Ty| matches!(t.kind(), TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Param(..));
        let most = match sig.inline {
            InlineHint::Always => Size::Forced,
            _ if sig.params.iter().any(|p| takes_code(p.ty)) => Size::WithClosure,
            _ => Size::WorthPlacingInLoops,
        };
        let path = self.p.path(d);
        self.face(d).size <= most && !OF_THE_SYSTEM.iter().any(|m| path.starts_with(m))
    }
}
