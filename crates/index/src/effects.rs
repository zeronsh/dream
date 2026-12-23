use crate::{Index, token_in};
use dream_base::{FxHashMap, Span};
use dream_thir::{Callee, Coercion, DefId, ExprKind, Ty, TyKind};
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub by: DefId,
    pub span: Span,
    pub cause: Cause,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cause {
    Calls(DefId),
    Allocates(&'static str),
    Fails,
}

impl Index<'_> {
    pub fn why_needed(&self, d: DefId, service: &str) -> Option<Vec<Step>> {
        self.shortest(d, |ix, d| ix.reasons_to_need(d, service))
    }
    pub fn why_failing(&self, d: DefId, error: &str) -> Option<Vec<Step>> {
        self.shortest(d, |ix, d| ix.reasons_to_fail(d, error))
    }

    fn shortest(&self, d: DefId, reasons: impl Fn(&Self, DefId) -> Vec<Step>) -> Option<Vec<Step>> {
        let mut came_by: FxHashMap<DefId, Step> = FxHashMap::default();
        let mut open = VecDeque::from([d]);
        while let Some(at) = open.pop_front() {
            let mut next = vec![];
            for step in reasons(self, at) {
                match step.cause {
                    Cause::Calls(callee) if self.is_user(callee) && self.program.body(callee).is_some() => next.push((callee, step)),
                    _ => {
                        let mut path = vec![step];
                        let mut back = at;
                        while back != d {
                            let step = came_by[&back];
                            back = step.by;
                            path.push(step);
                        }
                        path.reverse();
                        return Some(path);
                    }
                }
            }
            for (callee, step) in next {
                if callee != d && !came_by.contains_key(&callee) {
                    came_by.insert(callee, step);
                    open.push_back(callee);
                }
            }
        }
        None
    }

    fn callees(&self, d: DefId) -> Vec<(DefId, Span, Option<Ty>, Ty)> {
        let Some(b) = self.program.body(d) else { return vec![] };
        let ast = self.item(d).map(|i| i.0);
        let mut out = vec![];
        for e in b.exprs.iter() {
            if let ExprKind::Call { callee, args, fails, .. } = e.kind {
                let (def, service) = match callee {
                    Callee::Fn { def, .. } => (def, None),
                    Callee::Trait { method, .. } => (method, None),
                    Callee::Service { method, service, .. } => (method, Some(service)),
                    Callee::Value(_) => continue,
                };
                if def.is_none() {
                    continue;
                }
                let args: Vec<Span> = b.args[args].iter().map(|a| b.exprs[a.value].span).filter(|s| *s != e.span).collect();
                let span = ast.and_then(|a| token_in(a, e.span, self.program.defs[def].name, &args)).unwrap_or(e.span);
                out.push((def, span, service, fails));
            }
        }
        out.sort_by_key(|c| c.1);
        out
    }

    fn reasons_to_need(&self, d: DefId, service: &str) -> Vec<Step> {
        let p = self.program;
        let is_it = |t: Ty| p.ty_str(t) == service;
        let needs = |c: DefId| p.fns.get(&c).is_some_and(|s| s.needs.iter().any(|t| is_it(*t)));
        let mut out: Vec<Step> = self.callees(d).into_iter().filter(|(c, _, s, _)| s.is_some_and(is_it) || needs(*c)).map(|(c, span, ..)| Step { by: d, span, cause: Cause::Calls(c) }).collect();
        if service == "Alloc"
            && let Some(b) = p.body(d)
        {
            for e in b.exprs.iter() {
                let what = match e.kind {
                    ExprKind::Interp { scratch: false, .. } => "an interpolated string that is kept",
                    ExprKind::VecLit(list) if !list.is_empty() => "a `Vec` with elements",
                    ExprKind::VecRepeat(..) => "a `Vec` with elements",
                    ExprKind::Coerce(Coercion::StrToString | Coercion::SliceToVec, _) => "an owned copy",
                    _ => continue,
                };
                out.push(Step { by: d, span: e.span, cause: Cause::Allocates(what) });
            }
        }
        out
    }

    fn reasons_to_fail(&self, d: DefId, error: &str) -> Vec<Step> {
        let p = self.program;
        let holds = |set: Ty| match set.kind() {
            TyKind::ErrorSet(ts) => ts.iter().any(|t| p.ty_str(*t) == error),
            _ => p.ty_str(set) == error,
        };
        let Some(b) = p.body(d) else { return vec![] };
        let failing = b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Fail { set, .. } if holds(set))).map(|e| Step { by: d, span: e.span, cause: Cause::Fails });
        let calls = self.callees(d).into_iter().filter(|(_, _, _, fails)| holds(*fails)).map(|(c, span, ..)| Step { by: d, span, cause: Cause::Calls(c) });
        failing.chain(calls).collect()
    }
}
