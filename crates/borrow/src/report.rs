use crate::check::{Checker, Lasting, Operand, Place};
use crate::flow::{self, Flows};
use crate::homes::Meets;
use crate::path::{Path, Step};
use crate::props;
use crate::sets::Set;
use crate::state::Cell;
use crate::token::{Death, Event, Gone, ITSELF, NOWHERE, Token};
use dream_base::{Diag, Span, Symbol, sym};
use dream_sema::owned;
use dream_thir::*;

const KEPT_BY_C: &str = "C passes no `Alloc`, so what a function called by C allocates ends with the call: a `foreign type` taken as `mut x: Name` keeps what is allocated for it, a closure given with `user` allocates from the code around it, or write into memory that C gave";

fn is_owned_for_one_run(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Fn(f) if f.kind == FnKind::Single)
}
fn view_before_the_closure(owner: &str) -> String {
    format!("give the view a name before the closure, `let part = ..` with a view of `{owner}`, and use `part` in the closure")
}

impl<'a> Checker<'a> {
    pub fn report(&mut self, d: Diag) {
        if self.reach && self.reported.insert((d.code, d.span)) {
            self.diags.push(d);
        }
    }
    pub fn text(&self, e: ExprId) -> Option<String> {
        if e.is_none() {
            return None;
        }
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.name(l),
            ExprKind::Const(d, _) => Some(self.p.defs[d].name.to_string()),
            ExprKind::Comptime(_) => Some("comptime ..".into()),
            ExprKind::Field(b, i) => {
                let base = self.text(b)?;
                let mut t = self.ty(b);
                while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                    t = x;
                }
                match t.kind() {
                    TyKind::Adt(d, _) => Some(format!("{base}.{}", self.p.adts.get(&d)?.variants.first()?.fields.get(i as usize)?.name)),
                    _ => Some(format!("{base}.{i}")),
                }
            }
            ExprKind::Index(b, i) => match self.b.exprs[i].kind {
                ExprKind::Int(n) => Some(format!("{}[{n}]", self.text(b)?)),
                _ => Some(format!("{}[{}]", self.text(b)?, self.text(i).unwrap_or_else(|| "..".into()))),
            },
            ExprKind::Slice { base, .. } => Some(format!("{}[..]", self.text(base)?)),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => {
                let [first] = self.b.args[args] else { return None };
                self.lending_of(first.value).filter(|l| l.1.method == self.p.defs[def].name && self.b.exprs[first.value].span == self.b.exprs[e].span).and_then(|_| self.text(first.value))
            }
            ExprKind::Coerce(_, x) => self.text(x),
            _ => None,
        }
    }
    fn name(&self, l: LocalId) -> Option<String> {
        let n = self.b.locals[l].name;
        (n != sym::EMPTY).then(|| n.to_string())
    }
    fn copied_text(&self, root: u32) -> Option<String> {
        self.temps.iter().filter(|t| *t.1 == root).find_map(|(e, _)| {
            let mut e = *e;
            while let ExprKind::Coerce(_, x) = self.b.exprs[e].kind {
                e = x;
            }
            match self.b.exprs[e].kind {
                ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.text(tail),
                _ => None,
            }
        })
    }
    pub fn root_text(&self, root: u32) -> String {
        match self.kind_of(root) {
            Some(_) => self.name(LocalId(root)).unwrap_or_else(|| "this value".into()),
            None => self.copied_text(root).unwrap_or_else(|| "this temporary value".into()),
        }
    }
    pub fn path_text(&self, root: u32, path: Path) -> String {
        let mut out = self.root_text(root);
        if self.kind_of(root).is_none() {
            return out;
        }
        let mut t = self.b.locals[LocalId(root)].ty;
        for s in path.steps() {
            while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                t = x;
            }
            let field = match (s, t.kind()) {
                (Step::Field(i), TyKind::Adt(d, args)) => self.p.adts.get(&d).filter(|a| !a.is_enum).and_then(|a| Some((a.variants.first()?.fields.get(i as usize)?, args))),
                _ => None,
            };
            match (s, field) {
                (_, Some((f, args))) => {
                    out += &format!(".{}", f.name);
                    t = f.ty.subst(args);
                }
                (Step::Field(i), None) => match t.kind() {
                    TyKind::Tuple(ts) if (i as usize) < ts.len() => {
                        out += &format!(".{i}");
                        t = ts[i as usize];
                    }
                    _ => return out,
                },
                (Step::Index(i), _) => {
                    return match i {
                        Some(i) => format!("{out}[{i}]"),
                        None => format!("{out}[..]"),
                    };
                }
            }
        }
        out
    }
    pub fn place_text(&self, pl: &Place) -> String {
        self.text(pl.expr).unwrap_or_else(|| if pl.root == NOWHERE { "this value".into() } else { self.path_text(pl.root, pl.path) })
    }
    fn callee_name(&self, d: DefId) -> Option<Symbol> {
        d.is_some().then(|| self.p.defs[d].name)
    }

    fn is_moved_by_a_callback(&self, root: u32, span: Span) -> bool {
        let born = self.s.state.born[root as usize];
        let Some(run) = self.runs.iter().rev().take_while(|r| born <= r.born).find(|r| self.b.closures[r.closure].kind != FnKind::Once) else { return false };
        let body = self.span(self.b.closures[run.closure].body);
        let holds = |outer: Span, inner: Span| outer.lo <= inner.lo && inner.hi <= outer.hi;
        !self.b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. }) && holds(body, x.span) && holds(x.span, span))
    }
    pub fn report_gone(&mut self, pl: &Place, g: Gone, span: Span) {
        let name = self.place_text(pl);
        if g.unset {
            return self.report(Diag::error("E0501", span, format!("`{name}` may not have a value yet")).label(g.span, "declared here without a value").note("give it a value on every path that reaches this use"));
        }
        if g.span == span && self.is_moved_by_a_callback(pl.root, span) {
            return self.report(Diag::error("E0500", span, format!("this closure moves `{name}`, which it captured, so its next run would find nothing")).label(self.b.locals[LocalId(pl.root)].span, "captured from here").note(ONLY_ONCE));
        }
        let gone = self.path_text(pl.root, g.path);
        let mut d = if g.span == span {
            Diag::error("E0500", span, format!("`{name}` is moved again by the next iteration of the loop")).label(span, "moved here in an earlier iteration")
        } else {
            Diag::error("E0500", span, format!("`{name}` was moved and can no longer be used")).label(g.span, format!("`{gone}` moved here"))
        };
        let t = self.b.locals[LocalId(pl.root)].ty;
        let used = if pl.expr.is_some() { self.ty(pl.expr) } else { t };
        d = if is_owned_for_one_run(used) {
            d.note("a `once fn` is used up by its one run, and there is no second copy of it: write `move fn` in the type if it may run more often")
        } else if self.is_linear(t) {
            d.note(format!("`{}` is linear: it is consumed exactly once", self.p.ty_str(t)))
        } else if matches!(t.kind(), TyKind::Param(..)) {
            d.note(format!("values of `{0}` move unless every `{0}` can be copied; add `where {0}: Copy` or pass it without `move`", self.p.ty_str(t)))
        } else {
            d.note(format!("pass `{gone}` without `move` if the callee only reads it, or use `{gone}.clone()` for a second copy"))
        };
        self.report(d);
    }

    fn describe(&self, d: Diag, ev: Event, holder: &str) -> Diag {
        let mut d = d;
        let name = match self.s.tokens.all.get(ev.token as usize) {
            Some(Token::Loan { root, path, exclusive, site, .. }) => {
                let owner = self.path_text(*root, *path);
                if !site.is_none() && *site != ev.span {
                    d = d.label(*site, if *exclusive { format!("{holder} borrows `{owner}` exclusively here") } else { format!("{holder} points into `{owner}` since here") });
                }
                owner
            }
            Some(Token::Region { handler }) => {
                let span = self.span_of_a_handler(*handler);
                if self.is_alloc_handler(*handler) {
                    d = d.label(span, "the memory belongs to this `provide` block");
                    "the block's memory".to_string()
                } else {
                    d = d.label(span, "this handler serves only its `provide` block");
                    "the handler".to_string()
                }
            }
            Some(Token::Param { local, .. }) => self.root_text(local.0),
            Some(Token::Caller { .. }) => "it".to_string(),
            None => holder.trim_matches('`').to_string(),
        };
        let by = match self.callee_name(ev.callee) {
            Some(c) => format!("`{c}` may change `{name}` here"),
            None => format!("`{name}` is borrowed as `mut` here"),
        };
        match ev.death {
            Death::Written => d.label(ev.span, format!("`{name}` is overwritten here")),
            Death::Borrowed => d.label(ev.span, by),
            Death::Ran => d.label(ev.span, format!("a closure that may change `{name}` runs here")),
            Death::Moved => d.label(ev.span, format!("`{name}` is moved away here")),
            Death::Read => d.label(ev.span, format!("`{name}` is used directly here, which ends the exclusive borrow")),
            Death::ScopeEnd if self.copy_that_ended(ev).is_some() => d.label(ev.span, format!("the `{name}` that a `move` closure has of its own ends here")),
            Death::ScopeEnd => d.label(ev.span, format!("`{name}` ends with this block")),
            Death::Handed => d.label(ev.span, "what this `Alloc` hands out memory of is used directly here"),
            Death::Waited => d.label(ev.span, "whoever goes through this iterator may use the handler here, which changes it"),
            Death::StatementEnd => d.label(ev.span, "the interpolated text is freed at the end of this statement"),
        }
    }
    fn copy_that_ended(&self, ev: Event) -> Option<String> {
        let Some(&Token::Loan { root, path, within, .. }) = self.s.tokens.all.get(ev.token as usize) else { return None };
        let is_a_copy = ev.death == Death::ScopeEnd && self.locals.contains(&root) && self.kept_by(root, within).is_some();
        is_a_copy.then(|| self.path_text(root, path))
    }
    fn is_scope_of_tasks(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, _) if self.p.is_std(d) && self.p.defs[d].name.as_str() == "Tasks")
    }
    fn remedy_for_tasks(&mut self, ev: Event, d: Diag) -> Option<Diag> {
        let Some(&Token::Loan { root, path, .. }) = self.s.tokens.all.get(ev.token as usize) else { return None };
        let owner = self.path_text(root, path);
        let is_linear = self.is_body_local(root) && self.is_linear(self.b.locals[LocalId(root)].ty);
        Some(match ev.death {
            _ if is_linear => d.note(format!("a task may run longer than this block: make `{owner}` inside of the closure that the task runs")),
            Death::ScopeEnd => d.note(format!("a task may run longer than this block: make `{owner}` inside of the closure that the task runs")),
            Death::Written | Death::Borrowed | Death::Read | Death::Ran => d.note(format!("tasks that change one value share it in a lock: `let {owner} = Lock.new(..)` with `use std.lock.Lock`, then `{owner}.change |mut x| {{ .. }}`")),
            _ => return None,
        })
    }
    fn owned_like(&self, t: Ty) -> Option<String> {
        match t.kind() {
            TyKind::Str => Some("String".into()),
            TyKind::Slice(x) if self.is_copy(x) => Some(format!("Vec<{}>", self.p.ty_str(x))),
            _ => None,
        }
    }
    fn lent_to_a_closure(&self, token: u32) -> Option<LocalId> {
        let l = match self.s.tokens.all.get(token as usize)? {
            Token::Param { local, .. } => *local,
            Token::Loan { root, .. } if self.is_body_local(*root) => LocalId(*root),
            _ => return None,
        };
        self.b.closures.iter().any(|c| c.params.iter().any(|q| q.local == l)).then_some(l)
    }
    fn name_of_the_closure_with(&self, param: LocalId) -> Option<String> {
        self.b.stmts.raw.iter().find_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if init.is_some() => match (&self.b.pats[pat].kind, &self.b.exprs[init].kind) {
                (PatKind::Bind { local, .. }, ExprKind::Closure(c)) if self.b.closures[*c].params.iter().any(|q| q.local == param) => self.name(*local),
                _ => None,
            },
            _ => None,
        })
    }
    fn way_out_of_a_closure(&self, token: u32, keep: Option<(String, Ty)>) -> Option<String> {
        let l = self.lent_to_a_closure(token)?;
        let (t, name) = (self.b.locals[l].ty, self.root_text(l.0));
        let other_way = match self.name_of_the_closure_with(l) {
            Some(closure) => format!("make `{closure}` a function that takes what it fills as well, with `from {name}` after the type of that"),
            None => "let the function that runs it hand out an `Iter` and loop over that".to_string(),
        };
        let first = format!("`{name}` is lent for one run of the closure only");
        if t.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) if self.p.is_std(d) && self.p.defs[d].name.as_str() == "Ref")) {
            return Some(format!("{first}: let the closure return what goes into the cell and set it after the run, or {other_way}"));
        }
        let (keep, kept) = keep.unwrap_or_else(|| ("keep an owned copy".into(), t));
        let how = match self.owned_like(kept).as_deref() {
            Some("String") => "`.to_string()`",
            Some(_) => "`.to_vec()`",
            None => "`.clone()`, `.to_string()`",
        };
        let other = if self.owned_like(t).is_some() { format!(", or {other_way}") } else { String::new() };
        Some(format!("{first}: {keep} ({how}){other}"))
    }
    fn remedy_for_what_shows(&self, l: LocalId, ev: Event) -> Option<String> {
        let (t, name) = (self.b.locals[l].ty, self.name(l)?);
        if ev.death == Death::ScopeEnd && self.lent_to_a_closure(ev.token).is_some() {
            let keep = match t.kind() {
                TyKind::Adt(d, &[x]) if self.p.lang.get("Vec") == Some(d) => self.owned_like(x).map(|own| (format!("make `{name}` a `Vec<{own}>` and keep copies in it"), x)),
                _ => self.owned_like(t).map(|own| (format!("make `{name}` a `{own}` and keep a copy in it"), t)),
            };
            return self.way_out_of_a_closure(ev.token, keep);
        }
        let is_lent = matches!(self.s.tokens.all.get(ev.token as usize), Some(Token::Loan { .. }));
        let owned = match t.kind() {
            TyKind::Adt(d, &[x]) if self.p.lang.get("Vec") == Some(d) => format!("Vec<{}>", self.owned_like(x)?),
            _ if ev.death == Death::ScopeEnd => self.owned_like(t)?,
            _ => return None,
        };
        let first = match ev.death {
            Death::ScopeEnd if is_lent => "name the value that it shows outside of this block",
            Death::StatementEnd if is_lent => "bind the text with `let` first",
            _ => return None,
        };
        let many = if matches!(t.kind(), TyKind::Adt(..)) { "copies" } else { "a copy" };
        Some(format!("{first}, or make `{name}` a `{owned}` and keep {many} in it (`{}`)", if owned.ends_with("String") || owned.ends_with("<String>") { ".to_string()" } else { ".to_vec()" }))
    }
    fn remedy(&self, ev: Event, d: Diag) -> Diag {
        match (ev.death, self.s.tokens.all.get(ev.token as usize)) {
            (Death::ScopeEnd, Some(Token::Region { handler })) if !self.is_alloc_handler(*handler) => d.note("what needs the handler, or holds memory of it, has to end inside the block"),
            (Death::ScopeEnd, Some(Token::Region { .. })) => d.note("allocate it outside the block, or copy it with an outer `Alloc` before the block ends"),
            (Death::ScopeEnd, _) if let Some(note) = self.way_out_of_a_closure(ev.token, None) => d.note(note),
            (Death::ScopeEnd, Some(Token::Loan { root, .. })) if self.is_body_local(*root) && self.shows_its_place(LocalId(*root)) => {
                let f = &self.b.locals[LocalId(*root)].name;
                d.note(format!("write `move` before the closure that calls `{f}`: it keeps `{f}` in itself then"))
            }
            (Death::ScopeEnd, _) => d.note("declare the owner in the outer block, or keep an owned copy (`.clone()`, `.to_string()`)"),
            (Death::StatementEnd, _) => d.note("bind the text with `let` first, or store it with `.to_string()`"),
            (Death::Handed, _) => d.note("leave what is lent to an `Alloc` alone until nothing that was allocated in it is used any more"),
            (Death::Waited, _) => d.note("go through indices and read `self` anew after every `yield`, or keep an owned copy"),
            (Death::Moved, _) => d.note("finish using the view before the move, or keep an owned copy"),
            _ if let Some(note) = self.callback_used_twice(ev.token) => d.note(note),
            _ => d.note("use it before the change, keep an index instead of a view, or make an owned copy first (`.clone()`, `.to_string()`)"),
        }
    }
    pub fn report_poisoned(&mut self, l: LocalId, poison: u32, span: Span) {
        let ev = self.events[poison as usize];
        let service = self.provides.iter().find(|x| x.1 == l).map(|x| x.0);
        let name = match (self.name(l), service) {
            (Some(n), _) => format!("`{n}`"),
            (None, Some(s)) => format!("the handler of `{}`", self.p.ty_str(s)),
            (None, None) => "this value".into(),
        };
        let span = if span.is_none() { ev.span } else { span };
        let msg = match ev.death {
            Death::ScopeEnd | Death::StatementEnd => format!("{name} points into memory that no longer exists"),
            Death::Moved => format!("{name} points into a value that has moved"),
            Death::Handed => format!("{name} lies in memory that is used for something else since"),
            Death::Read => format!("{name} is no longer the only access to what it borrows"),
            _ => format!("{name} points into something that has changed"),
        };
        let d = self.describe(Diag::error("E0502", span, msg), ev, &name);
        if self.is_scope_of_tasks(self.b.locals[l].ty)
            && let Some(d) = self.remedy_for_tasks(ev, d.clone())
        {
            return self.report(d);
        }
        let d = match self.s.tokens.all.get(ev.token as usize) {
            Some(Token::Loan { path, .. }) if self.named.contains_key(&l.0) && matches!(ev.death, Death::Read | Death::Written | Death::Borrowed) => {
                let d = d.note(format!("while {name} is in use, reach the place through it; or name the place again after this line"));
                match path.steps().any(|s| s == Step::Index(None)) {
                    _ if !ev.of_a_part => d,
                    true => d.note("two elements are only separate if their indices are known to differ: test `i != j` first (neither may be a `var`)"),
                    false => d.note("two slices are only separate if they have a common bound, `[..m]` and `[m..]`"),
                }
            }
            _ => match self.copy_that_ended(ev).map(|owner| view_before_the_closure(&owner)).or_else(|| self.remedy_for_what_shows(l, ev)) {
                Some(note) => d.note(note),
                None => self.lead_to_a_silent_type(self.remedy(ev, d), ev.token, matches!(ev.death, Death::ScopeEnd | Death::StatementEnd)),
            },
        };
        self.report(d);
    }
    pub fn report_moved_with_view(&mut self, moved: &Place, token: u32, span: Span) {
        let name = self.place_text(moved);
        let d = Diag::error("E0502", span, format!("`{name}` points into itself, so it cannot move"));
        let d = match self.s.tokens.all[token as usize] {
            Token::Loan { site, .. } if !site.is_none() => d.label(site, "this view of it is stored in it"),
            _ => d,
        };
        self.report(d.note("keep the owner and what points into it in two variables, or store positions instead of views"));
    }
    pub fn report_operand(&mut self, op: &Operand) {
        let ev = self.events[op.poison as usize];
        let span = self.span(op.expr);
        let what = self.text(op.expr).map_or("this value".into(), |t| format!("`{t}`"));
        let msg = match ev.death {
            Death::ScopeEnd | Death::StatementEnd => format!("{what} points into memory that ends before it is used"),
            Death::Borrowed if ev.callee.is_some() && ev.token != ITSELF => format!("{what} is passed to a call that also changes what it points into"),
            _ => format!("{what} changes while the expression around it is still being evaluated"),
        };
        let d = self.describe(Diag::error("E0503", span, msg), ev, &what);
        if self.is_scope_of_tasks(self.b.exprs[op.expr].ty)
            && let Some(d) = self.remedy_for_tasks(ev, d.clone())
        {
            return self.report(d);
        }
        let made_here = if ev.death == Death::ScopeEnd { self.closure_made_below(ev.token, op.expr) } else { None };
        let d = if let Some(closure) = made_here {
            d.note(format!("`{closure}` is made in this block, so what it gives lies in the block's memory: make `{closure}` before the `provide`, and it uses the `Alloc` that is there"))
        } else if matches!(ev.death, Death::ScopeEnd | Death::StatementEnd) { self.lead_to_a_silent_type(self.remedy(ev, d), ev.token, true) } else if let Some(note) = self.callback_used_twice(ev.token) { d.note(note) } else { d.note("compute the arguments first: bind the result of the changing part with `let` on its own line") };
        self.report(d);
    }
    fn closure_made_below(&self, token: u32, mut e: ExprId) -> Option<String> {
        let Some(Token::Region { handler }) = self.s.tokens.all.get(token as usize) else { return None };
        while let ExprKind::Coerce(_, x) = self.b.exprs[e.some()?].kind {
            e = x;
        }
        let ExprKind::Call { callee: Callee::Value(f), .. } = self.b.exprs[e].kind else { return None };
        let ExprKind::Local(l) = self.b.exprs[f].kind else { return None };
        (self.is_alloc_handler(*handler) && self.b.locals[l].span.lo > self.span_of_a_handler(*handler).hi).then(|| self.name(l)).flatten()
    }
    pub fn report_iterated(&mut self, iter: ExprId, poison: u32) {
        let ev = self.events[poison as usize];
        let what = self.text(iter).map_or("the collection".into(), |t| format!("`{t}`"));
        let at = if ev.span.is_none() { self.span(iter) } else { ev.span };
        let d = self.describe(Diag::error("E0502", at, format!("{what} changes while a `for` loop is running over it")), ev, &what);
        let d = d.label(self.span(iter), "the loop reads it here before every iteration").note("loop over an index range instead, collect the changes and apply them after the loop, or `break` right after the change");
        self.report(d);
    }
    pub fn report_given_anew(&mut self, iter: ExprId, span: Span) {
        let what = self.text(iter).map_or("the iterator".into(), |t| format!("`{t}`"));
        self.report(Diag::error("E0502", span, format!("{what} gets a new value while a `for` loop still goes through the old one")).label(self.span(iter), "the loop runs it where it stands").note("keep the new value under a name of its own, and assign it after the loop"));
    }
    pub fn report_closed(&mut self, iter: Span, poison: u32, span: Span) {
        let ev = self.events[poison as usize];
        let msg = match ev.death {
            Death::ScopeEnd | Death::StatementEnd => "what this iterator borrows ends before the iterator does",
            _ => "what this iterator borrows changes before the iterator ends",
        };
        let d = self.describe(Diag::error("E0502", if ev.span.is_none() { span } else { ev.span }, msg), ev, "the iterator");
        self.report(d.label(iter, "a `defer` in it runs when it is left, and reads what it borrows").note("change it after the loop, or run the iterator to its end first"));
    }
    pub fn report_handed_out(&mut self, poison: u32) {
        let ev = self.events[poison as usize];
        let d = self.describe(Diag::error("E0502", ev.span, "this changes what an item points into that was handed out by `yield`"), ev, "the item");
        self.report(d.note("whoever runs this iterator may still hold the item: yield an owned copy, or change nothing the items point into"));
    }
    pub fn report_overlap(&mut self, a: &Operand, b: &Operand, call: Span) {
        let (x, y) = (self.text(a.expr).unwrap_or_else(|| "this value".into()), self.text(b.expr).unwrap_or_else(|| "this value".into()));
        let how = match b.mode {
            Mode::Read => "read",
            Mode::Mut => "changed",
            Mode::Move => "moved",
        };
        let mut d = Diag::error("E0503", self.span(a.expr), format!("`{x}` is passed as `mut` while the same call also gets `{y}`")).label(self.span(b.expr), format!("{how} by the same call here"));
        let indexed = |e: ExprId| matches!(self.b.exprs[e].kind, ExprKind::Index(..) | ExprKind::Slice { .. });
        d = if indexed(a.expr) && indexed(b.expr) {
            d.note("two elements are only separate if their indices are known to differ: test `i != j` first (neither may be a `var`), use `swap(i, j)`, `split_change`, or slices with a common bound `[..m]` and `[m..]`")
        } else {
            let t = self.ty(b.expr);
            let is_single = x == y && t.as_adt().is_some_and(|a| self.p.adts.get(&a.0).is_some_and(|a| a.linear));
            d.note(if is_single { format!("there is one `{y}`, and what is changed is read by nobody else: give the call another one to write into, and `swap` the two when the next step begins with the result") } else { format!("copy what the call needs from `{y}` into a `let` first, or pass separate fields") })
        };
        let _ = call;
        self.report(d);
    }
    pub fn result_span(&self, e: ExprId) -> Span {
        self.span(self.value_of(e))
    }
    pub fn value_of(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Block { tail, .. } | ExprKind::Coerce(_, tail) = self.b.exprs[e].kind
            && tail.is_some()
        {
            e = tail;
        }
        e
    }
    pub fn report_kept(&mut self, t: u32, span: Span) {
        let (from, at) = match self.s.tokens.all[t as usize] {
            Token::Param { local, .. } if matches!(self.b.locals[local].ty.kind(), TyKind::Ptr(_)) => {
                let name = self.root_text(local.0);
                let d = Diag::error("E0504", span, format!("this keeps `{name}`, and nothing says that its memory stays after the call"));
                return self.report(d.note("a pointer that a function gets may come from a view: take the memory from `Alloc` where the type is made, or pass a value of a type that holds the pointer"));
            }
            Token::Loan { root, path, site, .. } => (self.path_text(root, path), site),
            Token::Param { local, .. } => (self.root_text(local.0), Span::NONE),
            _ => return,
        };
        let mut d = Diag::error("E0504", span, format!("this keeps an address in `{from}`, which is only lent here"));
        if !at.is_none() && at != span {
            d = d.label(at, "borrowed here");
        }
        self.report(d.note("a type with a pointer in it owns its memory or shares that of the region: nothing would stop its user from keeping it longer than the loan").note("keep a view (`view T`, `[T]`) instead of the pointer, or take the memory from `Alloc`"));
    }
    fn asked_by(&self, of: DefId, index: usize) -> (String, Option<String>) {
        let sig = if of.is_some() { self.p.fns.get(&of) } else { None };
        match sig.and_then(|s| s.params.get(index)) {
            Some(q) => (format!("parameter `{}` of `{}`", q.name, self.p.defs[of].name), Some(q.name.to_string())),
            None => (format!("parameter {} of this function", index + 1), None),
        }
    }
    fn can_ask_too(&self, t: u32) -> Option<String> {
        let Token::Param { local, .. } = self.s.tokens.all[t as usize] else { return None };
        let q = &self.b.locals[local];
        let is_plain = matches!(q.kind, LocalKind::Param(Mode::Read | Mode::Move)) && !self.is_written_text(local) && owned::never_written(self.p, self.p.bounds_of(self.def), q.ty).is_none();
        let declared = self.p.impls.get(&self.p.defs[self.def].parent).filter(|_| self.runs.is_empty()).and_then(|i| match i.of {
            ImplOf::Trait(t) => Some(t.def),
            ImplOf::Service(s, _) => Some(s),
            ImplOf::Inherent => None,
        });
        let there = match declared {
            Some(d) if self.p.is_std(d) => return None,
            Some(d) => format!(", here and in `{}`", self.p.defs[d].name),
            None => String::new(),
        };
        is_plain.then(|| format!("`{}: {} from ()`{there}", q.name, self.p.ty_str(q.ty)))
    }
    pub fn report_too_short(&mut self, t: u32, into: Lasting, value: ExprId) {
        let (from, at) = match self.s.tokens.all[t as usize] {
            Token::Loan { root, path, site, .. } => (format!("`{}`", self.path_text(root, path)), site),
            Token::Param { local, .. } => (format!("`{}`", self.root_text(local.0)), Span::NONE),
            Token::Region { .. } | Token::Caller { alloc: true } => ("memory from `Alloc`".into(), Span::NONE),
            Token::Caller { alloc: false } => ("something of the caller".into(), Span::NONE),
        };
        let span = self.span(value);
        let given_on = matches!(self.s.tokens.all[t as usize], Token::Param { local, .. } if self.b.locals[local].name == sym::EMPTY);
        let from = if given_on { "what the callback is given".into() } else { from };
        let (what, name) = match into {
            Lasting::Field(f) => (format!("{} holds", owned::field_text(self.p, f)), None),
            Lasting::Param { of, index, .. } => {
                let (what, name) = self.asked_by(of, index);
                (format!("{what} takes"), name)
            }
        };
        let mut d = Diag::error("E0505", span, format!("{what} only what is written in the program, and this may look at {from}"));
        if !at.is_none() && at != span {
            d = d.label(at, "borrowed here");
        }
        d = match into {
            Lasting::Field(f) => d.label(f.span, "declared `from ()` here"),
            Lasting::Param { of, .. } if of.is_some() => d.label(self.p.defs[of].span, format!("declared with `{}: .. from ()` here", name.as_deref().unwrap_or("_"))),
            Lasting::Param { .. } => d,
        };
        let option = self.p.lang.items.get(&sym::OPTION);
        let mut inner = match into {
            Lasting::Field(f) => self.field_of(f.holder, f.variant, f.index).map_or(Ty::ERROR, |f| f.ty),
            Lasting::Param { ty, .. } => ty,
        };
        let mut depth = 0;
        while let TyKind::Adt(d, &[x]) = inner.kind()
            && option == Some(&d)
        {
            inner = x;
            depth += 1;
        }
        let owner = match inner.kind() {
            TyKind::Slice(x) if owned::is_owned(self.p, x) => Some((format!("Vec<{}>", self.p.ty_str(x)), "a copy (`.to_vec()`)")),
            TyKind::Slice(_) => Some(("Vec<String>".into(), "copies of the texts (`.to_string()`)")),
            TyKind::Str => Some(("String".into(), "a copy (`.to_string()`)")),
            _ => None,
        };
        let owner = owner.map(|(name, copy)| ((0..depth).fold(name, |all, _| format!("Option<{all}>")), copy));
        let list = if self.is_a_list(value) { span } else { at };
        let is_list = |x: &Expr| x.span == list && matches!(x.kind, ExprKind::Array(_) | ExprKind::Repeat(..));
        let asks = |c: Callee| match c {
            Callee::Fn { def, .. } | Callee::Trait { method: def, .. } => !self.p.sig(def).needs.is_empty(),
            Callee::Service { .. } | Callee::Value(_) => true,
        };
        let only_runs = |x: &Expr| match x.kind {
            ExprKind::Local(_) => true,
            ExprKind::Call { callee, .. } => asks(callee),
            _ => false,
        };
        let is_known_early = || !self.b.exprs.iter().any(|x| only_runs(x) && list.lo <= x.span.lo && x.span.hi <= list.hi);
        if self.b.exprs.iter().any(is_list) && is_known_early() {
            d = d.note("this list is made when the program runs; `comptime` before it makes it while compiling").insert_before(list, "comptime ");
        } else if let Some((owner, copy)) = owner {
            d = d.note(match into {
                Lasting::Field(_) => format!("a field that takes texts made by the running program owns them: declare it `{owner}` and fill it with {copy}"),
                Lasting::Param { .. } => format!("a function that keeps texts made by the running program owns them: declare the parameter `move {}: {owner}` and give it {copy}", name.as_deref().unwrap_or("..")),
            });
        }
        if given_on {
            d = d.note("or say it in the type of the callback too: `fn(.. from ())`");
        } else if let Some(shown) = self.can_ask_too(t) {
            d = d.note(format!("or let each caller give one that is written in the program: {shown}"));
        }
        self.report(d);
    }
    fn is_a_list(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Coerce(_, x) => self.is_a_list(x),
            ExprKind::Array(_) | ExprKind::Repeat(..) => true,
            _ => false,
        }
    }
    pub fn report_lasting_lent(&mut self, name: String, span: Span) {
        let d = Diag::error("E0507", span, format!("`{name}` cannot be lent as `mut`: its field says `from ()`, and nothing would hold others to that"));
        self.report(d.note("give the field a new value with `=` instead"));
    }
    pub fn check_place_shown_by_a_call(&mut self, c: ClosureId, span: Span, callee: Callee, param: usize) -> bool {
        let ends = self.places_shown[c.0 as usize].is_some() && self.may_give_out_what_it_shows(callee, param) && crate::moved::ends_in_a_place(self.p, self.flows, callee, param);
        if ends {
            self.report_place_shown_by_a_call(c, span, callee);
        }
        ends
    }
    pub fn report_place_shown_by_a_call(&mut self, c: ClosureId, span: Span, callee: Callee) {
        let Some((l, path, site, is_error)) = self.places_shown[c.0 as usize] else { return };
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return };
        let site = if site.is_none() { span } else { site };
        let (owner, name, by) = (self.path_text(l.0, path), self.b.locals[l].name, self.p.defs[def].name);
        let what = match self.p.sig(def).ret {
            _ if is_error => format!("the error of `{by}`"),
            Ty::UNIT => format!("what `{by}` hands on"),
            _ => format!("the result of `{by}`"),
        };
        let d = Diag::error("E0504", site, format!("{what} would point into `{owner}`, which ends with `{by}`"));
        let d = d.label(self.b.locals[l].span, format!("the closure has a `{name}` of its own"));
        self.report(d.note(format!("`{by}` puts the closure into a place of its own, and `{name}` lies in the closure: hand out the value itself, or a copy of the part that is needed, or let `{by}` only call it")));
    }
    pub fn check_place_shown_by_a_task(&mut self, c: ClosureId, span: Span) {
        self.check_place_shown_by_what_ends(c, span, "a task", "the task");
    }
    pub fn check_place_shown_by_one_run(&mut self, c: ClosureId, span: Span) {
        self.check_place_shown_by_what_ends(c, span, "a `once fn`", "its one run");
    }
    pub fn report_result_of_one_run(&mut self, e: ExprId) {
        let d = Diag::error("E0504", self.span(e), "what this `move fn` gives may point into what it owns, which ends with the one run of a `once fn`");
        self.report(d.note("keep the `move fn` as it is, or make the closure where the `once fn` is wanted"));
    }
    pub fn check_closures_run_once(&mut self, generics: &Generics, args: Tys, span: Span) {
        for (g, q) in generics.params.iter().enumerate() {
            let Some(TyKind::Closure(d, c, _)) = args.get(g).map(|t| t.kind()) else { continue };
            if d == self.def && crate::flow::callback_type(Ty::param(g as u32, q.name), generics).is_some_and(|ft| ft.kind == FnKind::Single) {
                self.check_place_shown_by_one_run(ClosureId(c), span);
            }
        }
    }
    fn check_place_shown_by_what_ends(&mut self, c: ClosureId, span: Span, whose: &str, with: &str) {
        let Some((l, path, site, is_error)) = self.places_shown[c.0 as usize] else {
            if whose != "a task" && let Some(l) = self.shows_what_it_took[c.0 as usize].first() {
                let l = &self.b.locals[*l];
                let d = Diag::error("E0504", span, format!("what {whose} gives would point into `{}`, which ends with {with}", l.name));
                self.report(d.label(l.span, format!("the closure takes `{}`", l.name)).note("hand out the value itself, or a copy of the part that is needed, or write `move fn` in the type: what that one took stays as long as it does"));
            }
            return;
        };
        let site = if site.is_none() { span } else { site };
        let owner = self.path_text(l.0, path);
        let what = if is_error { "the error" } else { "the result" };
        let name = self.b.locals[l].name;
        let d = Diag::error("E0504", site, format!("{what} of {whose} would point into `{owner}`, which ends with {with}"));
        let d = d.label(self.b.locals[l].span, format!("the closure has a `{name}` of its own"));
        let closure = &self.b.closures[c];
        let hands_out_a_look = closure.ret.any(&mut |t| {
            let TyKind::Closure(d, k, _) = t.kind() else { return false };
            let inner = &self.b.closures[ClosureId(if d == self.def { k } else { c.0 })];
            !inner.moves && inner.captures.iter().any(|q| q.local == l)
        });
        let mut ways = vec![];
        if closure.moves && whose == "a task" {
            ways.push(format!("leave out `move`: the closure then looks at the `{name}` around it"));
        }
        if hands_out_a_look {
            ways.push(format!("write `move ||` for the closure that it hands out, which then has a `{name}` of its own"));
        } else {
            ways.push("hand out the value itself, or a copy of the part that is needed".to_string());
        }
        if whose != "a task" {
            ways.push("write `move fn` in the type: what that one took stays as long as it does".to_string());
        }
        self.report(d.note(ways.join(", or ")));
    }
    pub fn report_error_escape(&mut self, t: u32, slot: usize, e: ExprId) {
        let known = self.diags.len();
        self.report_escape(t, slot, self.result_span(e), "the error");
        if let Token::Loan { .. } = self.s.tokens.all[t as usize]
            && let Some(way) = self.owned_field(e)
            && let [d] = &mut self.diags[known..]
        {
            d.notes = vec![way];
        }
        if let Token::Region { handler } = self.s.tokens.all[t as usize]
            && self.is_alloc_handler(handler)
            && let Some(callee) = self.fails_from_anywhere(e)
            && let [d] = &mut self.diags[known..]
        {
            d.notes.push(format!("or say in the signature of `{callee}` what its error looks at, as in `fails .. from self`: then it holds nothing from `Alloc`"));
        }
        if let Token::Loan { .. } = self.s.tokens.all[t as usize]
            && let Some(callee) = self.fails_from_anywhere(e)
            && self.is_told_by_its_signature(e)
            && let [d] = &mut self.diags[known..]
        {
            d.notes.push(format!("or say in the signature of `{callee}` what its error looks at: `fails .. from ()` when it only holds texts that are written in the program"));
        }
    }
    pub fn report_result_escape(&mut self, t: u32, slot: usize, e: ExprId) {
        let known = self.diags.len();
        self.report_escape(t, slot, self.result_span(e), "the result");
        if let Token::Loan { .. } = self.s.tokens.all[t as usize]
            && let Some((way, fix)) = self.owned_result(e)
            && let [d] = &mut self.diags[known..]
        {
            d.notes = vec![way];
            d.fix = fix;
            return;
        }
        if let Token::Loan { root, .. } = self.s.tokens.all[t as usize]
            && !self.is_body_local(root)
            && let Some(def) = self.callee_of(self.value_of(e))
            && self.is_told_by_its_signature(e)
            && self.p.sig(def).params.first().is_some_and(|q| q.name == sym::SELF_VALUE)
            && Origin::of(&self.p.sig(def).from, Origin::RESULT).is_none()
            && let [d] = &mut self.diags[known..]
        {
            d.notes.push(format!("or say in the signature of `{}` that its result looks at nothing but its object: `from self`", self.p.defs[def].name));
        }
    }
    fn results(&self, mut waiting: Vec<ExprId>) -> Vec<ExprId> {
        let mut found = vec![];
        while let Some(e) = waiting.pop() {
            let e = self.value_of(e);
            match self.b.exprs[e].kind {
                ExprKind::If { then, els, .. } if els.is_some() => waiting.extend([then, els]),
                ExprKind::Match { arms, .. } => waiting.extend(self.b.arms[arms].iter().map(|a| a.body)),
                _ if self.ty(e) == Ty::NEVER => {}
                _ => found.push(e),
            }
        }
        found
    }
    fn owned_result(&self, e: ExprId) -> Option<(String, Vec<(Span, String)>)> {
        let is_made = |t: &Ty| matches!(t.kind(), TyKind::Adt(d, _) if [sym::STRING, sym::VEC].iter().any(|n| self.p.lang.items.get(n) == Some(&d)));
        let made = self.results(vec![e]).into_iter().map(|e| self.ty(e)).find(is_made)?;
        let at = self.b.sinks.iter().find(|s| s.into == Origin::RESULT && !s.lends.is_none())?.lends;
        let TyKind::Adt(d, args) = made.kind() else { return None };
        let is = |name: Symbol| self.p.lang.items.get(&name) == Some(&d);
        let (fix, copy) = match self.p.sig(self.def).ret.kind() {
            TyKind::Str if is(sym::STRING) => (vec![(at, "String".into())], ".to_string()"),
            TyKind::Slice(t) if is(sym::VEC) && args.first() == Some(&t) => (vec![(Span::new(at.lo, at.lo + 1), "Vec<".into()), (Span::new(at.hi - 1, at.hi), ">".into())], ".to_vec()"),
            _ => return None,
        };
        if !self.runs.is_empty() || Flows::contract(self.p, self.def).0 != self.def {
            return None;
        }
        let is_owned = |e: ExprId| {
            let is_ours = match self.b.exprs[e].kind {
                ExprKind::Local(l) => !matches!(self.b.locals[l].kind, LocalKind::Param(Mode::Read | Mode::Mut) | LocalKind::Borrow | LocalKind::MutBorrow),
                _ => !self.is_place(e),
            };
            self.ty(e) == made && is_ours
        };
        let whole = self.p.ty_str(made);
        let returned = self.b.exprs.iter().filter_map(|e| if let ExprKind::Return(v) = e.kind { Some(v) } else { None });
        let all = self.results(returned.chain([self.b.value.0]).filter(|e| e.is_some()).collect());
        Some(if all.into_iter().all(is_owned) { (format!("write `-> {whole}`: what is made here belongs to the caller then"), fix) } else { (format!("write `-> {whole}`, and `{copy}` where the result is only lent"), vec![]) })
    }
    fn callee_of(&self, e: ExprId) -> Option<DefId> {
        let call = if let ExprKind::Propagate { call, .. } = self.b.exprs[e].kind { call } else { e };
        let ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }, .. } = self.b.exprs[call].kind else { return None };
        Some(def)
    }
    fn is_told_by_its_signature(&self, e: ExprId) -> bool {
        self.callee_of(self.value_of(e)).is_some_and(|def| !crate::shown::tells_by_its_body(self.p, def))
    }
    fn fails_from_anywhere(&self, e: ExprId) -> Option<Symbol> {
        let ExprKind::Propagate { .. } = self.b.exprs[e].kind else { return None };
        let def = self.callee_of(e)?;
        let sig = self.p.sig(def);
        let has_views = sig.params.iter().any(|q| q.ty.any(&mut |t| matches!(t.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::Adt(..))));
        (has_views && Origin::of(&sig.from, Origin::ERROR).is_none()).then(|| self.p.defs[def].name)
    }
    fn owned_field(&self, e: ExprId) -> Option<String> {
        let e = self.value_of(e);
        let TyKind::Adt(d, _) = self.ty(e).kind() else { return None };
        if let ExprKind::Propagate { .. } = self.b.exprs[e].kind {
            return None;
        }
        let adt = self.p.adts.get(&d)?;
        let owned = |t: Ty| match t.kind() {
            TyKind::Str => Some(("String".to_string(), ".to_string()")),
            TyKind::Slice(t) => Some((format!("Vec<{}>", self.p.ty_str(t)), ".to_vec()")),
            _ => None,
        };
        let (variant, field) = match self.b.exprs[e].kind {
            ExprKind::Adt { variant, fields, .. } => {
                let given = &self.b.field_inits[fields];
                let f = given.iter().find(|f| !self.is_constant(self.value_of(f.value)) && owned(adt.variants[variant as usize].fields[f.field as usize].ty).is_some())?;
                (&adt.variants[variant as usize], f.field as usize)
            }
            _ => adt.variants.iter().find_map(|v| Some((v, v.fields.iter().position(|f| owned(f.ty).is_some())?)))?,
        };
        let (ty, copy) = owned(variant.fields[field].ty)?;
        let place = if variant.tuple { format!("`{}({ty})`", variant.name) } else { format!("`{}: {ty}` in `{}`", variant.fields[field].name, variant.name) };
        Some(format!("an error outlives the function, so it owns what it tells: declare {place} and fill it with a copy (`{copy}`)"))
    }
    fn would_help(&mut self, t: u32, into: u32, slot: usize) -> bool {
        let Some(from) = self.source_bit(t) else { return false };
        let Some(flow) = self.flow_when_it_says(into, from) else { return false };
        let sink = match into {
            Origin::RESULT if flow.item != [0; 3] => flow.item,
            Origin::RESULT => flow.result,
            Origin::ERROR => flow.error,
            i => flow.params.get(i as usize).copied().unwrap_or_default(),
        };
        let mask = if into < Origin::ERROR && slot != flow::OWNED { sink[flow::TOP] | sink[flow::DEEP] } else { sink[slot] };
        self.permitted(t, mask, false)
    }
    fn flow_when_it_says(&mut self, into: u32, from: u32) -> Option<flow::Flow> {
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        if is_handler && from == 1 {
            return None;
        }
        let mut said = self.p.sig(self.def).from.to_vec();
        match said.iter_mut().find(|o| o.into == into) {
            Some(o) => o.from |= from,
            None => said.push(Origin { into, from }),
        }
        let handler = is_handler.then(|| self.p.sig(self.def));
        let allocates = self.p.lang.items.get(&sym::ALLOC) == Some(&self.p.defs[contract].parent);
        let tells = self.flow.map_or(flow::Tells::ALL, |f| f.tells.of_contract(is_handler));
        Some(flow::Builder { p: self.p, props: &mut self.s.props }.of_fn(self.p.sig(contract), &said, handler, (self.p.services.contains_key(&self.p.defs[contract].parent), allocates), tells))
    }
    fn text_beside(&self, root: u32) -> Option<String> {
        let made = self.temps.iter().find(|t| *t.1 == root).map(|t| *t.0)?;
        let is_shown = |x: &Expr| matches!(x.kind, ExprKind::Coerce(Coercion::StringToStr, y) if y == made);
        if !self.b.exprs.iter().any(is_shown) {
            return None;
        }
        let (mut ways, mut ends) = (vec![self.b.closures[self.runs.last()?.closure].body], vec![]);
        while let Some(e) = ways.pop() {
            match self.b.exprs[e].kind {
                ExprKind::Closure(_) => continue,
                ExprKind::Return(v) if v.is_some() => ends.push(v),
                _ if ends.is_empty() => ends.push(e),
                _ => {}
            }
            order::children(self.b, e, &mut |x| ways.push(x));
        }
        while let Some(e) = ends.pop() {
            match self.b.exprs[e].kind {
                ExprKind::Str(s) => return Some(format!("{:?}", s.as_str())),
                ExprKind::Local(l) if self.ty(e) == Ty::STR => return Some(self.b.locals[l].name.to_string()),
                ExprKind::Block { tail, .. } if tail.is_some() => ends.push(tail),
                ExprKind::If { then, els, .. } if els.is_some() => ends.extend([els, then]),
                ExprKind::Match { arms, .. } => ends.extend(self.b.arms[arms].iter().map(|a| a.body)),
                ExprKind::Tuple(l) | ExprKind::Array(l) => ends.extend(&self.b.expr_lists[l]),
                ExprKind::Adt { fields, .. } => ends.extend(self.b.field_inits[fields].iter().map(|f| f.value)),
                ExprKind::Coerce(c, x) if c != Coercion::StringToStr => ends.push(x),
                _ => {}
            }
        }
        None
    }
    pub fn report_escape(&mut self, t: u32, slot: usize, span: Span, what: &str) {
        let into = match what {
            "the result" => Some(Origin::RESULT),
            "the error" if self.runs.is_empty() => Some(Origin::ERROR),
            _ => None,
        };
        let helps = into.is_some_and(|into| self.would_help(t, into, slot));
        if let Some(into) = into
            && helps
            && self.flow.and_then(|f| f.sources(into)).is_some_and(|s| self.source_bit(t).is_some_and(|b| s & b == 0))
        {
            return self.report_unlisted(into, t, span);
        }
        if let Some(into) = into
            && helps
            && self.flow.and_then(|f| f.sources(into)).is_none()
            && self.source_of(t).is_some()
        {
            return self.report_unlisted(into, t, span);
        }
        let d = match self.s.tokens.all[t as usize] {
            Token::Loan { root, site, .. } if self.temps.iter().any(|(e, r)| *r == root && matches!(self.b.exprs[*e].kind, ExprKind::Coerce(Coercion::Behind, x) if self.is_place(x))) => {
                Diag::error("E0504", span, format!("{what} is a view behind a trait that is made here, and it ends with this function")).label(site, "put behind the trait here").note("a small value is handed over in registers and has no place of its own that a view could lead to: return the value itself behind the trait, or a view of a field that has the type `any ..`")
            }
            Token::Loan { root, path, site, within, .. } if self.is_a_copy_of_what_stays(root, within) => {
                let owner = self.path_text(root, path);
                let d = Diag::error("E0504", span, format!("{what} would point into the `{owner}` that a `move` closure has of its own, and the closure ends here"));
                d.label(site, "borrowed here").note(view_before_the_closure(&owner)).note("or hand out the value itself, or a copy of the part that is needed")
            }
            Token::Loan { root, path, site, .. } => {
                let owner = self.path_text(root, path);
                let mut d = Diag::error("E0504", span, format!("{what} would point into `{owner}`, which ends here"));
                if self.is_body_local(root) && self.b.locals[LocalId(root)].span != span {
                    d = d.label(self.b.locals[LocalId(root)].span, if self.kind_of(root) == Some(LocalKind::Param(Mode::Move)) { "owned by this function" } else { "local variable" });
                }
                if !site.is_none() && site != span {
                    d = d.label(site, "borrowed here");
                }
                if self.is_body_local(root) && self.param_index(LocalId(root)).is_some_and(|i| self.ends_with_the_iterator(i)) {
                    return self.report(d.note(format!("the iterator keeps a copy of `{owner}` and ends before what it yields: take a slice, which stays with the caller, or yield owned values")));
                }
                match self.text_beside(root).filter(|_| what == "the closure's result") {
                    Some(text) => d.note(format!("`{text}` is a `str`, so the result only shows texts and owns none: write `{text}.to_string()`, then it owns both")),
                    None if what == "the closure's result" && self.is_an_owned_text_shown(root) => d.note("the result is a `str` here, because another closure of the call gives one or the place it goes to asks for one: write `String` there, `let text: String = ..`, and each hands out a text of its own"),
                    None => d.note("hand out the owned value itself, or a copy of the part that is needed (`.to_string()`, `.clone()`)"),
                }
            }
            Token::Region { handler } if !self.is_alloc_handler(handler) => {
                Diag::error("E0504", span, format!("{what} needs a handler that ends with this `provide` block")).label(self.span_of_a_handler(handler), "the handler comes from here").note("let the caller provide the service (add it to `needs`), or collect the result inside the block")
            }
            Token::Region { handler } if self.ends_with_its_call(handler) => {
                Diag::error("E0504", span, format!("{what} uses memory that is freed when this function returns to C")).note(KEPT_BY_C)
            }
            Token::Region { handler } if self.b.closures.iter().any(|c| c.given.iter().any(|g| g.1 == handler)) => {
                Diag::error("E0504", span, format!("{what} holds memory of the `Alloc` that this callback is handed, and the function it is given to does not say that it passes such memory on")).note("its result or error is a type parameter there: take the callback as `fn(..)`, or write out the type that it gives")
            }
            Token::Region { handler } => {
                Diag::error("E0504", span, format!("{what} uses memory that is freed when this `provide` block ends")).label(self.span_of_a_handler(handler), "the block's memory comes from here").note("let the caller provide `Alloc` (`needs Alloc`), or return something that does not need memory")
            }
            Token::Param { local, slot: held } => {
                let name = self.root_text(local.0);
                if self.closure_param(local).is_some() {
                    let is_unsaid = what == "the closure's result" && self.kind_of(local.0) == Some(LocalKind::Param(Mode::Read));
                    let d = Diag::error("E0504", span, format!("{what} would keep a view of `{name}`, which only lives during this call of the closure"));
                    d.note(if is_unsaid { "return an owned copy (`.clone()`, `.to_string()`); a function of yours that takes the callback can also say in its type that the result may come from what it is handed: `fn(x: T) -> U from x`" } else if what == "the callback's argument" { "what this closure is given ends with its call; what it captures may be handed on: `|| f(x)` instead of `|x| f(x)`, or call the callback outside of the closure. Where the callback takes an owned value, a copy does too (`.clone()`, `.to_string()`)" } else { "return an owned copy (`.clone()`, `.to_string()`)" })
                } else if self.is_handler_self(local) && held as usize == flow::PLACE {
                    Diag::error("E0504", span, format!("{what} would point into the handler, whose next call may change it")).note("a service method can only hand out views the handler itself holds, or memory from the caller's `Alloc`")
                } else if self.is_handler_self(local) {
                    Diag::error("E0504", span, format!("{what} would hand out what belongs to the handler")).note("a service method can only hand out views the handler itself holds, or memory from the caller's `Alloc`: hand out a copy (`.clone()`, `.to_string()`)")
                } else if !helps {
                    Diag::error("E0504", span, format!("{what} would hand out what belongs to `{name}`")).note("no `from` in the signature allows it: hand out a copy (`.clone()`, `.to_string()`)")
                } else {
                    Diag::error("E0504", span, format!("{what} takes a view from `{name}` that the signature does not announce")).note(format!("callers rely on the signature: views in a type parameter only come from arguments of that same type, and what `{name}` shares with others is given away only by a signature that says `from {name}` (for a method of a trait, the one in the trait)"))
                }
            }
            Token::Caller { alloc: true } if matches!(what, "the result" | "the error") && self.runs.is_empty() => Diag::error("E0504", span, format!("{what} may be memory of the caller's `Alloc`, and the signature does not say so")).note("others who hold a channel or a lock may put memory of theirs into it: with `needs Alloc` in the signature callers know that what they get may belong to their `Alloc`"),
            Token::Caller { .. } => Diag::error("E0504", span, format!("{what} keeps memory of a service that may end earlier")).note("copy it, or store it in memory from the same `Alloc`"),
        };
        let d = self.lead_to_a_silent_type(d, t, true);
        self.report(d);
    }
    pub fn report_handed_on(&mut self, callee: Option<Callee>, given: ExprId, ft: &FnTy, j: usize) {
        let by = match callee {
            Some(Callee::Fn { def, .. }) => format!("`{}`", self.p.defs[def].name),
            Some(_) => "this call".to_string(),
            None => "whoever gets it here".to_string(),
        };
        let t = self.p.ty_str(ft.params[j].1);
        let d = Diag::error("E0504", self.span(given), format!("{by} may lend this callback a `{t}` that ends with the call, and callers of this method may keep what the callback is lent"));
        self.report(d.note("its type is a parameter where the method is declared: bind it with `Owned` there and hand out owned values, or let the callback take the view itself there, as in `fn(str)`"));
    }
    pub fn report_lost_capture(&mut self, l: LocalId, span: Span) {
        let name = self.root_text(l.0);
        let d = Diag::error("E0508", span, format!("this block takes `{name}`, which is linear, but it may never run")).label(self.b.locals[l].span, "must be finished on every path");
        self.report(d.note(format!("finish `{name}` outside of the block, or give the block to a call that always runs it")));
    }
    pub fn report_lost_in_call(&mut self, callee: DefId, t: Ty, lost: crate::linear::Lost, span: Span) {
        let (name, ty) = (self.p.defs[callee].name, self.p.ty_str(t));
        let d = Diag::error("E0521", span, format!("`{name}` may lose the `{ty}` it is given, which must be finished"));
        let d = lost.at.into_iter().fold(d, |d, (at, why)| d.label(at, why));
        self.report(d.note("it accepts any type, and there is a way through it that drops the value: finish the value yourself before the call, or take the parts apart with `match`"));
    }
    pub fn report_shared_store(&mut self, t: u32, holder: Ty, span: Span) {
        let what = match self.s.tokens.all[t as usize] {
            Token::Loan { root, path, .. } => format!("a view into `{}`", self.path_text(root, path)),
            Token::Param { local, slot } if slot as usize == flow::OWNED => format!("what `{}` owns", self.root_text(local.0)),
            Token::Param { local, .. } => format!("a view from `{}`", self.root_text(local.0)),
            Token::Region { .. } => "memory of this `provide` block".into(),
            Token::Caller { alloc: true } => "memory of the caller's `Alloc`".into(),
            Token::Caller { .. } => "memory of a service".into(),
        };
        let note = match self.s.tokens.all[t as usize] {
            Token::Loan { root, .. } if self.is_body_local(root) => format!("everyone who can reach the channel or the lock may read it later: put in an owned copy, for a channel with a type such as `Channel<String>`, or make the channel in a function that takes `{}` as a parameter", self.root_text(root)),
            Token::Param { local, slot } if slot as usize == flow::OWNED => format!("nothing says that `{}` has its memory from the same `Alloc` as the channel or the lock: put in a copy (`.clone()`), or do this in a function with `needs Alloc` that takes both as parameters", self.root_text(local.0)),
            _ => "everyone who can reach the channel or the lock may read it later: put in a value that owns its memory, made with the same `Alloc` as the channel or the lock, or do this outside of the `provide` block".into(),
        };
        let holder = self.p.ty_str(crate::shared::content(holder));
        self.report(Diag::error("E0520", span, format!("this puts {what} in a `{holder}`, where it could be read after it ends")).note(note));
    }
    pub fn report_link(&mut self, t: u32, (holder, cell): (Ty, ExprId), homes: &[u32], span: Span) {
        let what = match self.s.tokens.all[t as usize] {
            Token::Loan { root, path, .. } => format!("a view into `{}`", self.path_text(root, path)),
            Token::Param { local, .. } => format!("what `{}` holds", self.root_text(local.0)),
            Token::Region { .. } => "memory of a `provide` block".into(),
            Token::Caller { alloc: true } => "memory of the caller's `Alloc`".into(),
            Token::Caller { .. } => "memory of a service".into(),
        };
        let of = holder;
        let holder = self.p.ty_str(crate::shared::content(holder));
        let d = Diag::error("E0520", span, format!("this puts {what} in a cell behind a `{holder}`, and both may not live equally long")).note("cells hold only `Ref`s that were made with the same `Alloc` as the cell, and no views of local variables");
        let d = match self.s.tokens.all[t as usize] {
            Token::Region { handler } if self.is_alloc_handler(handler) => d.label(self.span_of_a_handler(handler), "freed when this block ends"),
            _ => d,
        };
        let mut parts = vec![];
        if let Some((d, args)) = crate::shared::content(of).as_adt().filter(|(d, _)| !self.p.is_handle(*d)) {
            parts.extend(self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).map(|f| f.held().subst(args)));
        }
        let parts: Vec<u32> = parts.into_iter().map(|t| self.props(t)).collect();
        let holds_both = parts.iter().any(|k| k & props::REFS != 0) && parts.iter().any(|k| k & (props::V0 | props::V1) != 0 && k & props::REFS == 0);
        let d = if holds_both { d.note(format!("a `{holder}` holds a view and a cell, so a function that is given one may put the first into the second: hand it the cell alone where that is all it needs")) } else { d };
        if let Some((into, from)) = self.says_who_fills(t, homes) {
            let d = self.say_from(d, into, from);
            return self.report_unannounced(d, into, t);
        }
        let is_of_one_run = matches!(self.s.tokens.all[t as usize], Token::Param { local, .. } if homes.iter().any(|h| self.are_of_one_run(local, *h)));
        let way = self.kept_in_a_var(t, of, cell).filter(|_| !is_of_one_run).or_else(|| self.way_into_a_cell(t, homes));
        self.report(way.into_iter().fold(d, Diag::note));
    }
    fn says_who_fills(&mut self, t: u32, homes: &[u32]) -> Option<(u32, u32)> {
        let of = |h: u32| if let Token::Param { local, .. } = self.s.tokens.all[h as usize] { self.param_index(local) } else { None };
        let into = homes.first().and_then(|h| of(*h)).filter(|i| homes.iter().all(|h| of(*h) == Some(*i)))? as u32;
        let from = of(t).filter(|i| *i as u32 != into && *i < Origin::MOST && !self.checks_contract)?;
        let listed = self.flow.and_then(|f| f.sources(into)).unwrap_or(0);
        let flow = self.flow_when_it_says(into, listed | 1 << from)?;
        (listed >> from & 1 == 0 && homes.iter().all(|h| self.is_told_by(&flow, t, *h))).then_some((into, 1 << from))
    }
    fn are_of_one_run(&self, l: LocalId, other: u32) -> bool {
        let Token::Param { local, .. } = self.s.tokens.all[other as usize] else { return false };
        matches!((self.closure_param(l), self.closure_param(local)), (Some(a), Some(b)) if a.0 == b.0 && a.1 != b.1)
    }
    fn kept_in_a_var(&self, t: u32, holder: Ty, cell: ExprId) -> Option<String> {
        let l = self.lent_to_a_closure(t).filter(|l| self.b.locals[*l].ty == Ty::STR && matches!(holder.kind(), TyKind::Adt(_, &[Ty::STR])))?;
        let ExprKind::Local(held) = self.b.exprs[cell.some()?].kind else { return None };
        let is_made_here = matches!(self.b.locals[held].kind, LocalKind::Var);
        let (name, cell) = (self.name(l)?, self.name(held).filter(|_| is_made_here)?);
        let owns = self.b.closures.iter().any(|c| c.kind == FnKind::Owned && c.params.iter().any(|q| q.local == l));
        let how = if owns { ", in a closure without `move`" } else { "" };
        Some(format!("`{name}` is lent for one run of the closure only: make `{cell}` a `var` with a text of its own, `var {cell} = \"..\".to_string()`, and write `{cell} = {name}.to_string()` here{how}"))
    }
    fn way_into_a_cell(&self, t: u32, homes: &[u32]) -> Option<String> {
        const OF_A_SERVICE: &str = "what a service lends ends with its handler: hand it to a function that takes it as a parameter and makes the cell";
        let for_callers = || format!("who calls `{}` cannot see what it puts in a cell: write `mut self`, and keep an owned copy or what is moved in in a field of `self` that is no cell", self.p.defs[self.def].name);
        let by_contract = self.checks_contract || Flows::contract(self.p, self.def).1;
        let is_home_known = !homes.is_empty() && homes.iter().all(|h| self.region_of(*h).is_known());
        match self.s.tokens.all[t as usize] {
            Token::Loan { root, .. } if self.is_body_local(root) && self.runs.first().is_none_or(|r| self.s.state.born[root as usize] <= r.born) => {
                let name = self.b.locals[LocalId(root)].name;
                (name != sym::EMPTY).then(|| format!("a cell may hold a view of what was there before it: make the cell too in a function that takes `{name}` as a parameter"))
            }
            Token::Loan { .. } => None,
            Token::Param { local, .. } if homes.iter().any(|h| self.are_of_one_run(local, *h)) => Some(CELL_OF_A_CALLBACK.into()),
            _ if let Some(l) = self.lent_to_a_closure(t) => self.way_out_of_a_closure(t, Some(("keep an owned copy in a `var` or a list instead of a cell".into(), self.b.locals[l].ty))),
            Token::Param { .. } | Token::Caller { alloc: true } if by_contract => Some(for_callers()),
            Token::Param { local, .. } if self.param_index(local).is_some() => Some("take what goes into the cell as a view of its own, such as `text: str`, and write `from text` after the type of the parameter that leads to the cell".into()),
            Token::Region { handler } if !self.is_alloc_handler(handler) => Some(OF_A_SERVICE.into()),
            Token::Caller { alloc: false } => Some(OF_A_SERVICE.into()),
            _ if !is_home_known || matches!(self.s.tokens.all[t as usize], Token::Param { .. }) => Some("where the cell comes from is not known here: put this into it in a function that takes the cell as a parameter and is called by its name, and what a service hands out in a method of that service".into()),
            _ => Some("make both under the same `Alloc`: what goes into the cell before the block, or the cell inside of it".into()),
        }
    }
    fn is_a_copy_of_what_stays(&self, root: u32, within: u32) -> bool {
        self.kept_by(root, within).is_some() && if self.runs.is_empty() { self.kind_of(root) == Some(LocalKind::Param(Mode::Read)) } else { !self.born_in_run(root) }
    }
    pub fn report_stored(&mut self, t: u32, l: LocalId, slot: usize, span: Span) {
        if let Token::Loan { root, path, site, within, .. } = self.s.tokens.all[t as usize]
            && self.is_a_copy_of_what_stays(root, within)
        {
            let (owner, name) = (self.path_text(root, path), self.root_text(l.0));
            let d = Diag::error("E0505", span, format!("this stores a view into the `{owner}` that a `move` closure has of its own in `{name}`, which lives longer than the closure"));
            return self.report(d.label(site, "borrowed here").note(view_before_the_closure(&owner)).note("or store an owned copy (`.to_string()`, `.clone()`) or an index"));
        }
        let own = self.param_index(l);
        let helps = self.checks_contract || own.is_none() || own == self.source_of(t) || own.is_some_and(|own| self.would_help(t, own as u32, slot));
        let goes_both_ways = self.stored_by_a_call && !self.checks_contract && self.source_of(t).is_some_and(|i| self.is_a_callback(i)) && !own.is_some_and(|i| self.is_a_callback(i) || self.flow.is_some_and(|f| f.sources(i as u32).is_some()));
        if matches!(self.s.tokens.all[t as usize], Token::Region { .. }) && self.diags.iter().any(|d| d.code == "E0519") {
            return;
        }
        let name = self.root_text(l.0);
        let from = match self.s.tokens.all[t as usize] {
            Token::Loan { root, path, .. } => format!("a view into `{}`", self.path_text(root, path)),
            Token::Param { local, .. } => format!("a view from `{}`", self.root_text(local.0)),
            Token::Region { handler } if self.ends_with_its_call(handler) => "memory of this call".into(),
            Token::Region { .. } => "memory of this `provide` block".into(),
            Token::Caller { alloc: true } => "memory of `Alloc`".into(),
            Token::Caller { .. } => "memory of a service".into(),
        };
        let d = Diag::error("E0505", span, format!("this stores {from} in `{name}`, which the caller keeps"));
        let held = self.b.locals[l].ty;
        let runs = (flow::Builder { p: self.p, props: &mut self.s.props }).starts_tasks(held);
        let d = match self.s.tokens.all[t as usize] {
            Token::Region { handler } if self.ends_with_its_call(handler) => d.note(KEPT_BY_C),
            Token::Region { handler } if runs => d.label(self.span_of_a_handler(handler), "freed when this block ends").note(format!("a task in `{name}` may still run then: write the `provide` around the scope these tasks belong to, or give the block a scope of its own with `Io.scope(|mut tasks| ..)`, which waits for its tasks")),
            Token::Region { handler } => d.label(self.span_of_a_handler(handler), "freed when this block ends").note(format!("fill `{name}` outside the `provide` block, or build a local value and copy the result")),
            Token::Loan { root, .. } if root == l.0 => d.note(format!("`{name}` would point into itself: store an index or an owned copy (`.to_string()`, `.clone()`)")),
            _ => match self.source_of(t).filter(|_| self.param_index(l).is_some()) {
                Some(i) if self.comes_out_of_calls(l, i, helps) => d.note(format!("the cell comes out of a call here, and no `from` says that `{}` may go into it: take the cell itself as a parameter, such as `cell: Ref<T>`, and let the caller find it", self.root_text(self.b.params[i].0))),
                Some(i) if !helps => d.note(format!("no `from` in the signature allows it: {}", self.instead_of_a_view(self.param_index(l).unwrap_or(0) as u32, i))),
                Some(i) if self.param_index(l) == Some(i) && self.lends_its_cells(l) => self.say_who_may_link(d, l),
                Some(i) if goes_both_ways => d.note(format!("what is called here may also store the other way round, which no `from` can say: store it right here (`{name}.. = ..`) and write `from {}` after the type of `{name}`; otherwise {}", self.root_text(self.b.params[i].0), self.instead_of_a_view(self.param_index(l).unwrap_or(0) as u32, i))),
                Some(i) => self.say_from(d, self.param_index(l).unwrap_or(0) as u32, 1 << i),
                None if let (Some(i), Some(b)) = (self.param_index(l), self.source_bit(t).filter(|b| *b == Origin::ALLOC)) => self.say_from(d, i as u32, b),
                None if let (Some(into), Token::Param { local, .. }) = (self.closure_param(l), self.s.tokens.all[t as usize]) && self.closure_param(local).is_some_and(|of| of.0 == into.0 && of.1 != into.1) => d.note(self.type_that_says(into, local)),
                None if self.closure_param(l).is_some_and(|(r, i)| !self.runs[r].body.shows_captured(i as u32)) => d.note(KEEPS_CAPTURED),
                None if runs && matches!(self.s.tokens.all[t as usize], Token::Loan { .. }) => d.note("a task may still run when this function has returned: `move ||` gives the task what it uses"),
                None if runs => d.note("a task may still run when the service has ended, and the caller cannot see that from the signature").note("write a function that takes `mut tasks: Tasks<..>` as its own parameter instead of a method of a trait, a service or a callback, or start the tasks in a scope of their own with `Io.scope(|mut tasks| ..)`, which waits for them"),
                None if slot == flow::OWNED && !self.has_alloc() && matches!(self.s.tokens.all[t as usize], Token::Param { local, .. } if self.closure_param(local).is_some()) => {
                    d.note(format!("nothing says that both have their memory from the same `Alloc`: write `needs Alloc` at `{}`", self.p.defs[self.def].name))
                }
                None if self.param_index(l).is_some() && let Some(ended) = self.ends_here(t) => {
                    let what = self.root_text(ended.0);
                    let way = match self.b.locals[ended].kind {
                        LocalKind::Param(_) if self.checks_contract => format!("store `{what}` itself or an owned copy (`.to_string()`, `.clone()`)"),
                        LocalKind::Param(_) => format!("take `{what}` without `move`, with `from {what}` after the type of `{name}`, or store an owned copy (`.to_string()`, `.clone()`)"),
                        _ => format!("store an owned copy (`.to_string()`, `.clone()`), or let the caller make `{what}` and hand it in"),
                    };
                    d.note(format!("`{what}` ends with this function, and no signature can change that: {way}"))
                }
                None if let Some(note) = self.way_out_of_a_closure(t, None) => d.note(note),
                None => d.note("the caller cannot see from the signature that the two are connected").note("store an owned copy (`.to_string()`, `.clone()`), store an index, or return the collection instead of filling a `mut` parameter"),
            },
        };
        let d = self.may_say_exclusive(d, l);
        if !helps || goes_both_ways || matches!(self.s.tokens.all[t as usize], Token::Loan { root, .. } if root == l.0) {
            return self.report(d);
        }
        self.report_unannounced(d, self.param_index(l).map_or(Origin::RESULT, |i| i as u32), t);
    }
    fn comes_out_of_calls(&self, l: LocalId, source: usize, helps: bool) -> bool {
        let t = self.b.locals[self.b.params[source]].ty;
        let gives_no_cell = matches!(t.kind(), TyKind::Param(..)) && !self.is_a_callback(source) && self.p.bounds_of(self.def).iter().all(|b| b.ty != t || self.p.is_std(b.trait_.def));
        self.stored_by_a_call && gives_no_cell && self.param_index(l).is_some_and(|own| own == source || !helps && self.is_a_callback(own))
    }
    fn is_a_callback(&self, param: usize) -> bool {
        let none = Generics::default();
        flow::callback_type(self.b.locals[self.b.params[param]].ty, self.sig.map_or(&none, |s| &s.generics)).is_some()
    }
    fn lends_its_cells(&mut self, l: LocalId) -> bool {
        self.kind_of(l.0) != Some(LocalKind::Param(Mode::Mut)) && (self.stored_by_a_call || self.props(self.b.locals[l].ty) & (props::REFS | props::GENERIC) != 0)
    }
    fn say_who_may_link(&self, d: Diag, l: LocalId) -> Diag {
        let name = self.root_text(l.0);
        let is_of_a_trait = self.param_index(l) == Some(0) && self.sig.is_some_and(|s| s.has_self) && (self.checks_contract || self.p.traits.contains_key(&self.p.defs[self.def].parent));
        let copy = "store an owned copy (`.to_string()`, `.clone()`) or an index";
        if is_of_a_trait {
            return d.note(format!("a caller who only knows the trait cannot see that one part of `self` is stored in another: write `mut self` in the trait and here, or do it in a method of the type itself, which is called directly; otherwise {copy}"));
        }
        let is_lent = self.kind_of(l.0) == Some(LocalKind::Param(Mode::Read)) && self.param_index(l).is_some_and(|i| !self.is_a_callback(i));
        let shown = if is_lent { format!("write `mut {name}`, or take the two as parameters of their own") } else { "take the two as parameters of their own".to_string() };
        d.note(format!("a caller cannot see that one part of `{name}` is stored in another: {shown}; otherwise {copy}"))
    }
    fn source_of(&self, t: u32) -> Option<usize> {
        let l = match self.s.tokens.all[t as usize] {
            Token::Param { local, .. } => local,
            Token::Loan { root, .. } if self.is_body_local(root) && self.kind_of(root) != Some(LocalKind::Param(Mode::Move)) => LocalId(root),
            _ => return None,
        };
        self.param_index(l).filter(|i| *i < Origin::MOST)
    }
    pub fn ends_here(&self, t: u32) -> Option<LocalId> {
        let Token::Loan { root, .. } = self.s.tokens.all[t as usize] else { return None };
        (self.is_body_local(root) && !matches!(self.kind_of(root), Some(LocalKind::Param(Mode::Read | Mode::Mut)))).then_some(LocalId(root))
    }
    pub fn source_bit(&self, t: u32) -> Option<u32> {
        match self.s.tokens.all[t as usize] {
            Token::Caller { alloc: true } => Some(Origin::ALLOC),
            _ => self.source_of(t).map(|i| 1 << i),
        }
    }
    fn is_an_owned_text_shown(&self, root: u32) -> bool {
        let shown = |e: ExprId| self.b.exprs.iter_enumerated().any(|(_, x)| matches!(x.kind, ExprKind::Coerce(Coercion::StringToStr, x) if x == e));
        self.runs.last().is_some_and(|r| self.b.closures[r.closure].ret == Ty::STR) && self.temps.iter().any(|(e, r)| *r == root && shown(*e))
    }
    fn holder_name(&self, into: u32) -> String {
        match into {
            Origin::RESULT => "the result".into(),
            Origin::ERROR => "the error".into(),
            i => format!("`{}`", self.root_text(self.b.params[i as usize].0)),
        }
    }
    fn instead_of_a_view(&self, into: u32, source: usize) -> String {
        let of = |i: usize| self.b.params.get(i).map(|l| self.b.locals[*l].ty);
        let held = if into == Origin::RESULT { self.sig.map(|s| s.ret) } else { of(into as usize) };
        let from = of(source).map(|t| props::silent_handles(self.p, t)).unwrap_or_default();
        match held.map(|t| props::silent_handles(self.p, t)).unwrap_or_default().iter().find(|h| from.contains(h)) {
            Some(h) => self.may_say_many(*h),
            None => "store an owned copy (`.to_string()`, `.clone()`) or an index".into(),
        }
    }
    fn may_say_many(&self, h: DefId) -> String {
        let name = self.p.defs[h].name;
        let kept: Vec<String> = self.p.adts[&h].variants.iter().flat_map(|v| &v.fields).filter(|f| self.p.holds_memory(f.ty)).map(|f| format!("lasting({}, 1)", f.name)).collect();
        format!("store an index, or a copy with memory of its own; where many `{name}` may lead to one place, which lasts as long as its `Alloc`, the module of `{name}` can say so: `invariant {}` in the type, or `impl Copy for {name}`", kept.join(" && "))
    }
    fn may_say_exclusive(&self, d: Diag, l: LocalId) -> Diag {
        if !self.filled_by_a_call || self.b.locals[l].kind != LocalKind::Param(Mode::Read) {
            return d;
        }
        let Some(h) = props::silent_handles(self.p, self.b.locals[l].ty).first().copied() else { return d };
        let (name, whole) = (self.p.defs[h].name, self.root_text(l.0));
        let part = if self.b.locals[l].ty.as_adt().is_some_and(|x| x.0 == h) { String::new() } else { format!(": give the call only what it needs of `{whole}`, such as the text that it reads") };
        d.note(format!("a `{name}` is known by its `ptr`, so what is called here with `{whole}` may put memory into it without `mut`{part}"))
            .note(format!("where a `{name}` changes only through `mut`, as a `Vec` does, its module can say so: `@exclusive` above `{name}`. The compiler looks whether the module keeps to it, and what it cannot see there is recorded as an assumption: never write it where a method with a plain `self` changes what the `ptr` leads to, or where two `{name}` may lead to one place"))
    }
    fn say_from(&mut self, d: Diag, into: u32, source: u32) -> Diag {
        let what = self.holder_name(into);
        if source == Origin::ALLOC && self.checks_contract && into == 0 && self.sig.is_some_and(|s| s.has_self) && !Flows::contract(self.p, self.def).1 {
            return d.note("a caller who only knows the trait cannot see that memory of its `Alloc` goes into something `self` leads to: write `mut self` in the trait and here, take what is filled as a parameter of its own, or do it in a method of the type itself, which is called directly".to_string());
        }
        if source == Origin::ALLOC && self.checks_contract && into == 0 {
            return d.note("the memory is from the `Alloc` of whoever calls the service, which may end before the handler: leave `needs Alloc` out of the service and write it only here, then it is the `Alloc` that the handler is provided under".to_string());
        }
        if source == Origin::ALLOC && into < Origin::ERROR && self.sig.is_some_and(|s| !s.needs.iter().any(|n| self.is_alloc(*n))) {
            return d.note(format!("nothing says that both have their memory from the same `Alloc`: write `needs Alloc` at `{}`", self.p.defs[self.def].name));
        }
        if source == Origin::ALLOC && self.flow.and_then(|f| f.sources(into)).is_some_and(|s| s & Origin::ALLOC != 0) {
            return d;
        }
        if source == Origin::ALLOC {
            let own = if into >= Origin::ERROR { 0 } else { 1 << into };
            let clause = self.clause(self.flow.and_then(|f| f.sources(into)).unwrap_or(0) & !own | source);
            return d.note(format!("the signature has to say it: `{}` after the type of {what}", clause.trim_start()));
        }
        let source = source.trailing_zeros() as usize;
        let is_in_vain = self.may_not_say(into, source);
        let name = |i: usize| self.root_text(self.b.params[i].0);
        let copy = self.instead_of_a_view(into, source);
        let is_said = source as u32 != into && self.sig.and_then(|s| Origin::of(&s.from, into)).is_some_and(|from| from >> source & 1 != 0);
        if is_in_vain || is_said {
            return d.note(copy);
        }
        if self.checks_contract && into == 0 && Flows::contract(self.p, self.def).1 {
            return d.note(format!("a handler keeps only what is moved into it: `move {}` in the service and here; otherwise {copy}", name(source)));
        }
        let listed = self.flow.filter(|_| into >= Origin::ERROR || source as u32 == into).and_then(|f| f.sources(into)).unwrap_or(0);
        let clause = self.clause(listed | 1 << source);
        if self.checks_contract && self.p.is_std(Flows::contract(self.p, self.def).0) {
            return d.note(format!("the declaration belongs to `std` and cannot say more: {copy}"));
        }
        if self.checks_contract {
            let of_self = self.sig.filter(|s| into == 0 && s.has_self).map_or("", |s| if s.params[0].mode == Mode::Mut { "mut self " } else { "self " });
            return d.note(format!("the declaration of the method has to say that {what} may hold views of it: `{of_self}{}`; otherwise {copy}", clause.trim_start()));
        }
        let brackets = if self.b.sinks.iter().any(|s| s.into == into && into < Origin::ERROR && !s.lends.is_none()) { ", with brackets around the type" } else { "" };
        d.note(format!("the signature has to say it: `{}` after the type of {what}{brackets}; otherwise {copy}", clause.trim_start()))
    }
    fn report_unannounced(&mut self, d: Diag, into: u32, t: u32) {
        let known = self.diags.len();
        self.report(d);
        if self.diags.len() > known
            && let Some(source) = self.source_bit(t).filter(|b| !self.checks_contract && (*b != Origin::ALLOC || into < Origin::ERROR || self.flow.and_then(|f| f.sources(into)).is_some()))
        {
            self.unannounced.push((known, into, source));
        }
    }
    pub fn report_unlisted(&mut self, into: u32, t: u32, span: Span) {
        let Some(source) = self.source_bit(t) else { return };
        let one = self.s.sets.one(t);
        self.note_sources(into, [one, Set::EMPTY]);
        let owns_all = into == Origin::RESULT && self.sig.is_some_and(|s| self.props(s.ret) & (props::V0 | props::V1) == 0);
        let held = match source {
            Origin::ALLOC => "memory of `Alloc`".to_string(),
            _ if owns_all => format!("memory that may belong to `{}`", self.root_text(self.b.params[source.trailing_zeros() as usize].0)),
            _ => format!("a view from `{}`", self.root_text(self.b.params[source.trailing_zeros() as usize].0)),
        };
        let unsaid = if self.flow.and_then(|f| f.sources(into)).is_some() { "`from` does not list" } else { "the signature does not say" };
        let d = Diag::error("E0504", span, format!("{} holds {held}, which {unsaid}", self.holder_name(into)));
        let d = self.say_from(d, into, source);
        let is_listed = into >= Origin::ERROR && self.flow.and_then(|f| f.sources(into)).is_some();
        let d = if is_listed { self.lead_to_a_silent_type(d, t, false) } else { d };
        if d.fix.is_empty() { self.report_unannounced(d, into, t) } else { self.report(d) }
    }
    pub fn report_kept_capture(&mut self, given: ExprId, into: u32) {
        let d = Diag::error("E0505", self.span(given), format!("this callback may store a view it captured in argument {}, which the type it is used as rules out", into + 1));
        self.report(d.note(KEEPS_CAPTURED));
    }
    pub fn report_wide_callback(&mut self, given: ExprId, into: u32, sources: u32) {
        let d = self.wide_callback(given, into, sources);
        let known = d.fix.len();
        let d = if into >= Origin::ERROR { self.lead_to_the_type_of(d, given, into) } else { d };
        self.report(if d.fix.len() > known { d } else { d.note(TYPE_OF_CALLBACK) });
    }
    pub fn report_lent_callback(&mut self, given: ExprId, into: u32, sources: u32) {
        let d = self.wide_callback(given, into, sources);
        let d = if into >= Origin::ERROR { self.lead_to_the_type_of(d, given, into) } else { d };
        self.report(d.note("return an owned copy (`.clone()`, `.to_string()`); where the function that calls it lends nothing of its own, the type there can also say so: `fn(x: T) -> U from x`"));
    }
    fn type_that_says(&self, (run, into): (usize, usize), source: LocalId) -> String {
        let params = &self.b.closures[self.runs[run].closure].params;
        let shown = |i: usize, l: LocalId| {
            let local = &self.b.locals[l];
            let from = if i == into { format!(" from {}", self.b.locals[source].name) } else { String::new() };
            let mode = if local.kind == LocalKind::Param(Mode::Mut) { "mut " } else { "" };
            format!("{mode}{}: {}{from}", local.name, self.p.ty_str(local.ty))
        };
        format!("the callback says it with `from`, and so does the type it is used as: `|{}|`", params.iter().enumerate().map(|(i, p)| shown(i, p.local)).collect::<Vec<_>>().join(", "))
    }
    fn wide_callback(&mut self, given: ExprId, into: u32, sources: u32) -> Diag {
        let nth = |i: usize| ["first", "second", "third", "fourth", "fifth", "sixth"].get(i).map_or(format!("argument {}", i + 1), |n| format!("{n} argument"));
        let from = flow::bits(sources as u64).map(|i| format!("its {}", nth(i))).collect::<Vec<_>>().join(" and ");
        let (code, what) = if into == Origin::RESULT { ("E0504", "return".to_string()) } else if into == Origin::ERROR { ("E0504", "fail with".to_string()) } else { ("E0505", format!("store in its {}", nth(into as usize))) };
        Diag::error(code, self.span(given), format!("this callback may {what} a view of {from}, which the type it is used as does not say"))
    }
    fn clause(&self, sources: u32) -> String {
        let names: Vec<String> = self.b.params.iter().take(Origin::MOST).enumerate().filter(|(i, _)| sources >> i & 1 != 0).map(|(_, l)| self.b.locals[*l].name.to_string()).chain((sources & Origin::ALLOC != 0).then(|| "Alloc".into())).collect();
        match &names[..] {
            [] => String::new(),
            [one] => format!(" from {one}"),
            _ => format!(" from ({})", names.join(", ")),
        }
    }
    pub fn announce(&mut self) {
        let may_name_alloc = self.sig.is_some_and(|s| s.needs.iter().any(|n| self.is_alloc(*n)));
        for (k, into, source) in std::mem::take(&mut self.unannounced) {
            if source == Origin::ALLOC && !may_name_alloc || source != Origin::ALLOC && self.may_not_say(into, source.trailing_zeros() as usize) {
                continue;
            }
            let Some((at, bare)) = self.b.sinks.iter().find(|s| s.into == into).map(|s| (s.at, s.lends)) else { continue };
            let own = if into >= Origin::ERROR { 0 } else { 1 << into };
            if source == own && self.b.locals[self.b.params[into as usize]].kind != LocalKind::Param(Mode::Mut) {
                continue;
            }
            let listed = self.flow.and_then(|f| f.sources(into)).unwrap_or(0);
            let own = if source == own || listed & own != 0 && listed != own { 0 } else { own };
            let sources = (listed | Origin::of(&self.stored, into).unwrap_or(0) | source) & !own;
            let named = sources & !Origin::ALLOC;
            let sources = if named != 0 && self.promised(into, Some(named)) == self.promised(into, Some(sources)) { named } else { sources };
            let text = self.clause(if sources == 0 { 1 << into } else { sources });
            if into < Origin::ERROR && !bare.is_none() {
                self.diags[k].fix.push((Span::new(bare.lo, bare.lo), "(".into()));
                self.diags[k].fix.push((at, format!("){text}")));
            } else {
                self.diags[k].fix.push((at, text));
            }
        }
    }

    fn named_behind_else(&self, moved: Span) -> Option<(LocalId, &'static str)> {
        self.b.stmts.raw.iter().find_map(|s| {
            let StmtKind::Let { pat, init, .. } = s.kind else { return None };
            if init.is_none() {
                return None;
            }
            let (value, block, found) = match self.b.exprs[init].kind {
                ExprKind::ElseOption { value, block } => (value, block, "Some"),
                ExprKind::ElseResult { value, block } => (value, block, "Ok"),
                _ => return None,
            };
            let PatKind::Bind { local, sub } = self.b.pats[pat].kind else { return None };
            let is_plain = sub.is_none() && !self.b.locals[local].mutable && moved.lo.checked_sub(self.b.locals[local].span.hi) == Some(" = ".len() as u32) && self.b.exprs[self.value_of(block)].ty == Ty::NEVER;
            (is_plain && self.span(value) == moved).then_some((local, found))
        })
    }

    fn is_constant(&self, e: ExprId) -> bool {
        e.is_some()
            && match self.b.exprs[e].kind {
                ExprKind::Const(..) | ExprKind::Comptime(_) => true,
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(_, b) => self.is_constant(b),
                _ => false,
            }
    }
    pub fn report_move_from_borrow(&mut self, pl: &Place, t: Ty, span: Span) {
        let name = self.place_text(pl);
        let ty = self.p.ty_str(t);
        if self.is_constant(pl.expr) {
            return self.report(Diag::error("E0506", span, format!("`{name}` is a constant, so its `{ty}` cannot be moved out")).note("a constant is only read; `.clone()` makes a copy that can be kept and changed"));
        }
        if ty == name && pl.root != NOWHERE && self.is_body_local(pl.root) && let LocalKind::Param(Mode::Read) = self.b.locals[LocalId(pl.root)].kind {
            let d = Diag::error("E0506", span, format!("`{name}` is only borrowed here, so its items cannot be taken out"));
            return self.report(d.label(self.b.locals[LocalId(pl.root)].span, format!("write `move {name}`: whoever goes through an iterator uses it up")));
        }
        let mut d = Diag::error("E0506", span, format!("`{name}` is only borrowed here, so its `{ty}` cannot be moved out"));
        if pl.root != NOWHERE && self.is_body_local(pl.root) {
            let l = &self.b.locals[LocalId(pl.root)];
            d = match l.kind {
                LocalKind::Param(Mode::Read) if pl.path.is_root() => d.label(l.span, format!("write `move {}` to take ownership", l.name)),
                LocalKind::Param(_) => d.label(l.span, "borrowed from the caller"),
                LocalKind::Borrow | LocalKind::MutBorrow => d.label(l.span, "borrowed by this pattern"),
                _ => d,
            };
        }
        if let Some((name, found)) = self.named_behind_else(span) {
            d = d.note(format!("only to look at it: `let {found}({}) = .. else {{ .. }}`", self.b.locals[name].name));
            let at = self.b.locals[name].span;
            d = d.insert_before(at, format!("{found}(")).insert_after(at, ")");
        }
        let runs_once = self.runs_once(t) || is_owned_for_one_run(t);
        if runs_once && pl.root != NOWHERE && self.is_body_local(pl.root) && matches!(self.b.locals[LocalId(pl.root)].kind, LocalKind::Borrow) {
            d = self.hand_over_what_was_matched(d, LocalId(pl.root));
        }
        d = d.note(if runs_once {
            "its one run uses it up, so whoever runs it has to own it: a parameter that is `move`, `if move x is Some(f)`, `for f in move list` and `take()` hand it over"
        } else if pl.behind {
            "take an element out with `remove`, `swap_remove` or `pop`, swap in a replacement with `replace(mut place, new)`, or use `.clone()`"
        } else {
            "copy it with `.clone()`, pass it on as a plain argument, or swap in a replacement with `replace(mut place, new)`"
        });
        self.report(d);
    }
    pub fn report_immutable(&mut self, pl: &Place, e: ExprId) {
        let span = self.span(e);
        let name = self.place_text(pl);
        let mut d = Diag::error("E0507", span, format!("`{name}` cannot be changed"));
        if pl.root != NOWHERE && self.is_body_local(pl.root) {
            let l = &self.b.locals[LocalId(pl.root)];
            let n = l.name;
            let by_a_pattern = l.kind == LocalKind::Var && !self.b.stmts.raw.iter().any(|s| s.span.lo <= l.span.lo && l.span.hi <= s.span.hi && matches!(s.kind, StmtKind::Let { pat, .. } if self.b.pats[pat].span.lo <= l.span.lo && l.span.hi <= self.b.pats[pat].span.hi));
            let root = LocalId(pl.root);
            let declared = self.b.stmts.raw.iter().find(|s| matches!(s.kind, StmtKind::Let { pat, .. } if matches!(self.b.pats[pat].kind, PatKind::Bind { local, .. } if local == root)));
            let given = declared.and_then(|s| match s.kind {
                StmtKind::Let { pat, init, .. } if init.is_some() => {
                    let lent = if let ExprKind::Coerce(Coercion::Through, x) = self.b.exprs[init].kind { x } else { init };
                    let gives = matches!(self.b.exprs[lent].ty.kind(), TyKind::MutRef(_)) && !matches!(self.b.exprs[lent].kind, ExprKind::Local(_));
                    let at = self.span(init).lo;
                    let is_named = self.is_place(if let ExprKind::Coerce(Coercion::ToMut, x) = self.b.exprs[lent].kind { x } else { lent });
                    gives.then(|| if is_named { (Span::new(self.b.pats[pat].span.hi, at), " = mut ") } else { (Span::new(at, at), "mut ") })
                }
                _ => None,
            });
            if let Some((at, word)) = given {
                return self.report(d.label(l.span, format!("only looks at the place it is given; `let {n} = mut ..` changes what lies there")).replace(at, word));
            }
            d = match l.kind {
                LocalKind::Var if by_a_pattern => d.label(l.span, format!("bound by this pattern; write `mut {n}` in it to change it")).insert_before(l.span, "mut "),
                LocalKind::Var => d.label(l.span, format!("declared with `let`; write `var {n}` to make it mutable")),
                LocalKind::Param(Mode::Read) => d.label(l.span, format!("a plain parameter is read-only; declare it `mut {n}`")),
                LocalKind::Param(Mode::Move) => d.label(l.span, format!("bind it with `var {n} = move {n}` to change it")),
                _ => d.label(l.span, format!("a read-only borrow; bind it with `mut {n}` over a `mut` value")),
            };
            d = match (l.kind, declared) {
                (LocalKind::Var, Some(s)) if s.span.lo < l.span.lo => {
                    let ghost = self.b.locals[root].ty.as_adt().is_some_and(|x| self.p.lang.items.get(&dream_base::sym::GHOST) == Some(&x.0));
                    let word = if ghost { "ghost let" } else { "let" };
                    let new = word.replace("let", "var");
                    d.replace(Span::new(s.span.lo, s.span.lo + word.len() as u32), new)
                }
                (LocalKind::Param(Mode::Read), _) if n.as_str() == "self" => d.insert_before(l.span, "mut "),
                _ => d,
            };
        } else {
            let by_a_parameter = self.lent_by_a_parameter(pl.expr);
            d = match self.advice_on(pl.expr) {
                Some(why) => d.note(why),
                None => match by_a_parameter {
                    Some((n, at)) => d.label(at, format!("a plain parameter lends a slice only to be read; declare it `mut {n}`")).insert_before(at, "mut "),
                    None => d.note("it is a read-only view of something else"),
                },
            };
        }
        self.report(d);
    }
    fn lending_of(&self, e: ExprId) -> Option<(DefId, Lends)> {
        let mut t = self.ty(e);
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        let by = t.as_adt()?.0;
        Some((by, self.p.adts.get(&by)?.lends?))
    }
    fn lent_by_a_parameter(&self, mut e: ExprId) -> Option<(Symbol, Span)> {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(_, b) = self.b.exprs[e].kind {
            e = b;
        }
        let ExprKind::Local(l) = self.b.exprs[e].kind else { return None };
        let l = &self.b.locals[l];
        (l.kind == LocalKind::Param(Mode::Read) && matches!(l.ty.kind(), TyKind::Slice(_))).then_some((l.name, l.span))
    }
    fn advice_on(&self, mut e: ExprId) -> Option<String> {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(_, b) = self.b.exprs[e].kind {
            e = b;
        }
        let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = self.b.exprs[e].kind else { return None };
        let of = self.b.args[args].first()?.value;
        let (by, lends) = self.lending_of(of)?;
        let by_itself = lends.method == self.p.defs[def].name && (self.span(of) == self.span(e) || lends.advice != sym::EMPTY);
        by_itself.then(|| lends.why_only_read(self.p.defs[by].name, &self.text(of).unwrap_or_default()))
    }
    pub fn report_slice_replaced(&mut self, e: ExprId) {
        let name = self.text(e).map_or("this slice".into(), |t| format!("`{t}`"));
        self.report(Diag::error("E0507", self.span(e), format!("{name} cannot be replaced as a whole: `mut` lends its elements only")).note("change the elements in place, for example in a loop or with `copy_from`; use another variable for a shorter or a different slice"));
    }
    pub fn report_slice_may_be_replaced(&mut self, d: DefId, span: Span) {
        let name = self.p.defs[d].name;
        let runs = self.p.fns.get(&d).is_some_and(|f| matches!(f.ret.kind(), TyKind::Opaque(..)));
        let note = if runs {
            format!("`{name}` gives a place for every slice: read them with `iter()`, put others there with `for mut x in mut ..`, or keep a type that owns the elements, like `Vec`")
        } else {
            format!("`{name}` changes values of any type through `mut`: use it with the elements, or with a type that owns them, like `Vec`")
        };
        self.report(Diag::error("E0507", span, format!("`{name}` could replace a slice as a whole, but `mut` lends the elements of a slice only")).note(note));
    }
    pub fn report_started(&mut self, pl: &Place, span: Span) {
        let name = self.place_text(pl);
        self.report(Diag::error("E0510", span, format!("`{name}` has already started and cannot move")).note("it may point into itself by now: go through the rest where it stands, with `for` or `next()`"));
    }
    pub fn report_may_start(&mut self, callee: Callee, t: Ty, at: Option<Span>, span: Span) {
        let who = match callee {
            Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } => format!("`{}`", self.p.defs[def].name),
            Callee::Value(_) => "code that gets this".to_owned(),
        };
        let what = self.p.ty_str(t);
        let d = match at {
            Some(at) => {
                let d = Diag::error("E0510", span, format!("{who} moves an iterator in `{what}` that has already started"));
                if at == span { d } else { d.label(at, "it moves here") }
            }
            None => Diag::error("E0510", span, format!("{who} may start an iterator in `{what}` and move it afterwards")),
        };
        self.report(d.note("it may point into itself once it has started: run it here with `for` or `next()`, or hand over a type that has no such iterator in it"));
    }
    pub fn report_buried_iterator(&mut self, e: ExprId) {
        let name = self.text(e).map_or("this iterator".into(), |t| format!("`{t}`"));
        self.report(Diag::error("E0510", self.span(e), format!("{name} cannot run inside a collection")).note("an iterator must stay in place while it runs: move it into a `var` first"));
    }

    pub fn report_linear_storage(&mut self, l: LocalId) {
        let local = &self.b.locals[l];
        let t = self.p.ty_str(local.ty);
        self.report(Diag::error("E0511", local.span, format!("`{t}` can be copied, so two copies could finish the same linear value")).note("keep the value where one owner finishes it: in a struct, a `Vec`, a `Map` or a `Box`, or in `Slots` and hand out its key"));
    }
    pub fn report_single_use(&mut self, e: ExprId) {
        self.report(Diag::error("E0512", self.span(e), "this closure moves what it captured, so it can run only once").note(ONLY_ONCE));
    }
    pub fn report_single_use_of_a_kept(&mut self, e: ExprId) {
        let b = self.b;
        let taken = self.closure_in(e).and_then(|(c, _)| b.closures[c].captures.iter().find(|q| !q.ghost && q.mode == Mode::Move));
        let name = taken.map_or("it".into(), |q| b.locals[q.local].name.to_string());
        let note = format!("a `move fn` may run any number of times: write `once fn` in the type, which runs once and is owned, or use a copy in the closure, `{name}.clone()`");
        self.report(Diag::error("E0512", self.span(e), "this closure moves what it captured, so it can run only once").note(note));
    }
    pub fn report_kept_change(&mut self, l: LocalId, span: Span) {
        let name = self.b.locals[l].name;
        let d = Diag::error("E0517", span, format!("a `move` closure cannot change `{name}`, which it captured"));
        let copy = if self.is_copy(self.b.locals[l].ty) { "" } else { ".clone()" };
        self.report(d.label(self.b.locals[l].span, "captured from here").note(format!("stored callbacks may be called through read-only values: start with `var {name} = {name}{copy}` inside the closure for a fresh copy, or keep the state in a struct that is passed as `mut`")));
    }
    pub fn report_shared_change(&mut self, l: LocalId, overlap: Callbacks, span: Span) {
        let name = self.b.locals[l].name;
        if self.is_callback(self.b.locals[l].ty) {
            let d = Diag::error("E0513", span, format!("`{name}` may change what it captured, but {}", how_it_runs(overlap)));
            return self.report(d.note(self.how_to_tell_callers(overlap)));
        }
        let d = Diag::error("E0513", span, format!("this closure cannot change `{name}`: {}", how_it_runs(overlap)));
        self.report(d.label(self.b.locals[l].span, "shared by all of them").note("return the result from the closure and combine the results afterwards, or use `Atomic` for a counter"));
    }
    fn what_callers_know(&self) -> String {
        let contract = Flows::contract(self.p, self.def).0;
        if contract == self.def { "this function".into() } else { format!("`{}.{}`", self.p.defs[self.p.defs[contract].parent].name, self.p.defs[contract].name) }
    }
    fn how_to_tell_callers(&self, asked: Callbacks) -> String {
        let (mark, then) = match asked {
            _ if asked.crosses() && asked.meets_itself() => ("parallel", "then callers may only give what changes nothing that it captured and uses what several threads may use, like `Atomic` and `SharedOut`"),
            _ if asked.crosses() => ("elsewhere", "then callers may only give what uses services and values that another thread may use, like `SharedOut`"),
            _ => ("overlapping", "then callers may only give what changes nothing that it captured"),
        };
        format!("mark {} `@{mark}`: {then}", self.what_callers_know())
    }
    fn callback_used_twice(&self, token: u32) -> Option<String> {
        let Some(Token::Loan { root, .. }) = self.s.tokens.all.get(token as usize) else { return None };
        let l = self.b.locals.raw.get(*root as usize)?;
        if matches!(l.ty.kind(), TyKind::Closure(..)) || !self.is_stateful(l.ty) {
            return None;
        }
        let asked = if self.own_runs(l.ty).crosses() { Callbacks::PARALLEL } else { Callbacks::OVERLAPPING };
        Some(format!("`{}` may change what it captured, so one run of it has to end before the next begins; or {}", l.name, self.how_to_tell_callers(asked)))
    }
    pub fn report_overlap_state(&mut self, f: ExprId, asked: Callbacks) {
        let name = self.text(f).unwrap_or_else(|| "this callback".into());
        let known_as = self.what_callers_know();
        let msg = if asked.meets_itself() { format!("`{name}` may change what it captured, but {}", how_it_runs(asked)) } else { format!("`{name}` runs {} here, and callers of {known_as} are not told", asked.told()) };
        let is_param = matches!(self.ty(f).erase_views().kind(), TyKind::Param(..));
        let note = if is_param { self.how_to_tell_callers(asked) } else { format!("whoever gives `{name}` cannot be told: only a callback that is a parameter of the function itself can run there") };
        self.report(Diag::error("E0513", self.span(f), msg).note(note));
    }
    pub fn report_error_beside(&mut self, error: Ty, callee: DefId, span: Span) {
        let msg = format!("this callback can fail with `{}`, which `{}` cannot pass on", self.p.ty_str(error), self.p.defs[callee].name);
        self.report(Diag::error("E0301", span, msg).note("it runs beside its caller: handle the error inside the callback"));
    }
    pub fn report_reentry(&mut self, used: Ty, running: Ty, span: Span) {
        let (used, name) = (self.p.ty_str(used), self.p.ty_str(running));
        let msg = if used == name { format!("`{name}` is used again while one of its own methods is still running") } else { format!("`{used}` may use `{name}`, one of whose methods is still running") };
        self.report(Diag::error("E0515", span, msg).note(format!("the handler of `{name}` could change under the running method: collect what is needed first, and use `{used}` after the call")));
    }
    pub fn report_callback_reentry(&mut self, f: ExprId, running: Ty) {
        let (f_name, name) = (self.text(f).unwrap_or_else(|| "this callback".into()), self.p.ty_str(running));
        self.report(Diag::error("E0515", self.span(f), format!("`{f_name}` may use `{name}`, one of whose methods is still running")).note(format!("collect the results of `{name}` first, and call `{f_name}` after that")));
    }
    pub fn report_paused_service(&mut self, service: Ty, span: Span) {
        let name = self.p.ty_str(service);
        self.report(Diag::error("E0516", span, format!("`{name}` cannot be shared by overlapping runs: its handler changes, and one of its methods may be interrupted")).note(format!("another run could then change the handler: write `provide {name} = ..` inside the closure, or use `{name}` outside of it")));
    }
    pub fn report_confined(&mut self, t: Ty, holder: LocalId, certain: bool, span: Span) {
        let ty = self.p.ty_str(t);
        let what = if holder.is_none() { None } else { self.name(holder).map(|n| format!("`{n}`")) }.unwrap_or_else(|| format!("a value of type `{ty}`"));
        let note = if certain { format!("`{ty}` may hold something that only its own thread can use, like a `Channel`, an owned callback or an `any Trait`") } else { format!("`{ty}` could be a type that only one thread can use: mark {} `@elsewhere` so that its callers are checked", self.what_callers_know()) };
        self.report(Diag::error("E0518", span, format!("{what} cannot be shared by several threads")).note(note));
    }
    pub fn report_shared_service(&mut self, service: Ty, provided: usize, callee: DefId, how: Callbacks, span: Span) {
        let name = self.p.ty_str(service);
        let is_alloc = name == "Alloc";
        let d = Diag::error("E0514", span, if callee.is_none() {
            format!("`{name}` cannot be used here: this closure runs {}, and this `{name}` serves {}", how.told(), if how.meets_itself() { "one" } else { "only its own" })
        } else {
            format!("`{}` needs {} `{name}` that several threads may use, and this one serves one thread", self.p.defs[callee].name, if is_alloc { "an" } else { "a" })
        });
        let is_main = self.p.is_main(self.def);
        let asked = self.b.needs_at.iter().find(|n| n.0 == service).map(|n| n.1).filter(|_| provided == 0 && (is_alloc || !is_main));
        let d = match asked {
            Some(at) => {
                let d = d.insert_before(at, "shared ");
                if is_main { d } else { d.note(format!("`needs shared {name}` asks the callers for one that several threads may use")) }
            }
            None if provided > 0 => d.label(self.b.locals[self.provides[provided - 1].1].span, format!("the current `{name}`")),
            None => d,
        };
        self.report(match (is_alloc, callee.is_none(), asked) {
            (true, true, Some(_)) if is_main => d.note("write `needs shared Alloc`, or give each run memory of its own with `provide Alloc = Arena.new(4096)` inside the closure"),
            (true, true, Some(_)) => d.note("or give each run memory of its own with `provide Alloc = Arena.new(4096)` inside the closure"),
            (true, true, None) => d.note("give each run its own memory with `provide Alloc = Arena.new(4096)` inside the closure, or write `provide Alloc = SharedArena.new()` before the parallel part when the results need memory"),
            (true, false, None) => d.note("`provide Alloc = SharedArena.new()` before this call makes one"),
            (true, false, Some(_)) => d,
            (false, ..) if name == "Out" => d.note("`provide Out = SharedOut.new()` before the call makes one that every thread may use (`use std.io.SharedOut`)"),
            (false, ..) => d.note(format!("a handler serves several threads when all its methods take plain `self`: provide one, or return what is needed and use `{name}` after the parallel part")),
        });
    }
    pub fn check_handles(&mut self) {
        let Some(sig) = self.sig.filter(|s| matches!(s.c, Some(CFn::Called { .. }))) else { return };
        let span = self.p.defs[self.def].span;
        let handles: Vec<Ty> = sig.params.iter().map(|p| p.ty).chain([sig.ret]).filter_map(|t| self.p.kept(t)).map(|k| k.1).collect();
        let shares = |c: &mut Self, t: Ty| c.props(t) & (props::REFS | props::CHANNELS | props::SHARED) != 0 && props::holds_a_ref(c.p, t, &mut vec![]);
        for t in &handles {
            let ty = self.p.ty_str(*t);
            if let Some(part) = props::of_one_thread(self.p, *t, &mut vec![]) {
                let d = Diag::error("E0518", span, format!("others may use a `{ty}` from any thread, and it holds a `{}`, which only its own thread can use", self.p.ty_str(part)));
                return self.report(d.note("make it inside the call that uses it"));
            }
            let looked_at = sig.params.iter().find(|p| p.mode == Mode::Read && self.p.kept(p.ty).is_some_and(|k| k.1 == *t));
            if let Some(x) = looked_at.filter(|_| shares(self, *t)) {
                let d = Diag::error("E0518", span, format!("others may look at a `{ty}` from several threads at once, and it holds a `Ref`, which only one at a time can use"));
                return self.report(d.note(format!("take `mut {}: {ty}`: a second call at the same time is refused then", x.name)));
            }
        }
        if handles.len() > 1 && let Some(t) = handles.iter().copied().find(|t| shares(self, *t)) {
            let d = Diag::error("E0722", span, format!("`{}` takes or makes several `foreign type`s, and `{}` holds a `Ref`", self.p.defs[self.def].name, self.p.ty_str(t)));
            self.report(d.note("a `Ref` that moves from one to the other would outlive the memory it points into: give out what was cloned or looked up, or keep both in one type"));
        }
    }
    fn origin_of_memory(&self, t: u32) -> &'static str {
        match self.s.tokens.all[t as usize] {
            Token::Region { handler } if self.is_alloc_handler(handler) => "it is from another `Alloc`",
            Token::Region { .. } | Token::Caller { alloc: false } => "it belongs to a service",
            Token::Caller { alloc: true } => "it is from the `Alloc` around the current one",
            Token::Param { local, .. } if self.is_handler_self(local) => "it is from the `Alloc` of the handler, and the method declares `needs Alloc`, so callers expect memory from their own",
            Token::Param { .. } if Flows::contract(self.p, self.def).1 => "it came with a parameter, and `Alloc` is the one of the handler here: only `needs Alloc` at this method in the `service` promises that callers use the same",
            _ => "it came with a parameter, and only `needs Alloc` promises that callers use the same `Alloc`",
        }
    }
    pub fn report_made_with_own(&mut self, foreign: u32, span: Span) {
        let origin = self.origin_of_memory(foreign);
        let d = self.label_regions(Diag::error("E0519", span, format!("this callback hands out memory of another `Alloc` than the one it is handed: {origin}")), foreign);
        self.report(d.note("its type says `needs Alloc`, so whoever calls it takes what it gives for memory of their own `Alloc`: give a copy (`.clone()`), or let the kept callback that makes it say `needs Alloc` too"));
    }
    fn ends_with_its_call(&self, h: LocalId) -> bool {
        self.sig.is_some_and(|s| matches!(s.c, Some(CFn::Called { .. }))) && self.alloc_handlers.first() == Some(&h)
    }
    fn span_of_a_handler(&self, h: LocalId) -> Span {
        self.b.locals.raw.get(h.0 as usize).map_or(Span::NONE, |l| l.span)
    }
    pub fn is_alloc_handler(&self, h: LocalId) -> bool {
        self.alloc_handlers.contains(&h)
    }
    fn label_regions(&mut self, mut d: Diag, foreign: u32) -> Diag {
        let here = self.alloc_region();
        if let [t] = *self.s.sets.get(here)
            && let Token::Region { handler } = self.s.tokens.all[t as usize]
        {
            d = d.label(self.span_of_a_handler(handler), "the current `Alloc`");
        }
        if let Token::Region { handler } = self.s.tokens.all[foreign as usize] {
            d = d.label(self.span_of_a_handler(handler), "the memory is from here");
        }
        d
    }
    pub fn report_foreign_memory(&mut self, op: &Operand, foreign: u32, how: Meets) {
        let name = self.text(op.expr).map_or("this value".into(), |t| format!("`{t}`"));
        let callee = if self.callee.is_some() { format!("`{}`", self.p.defs[self.callee].name) } else { "this call".into() };
        let origin = self.origin_of_memory(foreign);
        let msg = if how != Meets::Grown { format!("{name} and {callee} would grow or free the same memory with different `Alloc`s: {origin}") } else { format!("{callee} may grow or free the memory of {name}, but {origin}") };
        let d = self.label_regions(Diag::error("E0519", self.span(op.expr), msg), foreign);
        self.report(d.note(if how == Meets::Dropped {
            format!("{callee} takes it for good, so what it captured is freed there: use one `Alloc` for both, or let it capture a copy that is made below the `provide` (`let own = x.clone()`)")
        } else if how == Meets::Running && self.is_lent_callback(op.ty) {
            format!("an `Alloc` can only grow or free what it handed out, and {name} works with the one of the function it is written in: use one `Alloc` for both, or take it as `move fn(..) needs Alloc`, then it works with the `Alloc` of its caller")
        } else if how == Meets::Running {
            "an `Alloc` can only grow or free what it handed out: use one `Alloc` for both, or write `needs Alloc` in the type of the callback and on each function between, then it works with the `Alloc` of its caller".into()
        } else if self.is_of_a_service(foreign) {
            format!("the value that {name} got from a service has its memory from the `Alloc` of the handler: write `needs Alloc` at the method of the service, then it is from the `Alloc` of its caller, or put in a copy (`.clone()`)")
        } else {
            format!("an `Alloc` can only grow or free what it handed out: do this outside the `provide` block, create {name} inside of it, or go on with a copy (`.clone()`)")
        }));
    }
    fn is_lent_callback(&self, t: Ty) -> bool {
        let none = Generics::default();
        crate::flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|f| matches!(f.kind, FnKind::Many | FnKind::Once))
    }
    fn is_of_a_service(&self, t: u32) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Caller { alloc } => !alloc,
            Token::Region { handler } => !self.is_alloc_handler(handler),
            _ => false,
        }
    }
    pub fn report_foreign_letter(&mut self, op: &Operand, foreign: u32) {
        let name = self.text(op.expr).map_or("this value".into(), |t| format!("`{t}`"));
        let t = self.p.ty_str(op.ty);
        let msg = format!("this puts memory into {name} that is not from the `Alloc` it was made with");
        let d = self.label_regions(Diag::error("E0519", self.span(op.expr), msg), foreign);
        self.report(d.note(format!("whoever takes a value out of a `{t}` grows and frees it with the `Alloc` the `{t}` came from: make both under the same one, or put in a copy that was made there")));
    }
    pub fn report_handler_memory(&mut self, into: Option<LocalId>, e: ExprId) {
        let (span, what) = match into {
            Some(l) => (self.b.locals[l].span, format!("`{}` gets", self.b.locals[l].name)),
            None => (self.span(e), "this hands out".into()),
        };
        if !Flows::contract(self.p, self.def).1 {
            let d = Diag::error("E0519", span, format!("{what} memory of a kept callback, which may be from another `Alloc` than the caller's, and the trait does not tell callers of it"));
            return self.report(d.note("write `needs Alloc` in the type of the callback and on the method, then it works with the `Alloc` of its caller, or hand out a copy (`.clone()`)"));
        }
        let d = Diag::error("E0519", span, format!("{what} memory of the handler, which may be from another `Alloc` than the caller's"));
        self.report(d.note("the method declares `needs Alloc`, so callers grow and free what it hands out with their own `Alloc`: hand out a copy (`.clone()`), or leave `needs Alloc` out of the service's method"));
    }
    pub fn report_foreign_handler(&mut self, service: Ty, value: ExprId, foreign: u32) {
        let origin = self.origin_of_memory(foreign);
        let d = Diag::error("E0519", self.span(value), format!("this handler of `{}` would grow or free its memory with the current `Alloc`, but {origin}", self.p.ty_str(service)));
        let d = self.label_regions(d, foreign);
        self.report(d.note("an `Alloc` can only grow or free what it handed out: create the handler's value next to its `provide`, under the same `Alloc`"));
    }
    pub fn report_moved_by_guard(&mut self, l: LocalId, g: Gone) {
        let name = self.root_text(l.0);
        self.report(Diag::error("E0500", g.span, format!("`{name}` is moved by a guard, but the next arms still need it when the guard is false")).label(self.b.locals[l].span, "bound by the pattern here").note(format!("only look at `{name}` in the guard, and move it in the body of the arm")));
    }
    pub fn report_given(&mut self, t: u32, service: Ty, span: Span) {
        let what = match self.s.tokens.all[t as usize] {
            Token::Loan { root, path, .. } => format!("a view into `{}`", self.path_text(root, path)),
            Token::Param { local, .. } => format!("what belongs to `{}`", self.root_text(local.0)),
            Token::Region { .. } => "memory of this `provide` block".into(),
            Token::Caller { .. } => "memory of a service".into(),
        };
        let name = self.p.ty_str(service);
        let mut d = Diag::error("E0520", span, format!("the handler of `{name}` may keep {what}, which it could outlive"));
        if let Token::Region { handler } = self.s.tokens.all[t as usize] {
            d = d.label(self.span_of_a_handler(handler), "freed when this block ends");
        }
        if let Some(h) = self.provides.iter().rev().find(|x| x.0 == service).map(|x| x.1) {
            d = d.label(self.b.locals[h].span, "the handler lives as long as this block");
        }
        self.report(d.note(format!("what is moved into a method of `{name}` belongs to its handler: move something that lives at least as long, or let the method take it without `move` and copy it")));
    }
    pub fn report_given_elsewhere(&mut self, service: Ty, span: Span) {
        let here = self.alloc_region();
        let name = self.p.ty_str(service);
        let mut d = Diag::error("E0519", span, format!("the handler of `{name}` may keep memory from here, but it was provided under another `Alloc`"));
        if let Some(Token::Region { handler }) = self.s.sets.get(here).first().map(|t| self.s.tokens.all[*t as usize]) {
            d = d.label(self.span_of_a_handler(handler), "the current `Alloc`");
        }
        if let Some(h) = self.provides.iter().rev().find(|x| x.0 == service).map(|x| x.1) {
            d = d.label(self.b.locals[h].span, "the handler is provided here");
        }
        self.report(d.note(format!("what is moved into a method of `{name}` belongs to its handler, which grows and frees it with its own `Alloc`: call this under that one, or let the method take it without `move` and copy it")));
    }
    pub fn report_dropped(&mut self, e: ExprId) {
        self.report_lost(e, self.ty(e));
    }
    pub fn report_lost(&mut self, e: ExprId, t: Ty) {
        let t = self.p.ty_str(t);
        self.report(Diag::error("E0509", self.span(e), format!("this `{t}` is linear and must not be dropped")).note("bind it and consume it: pass it on with `move`, or take it apart with a pattern"));
    }
    pub fn report_hidden(&mut self, e: ExprId) {
        let t = self.p.ty_str(self.ty(e));
        self.report(Diag::error("E0509", self.span(e), format!("this `{t}` is linear, and behind a trait nobody would know that it must be finished")).note("only values that may be dropped can be put behind a trait"));
    }
    pub fn report_ignored(&mut self, span: Span, t: Ty) {
        let t = self.p.ty_str(t);
        self.report(Diag::error("E0509", span, format!("`_` would drop a linear `{t}`")).note("bind it to a name and consume it"));
    }
    pub fn report_field_ignored(&mut self, span: Span, field: Symbol, t: Ty) {
        let t = self.p.ty_str(t);
        self.report(Diag::error("E0509", span, format!("this pattern drops the linear field `{field}` of type `{t}`")).note(format!("name `{field}` in the pattern and consume it")));
    }
    pub fn report_elements_ignored(&mut self, span: Span, t: Ty) {
        let t = self.p.ty_str(t);
        self.report(Diag::error("E0509", span, format!("`..` would drop elements of the linear type `{t}`")).note("name every element in the pattern and consume it"));
    }
    pub fn report_items_lost(&mut self, span: Span, taken: Ty) {
        let item = taken.as_adt().and_then(|a| a.1.first().copied()).unwrap_or(taken);
        let t = self.p.ty_str(item);
        self.report(Diag::error("E0509", span, format!("the items taken from this iterator, each a linear `{t}`, would be lost when their number does not match")).note("take the items one by one with `for` and consume each"));
    }
    pub fn report_lost_operand(&mut self, op: &Operand, span: Span) {
        let t = self.p.ty_str(op.ty);
        let at = self.span(op.expr);
        let d = Diag::error("E0508", span, format!("leaving here loses a linear `{t}`"));
        let looped = self.b.exprs.iter().any(|x| matches!(x.kind, ExprKind::For { iter, .. } if iter == op.expr));
        self.report(if looped { d.label(at, "the loop takes everything out of it").note("a loop over linear values runs to its end: finish the rest in the loop too, and leave after it") } else { d.label(at, "already evaluated for the call around it").note("evaluate the part that can leave first, with its own `let`") });
    }
    fn consumed(&mut self, t: Ty, path: Path, done: Set) -> bool {
        if self.s.sets.get(done).iter().any(|d| self.s.tokens.paths[*d as usize].covers(path)) {
            return true;
        }
        if !self.s.sets.get(done).iter().any(|d| path.covers(self.s.tokens.paths[*d as usize])) {
            return false;
        }
        match t.kind() {
            TyKind::Tuple(ts) => ts.iter().enumerate().all(|(i, x)| !self.is_linear(*x) || self.consumed(*x, path.push(Step::Field(i as u32)), done)),
            TyKind::Adt(d, args) => {
                let Some(a) = self.p.adts.get(&d).filter(|a| !a.is_enum && !a.linear) else { return false };
                a.variants[0].fields.iter().enumerate().all(|(i, f)| {
                    let x = f.ty.subst(args);
                    !self.is_linear(x) || self.consumed(x, path.push(Step::Field(i as u32)), done)
                })
            }
            _ => false,
        }
    }
    pub fn report_beyond_the_last(&mut self, n: usize, span: Span) {
        let d = Diag::error("E0520", span, format!("this is argument {n} of a call that may put it in a cell, and only the first {} are followed there", crate::flow::MAX_PARAMS));
        self.report(d.note("hand it over earlier or in a struct: behind the last one that is followed only numbers and constant texts can stand"));
    }
    pub fn check_consumed(&mut self, l: LocalId, at: Span) {
        if !self.reach {
            return;
        }
        let Cell { done, gone, .. } = self.s.state.cells[l.0 as usize];
        let local = &self.b.locals[l];
        if self.consumed(local.ty, Path::ROOT, done) {
            return;
        }
        let name = self.root_text(l.0);
        let mut d = Diag::error("E0508", local.span, format!("`{name}` is linear and is not consumed on every path"));
        if !at.is_none() && at != local.span {
            d = d.label(at, "still there when this path ends");
        }
        if let Some(g) = self.s.sets.get(gone).first().map(|g| self.s.tokens.gone[*g as usize]).filter(|g| !g.unset) {
            d = d.label(g.span, "consumed here on another path");
        }
        if let Some(looked_at) = self.taken_apart_without_move(l) {
            let d = d.label(looked_at, format!("this only looks at what is in `{name}`"));
            return self.report(d.note(format!("a pattern takes apart what it is given with `move`: `move {name}`")).insert_before(looked_at, "move "));
        }
        self.report(d.note(format!("consume `{name}` on this path too, or right after creating it write `defer` with the call that consumes it")));
    }
    fn taken_apart_without_move(&self, l: LocalId) -> Option<Span> {
        let is_it = |e: ExprId| e.is_some() && matches!(self.b.exprs[e].kind, ExprKind::Local(x) if x == l);
        let opens = |p: PatId| matches!(self.b.pats[p].kind, PatKind::Struct { .. } | PatKind::Variant { .. } | PatKind::Tuple(_));
        let by_let = self.b.stmts.raw.iter().filter_map(|s| match s.kind {
            StmtKind::Let { pat, init, mode: Mode::Read, .. } if is_it(init) && opens(pat) => Some(init),
            _ => None,
        });
        let by_match = self.b.exprs.raw.iter().filter_map(|e| match e.kind {
            ExprKind::Match { scrut, mode: Mode::Read, arms } if is_it(scrut) && self.b.arms[arms].iter().any(|a| opens(a.pat)) => Some(scrut),
            _ => None,
        });
        let mut all = by_let.chain(by_match);
        let first = all.next()?;
        let span = self.b.exprs[first].span;
        (all.next().is_none() && !span.is_made()).then_some(span)
    }
    pub fn check_held_across_yield(&mut self, span: Span) {
        if self.is_run_to_its_end() {
            return;
        }
        for l in self.linears.clone() {
            let done = self.s.state.cells[l.0 as usize].done;
            let local = &self.b.locals[l];
            if self.consumed(local.ty, Path::ROOT, done) {
                continue;
            }
            let name = self.root_text(l.0);
            let d = Diag::error("E0508", local.span, format!("`{name}` is linear, and is lost when nobody asks for the item after a `yield`"));
            self.report(d.label(span, "a loop that stops here never comes back").note(format!("let the caller own `{name}`: take it as a plain or `mut` parameter, and consume it after the loop")));
        }
        for k in 0..self.pending.len() {
            let op = self.pending[k];
            if op.linear {
                self.report_lost_operand(&op, span);
            }
        }
    }
    pub fn check_generator_params(&mut self) {
        if self.sig.is_none_or(|s| s.generator.is_none()) {
            return;
        }
        let handed_out = self.b.locals.len();
        self.s.state.grow(handed_out + 1);
        self.s.tokens.ensure_root(handed_out as u32);
        self.s.state.declare(handed_out, Cell::default());
        self.holders.push(handed_out as u32);
        if let Some(handler) = self.p.handler_that_waits(self.def) {
            self.check_sees_changes(handler);
        }
    }
    fn check_sees_changes(&mut self, handler: &Impl) {
        let l = self.b.params[0];
        let local = &self.b.locals[l];
        if local.kind != LocalKind::Param(Mode::Read) || !self.b.exprs.raw.iter().any(|e| matches!(e.kind, ExprKind::Local(x) if x == l)) || !self.changes_between_items(handler) {
            return;
        }
        let d = Diag::error("E0502", local.span, "this handler may change between two items of this iterator, but `self` is taken as if it stayed the same");
        self.report(d.note("whoever goes through the iterator may use the handler after every `yield`").insert_before(local.span, "mut "));
    }
    pub fn is_run_to_its_end(&mut self) -> bool {
        let Some(item) = self.sig.and_then(|s| s.generator) else {
            return false;
        };
        let taken = self.b.params.iter().map(|l| &self.b.locals[*l]).filter(|l| l.kind == LocalKind::Param(Mode::Move)).map(|l| l.ty);
        taken.chain([item]).collect::<Vec<_>>().into_iter().any(|t| self.is_linear(t))
    }
    pub fn check_overwritten(&mut self, pl: &Place, e: ExprId, span: Span) {
        if pl.root == NOWHERE || !self.is_body_local(pl.root) {
            return;
        }
        let c = self.s.state.cells[pl.root as usize];
        let t = self.ty(e);
        if !self.consumed(t, pl.path, c.done) {
            let name = self.place_text(pl);
            self.report(Diag::error("E0509", span, format!("overwriting `{name}` would drop the linear value it holds")).note(format!("consume `{name}` before assigning to it")));
        }
    }

    fn declared_with_changed(&self, name: Span) -> bool {
        self.b.stmts.raw.iter().any(|s| {
            let StmtKind::Let { pat, .. } = s.kind else { return false };
            let whole = self.b.pats[pat].span;
            let holds = |at: Span| whole.lo <= at.lo && at.hi <= whole.hi;
            holds(name) && self.b.locals.iter_enumerated().any(|(l, x)| x.mutable && holds(x.span) && self.mutated.contains(l.0 as usize))
        })
    }

    pub fn check_clauses_that_nothing_keeps(&mut self) {
        let Some(sig) = self.sig.filter(|_| !self.checks_contract && self.p.is_trusted(self.def)) else { return };
        self.reach = true;
        for o in &sig.from {
            let Some(at) = self.b.sinks.iter().find(|s| s.into == o.into).map(|s| s.at).filter(|at| at.hi > at.lo) else { continue };
            let targets = types_of(sig, o.into);
            let own = if o.is_given_back() { 0 } else { 1 << o.into };
            let named = flow::bits((o.from & !own & !Origin::ALLOC) as u64).find(|i| self.says_in_vain(sig, *o, &targets, *i));
            let Some(named) = named else { continue };
            let q = &sig.params[named];
            let kept = match q.ty.kind() {
                _ if q.ty.any(&mut |t| matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. })) => "..".into(),
                _ if q.mode == Mode::Move => self.p.ty_str(q.ty),
                TyKind::Str | TyKind::Slice(_) | TyKind::View(_) => self.p.ty_str(q.ty),
                _ => format!("view {}", self.p.ty_str(q.ty)),
            };
            let shown = targets.iter().map(|t| format!("`{}`", self.p.ty_str(*t))).collect::<Vec<_>>().join(" or ");
            let d = Diag::error("E0254", Span::new(at.lo + 1, at.hi), format!("{} keeps no view of `{}` for its callers: nothing in {shown} says that it can hold one", self.holder_name(o.into), self.root_text(self.b.params[named].0)));
            let d = d.note(format!("a type that keeps by hand what it is given says so with a field: `keeps: Keeps<{kept}>` (`use std.memory.Keeps`)"));
            self.report(d.note("if only a copy is stored, leave the `from` out"));
        }
    }
    fn says_in_vain(&mut self, sig: &FnSig, o: Origin, targets: &[Ty], i: usize) -> bool {
        let q = &sig.params[i];
        let is_pointer = matches!(q.ty.kind(), TyKind::Ptr(_));
        let is_copied = is_pointer || targets.iter().any(|t| self.props(*t) & props::SHARED_OWNERS != 0) && self.props(q.ty) & props::SHARED_OWNERS != 0;
        (!is_pointer && self.may_keep_a_view(q.ty) || !is_copied && q.mode != Mode::Move && !q.ty.always_copy()) && (!targets.iter().any(|t| self.may_keep_a_view(*t)) || self.tells_nothing_of(o, i))
    }
    fn may_not_say(&mut self, into: u32, i: usize) -> bool {
        let Some(sig) = self.sig.filter(|s| !self.checks_contract && self.p.is_trusted(self.def) && into != i as u32 && i < s.params.len()) else { return false };
        let targets = types_of(sig, into);
        !targets.iter().any(|t| self.may_keep_a_view(*t)) && self.says_in_vain(sig, Origin { into, from: 1 << i }, &targets, i)
    }
    fn tells_nothing_of(&mut self, o: Origin, i: usize) -> bool {
        let views = |s: Option<flow::Sink>| s.map(|s| (s[flow::TOP], s[flow::DEEP]));
        views(self.promised(o.into, Some(o.from))) == views(self.promised(o.into, Some(o.from & !(1 << i))))
    }
    fn may_keep_a_view(&mut self, t: Ty) -> bool {
        const VIEWS: u32 = props::V0 | props::V1 | props::GENERIC | props::VIEWS_OWNED | props::VIEWS_BEHIND | props::MAY_BE_TASKS;
        self.props(t) & VIEWS != 0 || t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Fn(_) | TyKind::Opaque(..) | TyKind::Error))
    }
    fn has_raw_places(&self) -> bool {
        self.b.exprs.raw.iter().any(|x| x.ty.has(flags::PTR | flags::ERROR) && matches!(x.ty.kind(), TyKind::Ptr(_) | TyKind::Error))
    }
    fn warn_wide_clauses(&mut self) {
        let in_interface = matches!(self.p.defs[self.p.defs[self.def].parent].kind, DefKind::Trait | DefKind::Service);
        if self.checks_contract || in_interface || self.has_raw_places() {
            return;
        }
        for o in self.sig.map_or(&[][..], |s| &s.from) {
            if !o.is_given_back() && self.b.locals[self.b.params[o.into as usize]].kind != LocalKind::Param(Mode::Mut) {
                continue;
            }
            let used = Origin::of(&self.stored, o.into).unwrap_or(0) & o.from;
            let unsaid = if used == 0 { None } else { Some(used) };
            let used = match self.promised(o.into, unsaid) {
                Some(sink) => used | self.owners_that_need(o.into, sink) & o.from,
                None => used,
            };
            let wide = o.from & !used & !(if o.is_given_back() { 0 } else { 1 << o.into });
            let Some(at) = self.b.sinks.iter().find(|s| s.into == o.into).map(|s| s.at).filter(|_| wide != 0) else { continue };
            if o.is_given_back() && used == 0 {
                continue;
            }
            let name = |i: usize| self.root_text(self.b.params[i].0);
            let params = flow::bits((wide & !Origin::ALLOC) as u64).map(name);
            let extra = params.chain((wide & Origin::ALLOC != 0).then(|| "Alloc".into())).map(|n| format!("`{n}`")).collect::<Vec<_>>().join(" and ");
            let what = if o.is_given_back() { format!("{} never holds", self.holder_name(o.into)) } else { format!("nothing stores in `{}`", name(o.into as usize)) };
            let d = Diag::warning("W0523", Span::new(at.lo + 1, at.hi), format!("{what} a view of {extra}")).note("callers have to keep what `from` lists unchanged as long as they use the result");
            let kept = if used == 0 && self.takes_more_unsaid(o.into) { 1 << o.into } else { used };
            self.report(d.replace(at, self.clause(kept)));
        }
    }
    fn takes_more_unsaid(&mut self, into: u32) -> bool {
        self.promised(into, None) != self.promised(into, Some(1 << into))
    }
    fn promised(&mut self, into: u32, sources: Option<u32>) -> Option<flow::Sink> {
        let others = self.sig?.from.iter().filter(|o| o.into != into).copied();
        let from: Vec<Origin> = others.chain(sources.map(|from| Origin { into, from })).collect();
        let tells = self.flow.map_or(flow::Tells::ALL, |f| f.tells);
        let flow = flow::Builder { p: self.p, props: &mut self.s.props }.of_fn(self.sig?, &from, None, (false, false), tells);
        match into {
            Origin::ERROR => Some(flow.error),
            Origin::RESULT => Some(if flow.item != [0; 3] { flow.item } else { flow.result }),
            _ => flow.params.get(into as usize).copied(),
        }
    }
    pub fn warn_unused(&mut self) {
        if self.diags.iter().any(Diag::is_error) {
            return;
        }
        self.reach = true;
        self.warn_wide_clauses();
        self.reach = true;
        self.warn_lost_changes();
        self.warn_changes_of_what_is_made();
        let mut raw = None;
        let in_interface = matches!(self.p.defs[self.p.defs[self.def].parent].kind, DefKind::Trait | DefKind::Service);
        for (l, local) in self.b.locals.iter_enumerated() {
            if self.s.state.born[l.0 as usize] == u32::MAX || self.mutated.contains(l.0 as usize) || !local.mutable || local.name == sym::EMPTY || local.name.as_str().starts_with('_') {
                continue;
            }
            if self.props(local.ty) & props::ITERATOR != 0 {
                continue;
            }
            if *raw.get_or_insert_with(|| self.has_raw_places()) {
                return;
            }
            let name = local.name;
            match local.kind {
                LocalKind::Var if self.declared_with_changed(local.span) => {}
                LocalKind::Var => self.report(Diag::warning("W0520", local.span, format!("`{name}` is never changed")).note(format!("write `let {name}`"))),
                LocalKind::Param(Mode::Mut) if self.p.kept(local.ty).is_some() && self.p.owner_of_the_call(self.p.sig(self.def)).is_some() => {}
                LocalKind::Param(Mode::Mut) if !self.checks_contract && !in_interface && !self.b.closures.iter().any(|c| c.params.iter().any(|p| p.local == l)) => self.report(Diag::warning("W0521", local.span, format!("`{name}` is `mut` but never changed")).note(format!("a plain parameter `{name}` lets callers keep using it"))),
                _ => {}
            }
        }
    }
}

const CELL_OF_A_CALLBACK: &str = "the type of the callback says it with `from`: `fn(cell: Ref<str> from line, line: str)`";
fn types_of(sig: &FnSig, into: u32) -> Vec<Ty> {
    match into {
        Origin::RESULT => vec![sig.generator.unwrap_or(sig.ret)],
        Origin::ERROR => sig.fails.to_vec(),
        into => vec![sig.params[into as usize].ty],
    }
}
const TYPE_OF_CALLBACK: &str = "the type of the callback says it with `from`: `fn(line: str, mut out: Vec<str> from line)`";
const KEEPS_CAPTURED: &str = "a `move fn` puts no view that it captured into its parameters, so whoever calls it can keep the two apart: store an owned copy (`.to_string()`, `.clone()`)";

const ONLY_ONCE: &str = "it is expected to run any number of times here: copy what it needs inside the closure, or take a `once fn`";

fn how_it_runs(overlap: Callbacks) -> &'static str {
    if overlap.crosses() { "it runs on several threads at once" } else { "several runs of it overlap" }
}
