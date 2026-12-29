use crate::cx::Cx;
use crate::kept::{Old, is_of_old_code};
use dream_base::{Diag, FxHashSet, Span, Symbol, sym};
use dream_thir::*;

const CODE: &str = "E0525";

#[derive(Clone, Copy)]
struct Place {
    body: DefId,
    closure: u32,
    which: Which,
}

#[derive(Clone, Copy)]
enum Which {
    Capture(usize),
    Param(usize),
}
impl Place {
    fn local(self, b: &Body) -> LocalId {
        let c = &b.closures[ClosureId(self.closure)];
        match self.which {
            Which::Capture(i) => c.captures[i].local,
            Which::Param(i) => c.params[i].local,
        }
    }
}

struct Walk<'a, 'p> {
    cx: &'a Cx<'p>,
    seen: FxHashSet<Ty>,
    closure: Option<(DefId, u32)>,
    hidden: Option<&'a [(Ty, Ty)]>,
    asks: bool,
}

#[derive(Default)]
pub struct Crossings {
    open: Vec<(Ty, Span)>,
}

pub struct Before {
    open: Vec<(Ty, Span)>,
    of_old_code: Vec<Ty>,
    shown: usize,
}

pub fn begin_again(cx: &Cx<'_>, of_old_code: &Old) -> Before {
    let mut behind = cx.t.behind.lock().unwrap();
    let open = std::mem::take(&mut cx.t.crossings.lock().unwrap().open);
    let (old, open) = open.into_iter().partition::<Vec<_>, _>(|(t, _)| is_of_old_code(*t, cx.p, of_old_code));
    let hidden = behind.hide_old_code(cx.p, of_old_code);
    let of_old_code = old.into_iter().map(|o| o.0).chain(hidden).filter(|t| may_still_be(cx.p, *t)).collect();
    Before { open, of_old_code, shown: behind.count_shown() }
}

fn may_still_be(p: &Program, t: Ty) -> bool {
    !t.any(&mut |t| match t.kind() {
        TyKind::Closure(d, id, _) => d.is_some() && p.body(d).is_none_or(|b| id as usize >= b.closures.len()),
        TyKind::Opaque(d, _) => !p.has_body(d),
        TyKind::Adt(d, args) => p.adts.get(&d).is_none_or(|a| a.generics.params.len() != args.len()),
        _ => false,
    })
}

pub fn is_looked_at(cx: &Cx<'_>, before: Before) -> bool {
    let (is_more, lost) = {
        let (behind, mut now) = (cx.t.behind.lock().unwrap(), cx.t.crossings.lock().unwrap());
        let is_there = |t: &Ty| now.open.iter().any(|o| o.0 == *t) || behind.is_shown(*t);
        let asks = !now.open.is_empty() || !before.open.is_empty();
        let lost = asks && !before.of_old_code.iter().all(is_there);
        let is_more = behind.count_shown() != before.shown || !now.open.is_empty();
        let known: FxHashSet<Ty> = now.open.iter().map(|o| o.0).collect();
        now.open.extend(before.open.into_iter().filter(|o| !known.contains(&o.0)));
        (is_more, lost)
    };
    if is_more && !lost {
        check_hidden(cx);
    }
    !lost
}

struct Stays {
    what: Ty,
    whole: Ty,
    place: Option<Place>,
    behind: Option<(Ty, Ty)>,
}

enum Problem {
    Value(Stays),
    Service { service: Ty, handler: Ty, inner: Option<(Ty, Ty)> },
}

fn is_lang(cx: &Cx<'_>, record: Ty, name: &str) -> bool {
    let wanted = cx.p.lang.items.get(&Symbol::intern(name));
    matches!(record.kind(), TyKind::Closure(_, _, [handler, ..]) if handler.as_adt().is_some_and(|(d, _)| wanted == Some(&d)))
}

fn is_simulated(cx: &Cx<'_>, record: Ty) -> bool {
    is_lang(cx, record, "FakeCores")
}

pub fn is_of_cores(cx: &Cx<'_>, record: Ty) -> bool {
    is_lang(cx, record, "Cores") || is_simulated(cx, record)
}

pub fn keeps_tasks_here(cx: &Cx<'_>, io: Ty) -> bool {
    matches!(io.kind(), TyKind::Closure(_, _, [handler, ..]) if handler.as_adt().is_some_and(|(d, _)| cx.p.is_std(d))) && !is_lang(cx, io, "Cores")
}

pub fn may_be_used_by_all(cx: &Cx<'_>, service: Ty, record: Ty) -> bool {
    let mut walk = Walk { cx, seen: FxHashSet::default(), closure: None, hidden: None, asks: false };
    walk.service(service, record).is_none() && !walk.asks
}

fn io_of(cx: &Cx<'_>, closure: Ty) -> Option<Ty> {
    let io = cx.p.lang.items.get(&Symbol::intern("Io"));
    let TyKind::Closure(d, id, args) = closure.kind() else { return None };
    let services = cx.env_of_closure(d, id).iter().map(|e| cx.mono(e.0, args));
    let own = services.zip(cx.closure_handlers(d, id, args)).find(|(s, _)| matches!(s.kind(), TyKind::Service(d, _) if Some(&d) == io)).map(|(_, r)| r);
    own.or_else(|| {
        let shape = cx.known_shape(d, id).filter(|_| d.is_some())?;
        shape.captures.iter().find_map(|q| io_of(cx, cx.mono_in_closure(d, id, q.declared, args).erase_views()))
    })
}

pub fn waits_elsewhere(cx: &Cx<'_>, ty: Ty) -> bool {
    io_of(cx, ty).is_some_and(|r| !is_of_cores(cx, r))
}

pub fn may_wait(cx: &Cx<'_>, ty: Ty) -> bool {
    can_wait(cx, ty, &mut FxHashSet::default())
}

fn can_wait(cx: &Cx<'_>, ty: Ty, seen: &mut FxHashSet<Ty>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    match ty.kind() {
        TyKind::Fn(_) | TyKind::Any(_) | TyKind::Opaque(..) => true,
        TyKind::Closure(d, id, args) if d.is_some() => {
            let Some(shape) = cx.known_shape(d, id) else { return true };
            let services: Vec<Ty> = cx.env_of_closure(d, id).iter().map(|e| cx.mono(e.0, args)).collect();
            services.into_iter().zip(cx.closure_handlers(d, id, args)).any(|(s, r)| !only_gives_memory(cx, s, r))
                || shape.captures.iter().any(|q| can_wait(cx, cx.mono_in_closure(d, id, q.declared, args), seen))
        }
        TyKind::View(x) if x.as_adt().is_some_and(|(d, _)| cx.p.defs[d].sealed) => true,
        TyKind::Ptr(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => can_wait(cx, x, seen),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|x| can_wait(cx, *x, seen)),
        TyKind::Adt(d, args) => {
            let p = cx.p;
            if p.defs[d].shared {
                return true;
            }
            if p.lang.items.get(&sym::PASSES_TYPE) == Some(&d) || p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) {
                return can_wait(cx, args[0], seen);
            }
            p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| can_wait(cx, cx.mono(f.ty, args), seen)))
        }
        _ => false,
    }
}

fn only_gives_memory(cx: &Cx<'_>, service: Ty, record: Ty) -> bool {
    let TyKind::Service(d, _) = service.kind() else { return false };
    let TyKind::Closure(_, _, [handler, needed @ ..]) = record.kind() else { return false };
    cx.p.lang.items.get(&Symbol::intern("Alloc")) == Some(&d) && cx.handler_needs(service, *handler).into_iter().zip(needed).all(|(s, r)| only_gives_memory(cx, s, *r))
}

pub fn check(cx: &Cx<'_>, ty: Ty, io: Option<Ty>, span: Span) {
    if io.or_else(|| io_of(cx, ty)).is_some_and(|r| is_simulated(cx, r)) {
        return;
    }
    if look(cx, ty, None, span, io.is_none()) {
        let mut all = cx.t.crossings.lock().unwrap();
        all.open.push((ty, span));
    }
}

pub fn check_hidden(cx: &Cx<'_>) {
    let open = {
        let mut all = cx.t.crossings.lock().unwrap();
        if all.open.is_empty() {
            return;
        }
        std::mem::take(&mut all.open)
    };
    let mut hidden = cx.t.behind.lock().unwrap().shown();
    hidden.sort_by_cached_key(|(of, to)| (cx.p.ty_str(*of), cx.p.ty_str(*to)));
    for (ty, span) in &open {
        look(cx, *ty, Some(&hidden), *span, false);
    }
    cx.t.crossings.lock().unwrap().open = open;
}

fn look(cx: &Cx<'_>, ty: Ty, hidden: Option<&[(Ty, Ty)]>, span: Span, is_a_guess: bool) -> bool {
    let mut walk = Walk { cx, seen: FxHashSet::default(), closure: None, hidden, asks: false };
    let Some(problem) = walk.problem(ty, ty, None).or_else(|| walk.given(ty)) else { return walk.asks };
    let span_of = |d: DefId, id: u32| {
        let b = cx.bodies.body(d).unwrap();
        b.exprs[b.closures[ClosureId(id)].body].span
    };
    let at = walk.closure.map(|(d, id)| span_of(d, id)).filter(|s| !s.is_none()).unwrap_or(span);
    let p = cx.p;
    let d = match problem {
        Problem::Value(Stays { what, whole, place, behind }) => {
            let inner = p.ty_str(what);
            let named = place.map(|q| {
                let b = cx.bodies.body(q.body).unwrap();
                (q, &b.locals[q.local(b)])
            });
            let (name, held) = match named.filter(|(q, local)| matches!(q.which, Which::Capture(_)) || local.name != Symbol::intern("")) {
                Some((q, local)) => (format!("`{}`", local.name), Some((span_of(q.body, q.closure), local.span))),
                None => (format!("a value of type `{}`", p.ty_str(whole)), None),
            };
            let d = Diag::error(CODE, held.map_or(at, |h| h.0), format!("{name} cannot move to another core with this task"));
            let d = match held {
                Some((_, made)) if !made.is_none() => d.label(made, "held from here"),
                _ => d,
            };
            let why = match behind {
                Some((any, of)) if of == what => format!("the program puts a `{inner}` behind `{}`, and only the thread that made it may use it", p.ty_str(any)),
                Some((any, of)) => format!("the program puts a `{}`, which holds a `{inner}`, behind `{}`, and only the thread that made that may use it", p.ty_str(of), p.ty_str(any)),
                None if what == whole => format!("only the thread that made a `{inner}` may use it"),
                None => format!("`{}` holds a `{inner}`, which only the thread that made it may use", p.ty_str(whole)),
            };
            d.note(format!("{why}, and the tasks of `Cores` run on several: make it inside of the task, send what is needed through a `Channel`, or run these tasks with `TaskIo`"))
        }
        Problem::Service { service, handler, inner } => {
            let (name, by) = (p.ty_str(service), p.ty_str(handler));
            let why = match inner {
                Some((s, h)) => format!("its handler `{by}` was made where `{}` is `{}`, which belongs to one thread", p.ty_str(s), p.ty_str(h)),
                None => format!("its handler `{by}` belongs to one thread"),
            };
            let way = match &*name {
                _ if inner.is_some() => format!("write `provide {name} = {by} {{ .. }}` after `provide Io = ..`"),
                "Alloc" => "write `provide Alloc = SharedArena.new()` around the tasks, or `provide Alloc = Arena.new(4096)` inside of the task".into(),
                "Out" => "write `provide Out = SharedOut.new()` around the tasks".into(),
                _ => format!("write `provide {name} = ..` inside of the task, or take a handler whose methods all take plain `self`"),
            };
            Diag::error(CODE, at, format!("`{name}` cannot be used by a task that may move to another core")).note(format!("{why}, and the tasks of `Cores` run on several: {way}"))
        }
    };
    let d = match io_of(cx, ty) {
        None if is_a_guess => d.note("this task does not use `Io`, so nothing tells here which one runs it: if it is `TaskIo`, let the task call a function that says `needs Io`"),
        _ => d,
    };
    cx.error_once(d);
    false
}

impl Walk<'_, '_> {
    fn is_lang(&self, d: DefId, name: &str) -> bool {
        self.cx.p.lang.items.get(&Symbol::intern(name)) == Some(&d)
    }
    fn problem(&mut self, t: Ty, whole: Ty, place: Option<Place>) -> Option<Problem> {
        if !self.seen.insert(t) {
            return None;
        }
        let stays = Some(Problem::Value(Stays { what: t, whole, place, behind: None }));
        match t.kind() {
            TyKind::Fn(f) if f.kind == FnKind::Address => None,
            TyKind::Fn(f) if f.kind == FnKind::Owned => {
                self.asks = true;
                self.hidden?.iter().filter(|x| x.1 == t).find_map(|x| self.behind(x.0, t, whole, place))
            }
            TyKind::Fn(_) | TyKind::Opaque(..) => stays,
            TyKind::Closure(d, id, args) if d.is_some() => self.closure(d, id, args),
            TyKind::Ptr(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.problem(x, whole, place),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().find_map(|x| self.problem(*x, whole, place)),
            TyKind::Any(_) => {
                self.asks = true;
                let of = self.hidden?.iter().filter(|x| x.1 == t || dream_sema::any::widens(x.1, t));
                of.map(|x| x.0).find_map(|x| self.behind(x, t, whole, place))
            }
            TyKind::Adt(d, args) => {
                if self.is_lang(d, "OfTasks") {
                    return None;
                }
                let p = self.cx.p;
                if self.is_lang(d, "Confined") || p.is_handle(d) && !p.defs[d].shared {
                    return stays;
                }
                if p.lang.items.get(&sym::PASSES_TYPE) == Some(&d) || p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) {
                    return self.problem(args[0], whole, place);
                }
                let fields: Vec<Ty> = p.adts.get(&d)?.variants.iter().flat_map(|v| &v.fields).map(|f| self.cx.mono(f.ty, args)).collect();
                fields.into_iter().find_map(|f| match self.problem(f, whole, place) {
                    Some(Problem::Value(s)) if s.what == f && f.as_adt().is_some_and(|(d, _)| self.is_lang(d, "Confined")) => Some(Problem::Value(Stays { what: t, ..s })),
                    found => found,
                })
            }
            _ => None,
        }
    }
    fn behind(&mut self, of: Ty, to: Ty, whole: Ty, place: Option<Place>) -> Option<Problem> {
        let found = match of.kind() {
            TyKind::Closure(d, id, args) if matches!(to.kind(), TyKind::Fn(_)) => {
                let shape = self.cx.known_shape(d, id)?;
                shape.captures.iter().find_map(|q| self.problem(self.cx.mono_in_closure(d, id, q.declared, args), whole, place))
            }
            _ => self.problem(of, whole, place),
        };
        found.map(|found| match found {
            Problem::Value(s) => Problem::Value(Stays { behind: s.behind.or(Some((to, of))), ..s }),
            found => found,
        })
    }
    fn closure(&mut self, d: DefId, id: u32, args: Tys) -> Option<Problem> {
        let shape = self.cx.known_shape(d, id)?;
        let before = self.closure;
        if before.is_none() || !self.cx.p.is_std(d) {
            self.closure = Some((d, id));
        }
        let found = shape.captures.iter().enumerate().find_map(|(i, q)| {
            let ty = self.cx.mono_in_closure(d, id, q.declared, args);
            self.problem(ty, ty, Some(Place { body: d, closure: id, which: Which::Capture(i) }))
        });
        let found = found.or_else(|| {
            let services: Vec<Ty> = self.cx.env_of_closure(d, id).iter().map(|e| self.cx.mono(e.0, args)).collect();
            let records = self.cx.closure_handlers(d, id, args);
            services.into_iter().zip(records).find_map(|(s, r)| self.service(s, r))
        });
        if found.is_none() {
            self.closure = before;
        }
        found
    }
    fn given(&mut self, ty: Ty) -> Option<Problem> {
        let TyKind::Closure(d, id, args) = ty.kind() else { return None };
        let shape = self.cx.known_shape(d, id)?;
        self.closure = Some((d, id));
        shape.params.iter().enumerate().find_map(|(i, q)| {
            let ty = self.cx.mono_in_closure(d, id, q.ty, args);
            self.problem(ty, ty, Some(Place { body: d, closure: id, which: Which::Param(i) }))
        })
    }
    fn service(&mut self, service: Ty, record: Ty) -> Option<Problem> {
        let TyKind::Closure(_, _, [handler, needed @ ..]) = record.kind() else { return None };
        if is_of_cores(self.cx, record) {
            return None;
        }
        if self.cx.handler_changes(service, record) || self.problem(*handler, *handler, None).is_some() {
            return Some(Problem::Service { service, handler: *handler, inner: None });
        }
        let services = self.cx.handler_needs(service, *handler);
        services.into_iter().zip(needed).find_map(|(s, r)| self.service(s, *r)).map(|found| match found {
            Problem::Service { service: s, handler: h, inner } => Problem::Service { service, handler: *handler, inner: inner.or(Some((s, h))) },
            other => other,
        })
    }
}
