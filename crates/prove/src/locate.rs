use crate::ctx::{Clause, Named, Scene};
use crate::discharge::{Engine, Ground};
use crate::ops::{Frame, Ops, Proj};
use crate::report::{Shown, value};
use crate::smt::{Model, Verdict};
use crate::term::{Arena, K, Op, Sort, T};
use crate::words::{Names, TIGHT, Words, written};
use dream_base::{Span, sym};
use dream_sema::resolve;
use dream_thir::*;

pub struct Missing {
    pub span: Span,
    pub text: String,
    pub conditions: String,
    pub values: Vec<String>,
    pub never: bool,
    pub gave_up: bool,
    pub no_example: Option<&'static str>,
}

const TESTS: u32 = 48;
const EXHAUSTED: u32 = 3;
const FOUND: usize = 3;
const DEEP: u32 = 5;
const VALUES: usize = 6;
const ONE_NAME: usize = 48;

type Counter = Option<Box<Model>>;

#[derive(Clone)]
struct At<'p> {
    fr: Frame<'p>,
    names: Names,
    given: Vec<T>,
    when: Vec<String>,
    unless: Vec<String>,
    each: Vec<(T, String, String)>,
    inside: Vec<String>,
    span: Option<Span>,
    deep: u32,
}

struct Walk<'a, 'p> {
    o: &'a mut Ops<'p>,
    engine: &'a mut Engine,
    ground: &'a mut Ground,
    own: &'a Frame<'p>,
    node: u32,
    tests: u32,
    exhausted: u32,
    found: Vec<Missing>,
}

pub fn locate<'p>(o: &mut Ops<'p>, engine: &mut Engine, ground: &mut Ground, scene: &Scene<'p>, node: u32, whole: &str) -> Vec<Missing> {
    let Some(clause) = &scene.clause else {
        return vec![];
    };
    (o.needs, o.watch, o.in_body) = (None, None, false);
    o.side.clear();
    let mut w = Walk { o, engine, ground, own: &scene.own, node, tests: 0, exhausted: 0, found: vec![] };
    w.clause(clause, whole);
    let found = w.found;
    o.side.clear();
    found
}

impl<'p> Walk<'_, 'p> {
    fn clause(&mut self, c: &Clause<'p>, whole: &str) {
        let fr = (*c.frame).clone();
        let mut at = At { fr, names: Names::default(), given: c.given.clone(), when: vec![], unless: vec![], each: vec![], inside: vec![], span: None, deep: 0 };
        let goal = self.eval(&mut at, c.expr);
        let Err(model) = self.test(&at, goal) else {
            return;
        };
        match &c.named {
            Named::Alike => {}
            Named::Arguments(args) => {
                let texts: Vec<_> = args.iter().map(|a| self.short(self.own.body, &Names::default(), *a)).collect();
                for (l, text) in at.fr.body.params.iter().zip(texts) {
                    if let Some(text) = text {
                        at.names.insert(*l, text);
                    }
                }
            }
            Named::Value(path) => {
                let mut path = if path.as_str().is_empty() || path.as_str().starts_with(['.', '[']) { format!("{whole}{path}") } else { path.to_string() };
                for i in c.each.iter().rev() {
                    let name = self.element(&mut at, *i, goal, &model, "i", None);
                    path = path.replacen("[i]", &format!("[\u{1}{name}]"), 1);
                }
                let path = path.replace('\u{1}', "");
                let adt = at.fr.local_ty(at.fr.body.params[0]).erase_views().as_adt().and_then(|(d, _)| self.o.sh.p.adts.get(&d));
                for (l, f) in at.fr.body.params[1..].iter().zip(adt.into_iter().flat_map(|a| &a.variants[0].fields)) {
                    at.names.insert(*l, (format!("{path}.{}", f.name), TIGHT));
                }
                at.names.insert(at.fr.body.params[0], (path, TIGHT));
            }
        }
        self.walk(at, c.expr, model);
    }

    fn eval(&mut self, at: &mut At<'p>, e: ExprId) -> T {
        let v = self.o.eval(&mut at.fr, e);
        at.given.append(&mut self.o.side);
        v
    }
    fn tired(&self) -> bool {
        self.tests >= TESTS || self.exhausted >= EXHAUSTED
    }
    fn test(&mut self, at: &At, goal: T) -> Result<(), Counter> {
        if goal == Arena::TRUE {
            return Ok(());
        }
        if self.tired() {
            return Err(None);
        }
        self.tests += 1;
        let given = self.o.ar.and(&at.given);
        let goal = self.o.ar.implies(given, goal);
        match self.engine.decide(self.o, self.ground, self.node, goal) {
            Verdict::Unsat => Ok(()),
            Verdict::Unknown(m) => Err(Some(m)),
            Verdict::Exhausted => {
                self.exhausted += 1;
                Err(None)
            }
        }
    }
    fn names<'b>(&'b self, at: &'b At<'p>) -> Words<'b> {
        Words { p: self.o.sh.p, b: at.fr.body, names: &at.names }
    }
    fn words(&self, at: &At<'p>, e: ExprId) -> String {
        self.names(at).say(e)
    }
    fn short(&self, b: &Body, names: &Names, e: ExprId) -> Option<(String, u8)> {
        let (s, tight) = Words { p: self.o.sh.p, b, names }.expr(e);
        let plain = |c: char| c.is_alphanumeric() || "_.,()[] +-*/%|".contains(c);
        (s.len() <= ONE_NAME && s.chars().all(plain) && !s.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == "_")).then_some((s, tight))
    }

    fn walk(&mut self, mut at: At<'p>, e: ExprId, model: Counter) {
        if self.found.len() == FOUND {
            return;
        }
        let before = self.found.len();
        let start = at.clone();
        self.inside(&mut at, e, &model);
        if self.found.len() == before {
            self.leaf(start, e, model);
        }
    }
    fn part(&mut self, at: At<'p>, e: ExprId) -> T {
        let mut at = at;
        let v = self.eval(&mut at, e);
        if !self.tired()
            && let Err(m) = self.test(&at, v)
        {
            self.walk(at, e, m);
        }
        v
    }
    fn inside(&mut self, at: &mut At<'p>, e: ExprId, model: &Counter) {
        let b = at.fr.body;
        let x = b.exprs[e];
        match x.kind {
            ExprKind::Logic(LogicOp::And, p, q) => {
                let v = self.part(at.clone(), p);
                at.given.push(v);
                self.part(at.clone(), q);
            }
            ExprKind::Logic(LogicOp::Implies, p, q) => {
                self.suppose(at, p, true);
                self.walk(at.clone(), q, model.clone());
            }
            ExprKind::Block { stmts, tail } if tail.is_some() => {
                for s in &b.stmts[stmts] {
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                    {
                        self.bind(at, pat, init);
                    }
                }
                self.walk(at.clone(), tail, model.clone());
            }
            ExprKind::If { cond, then, els } if els.is_some() => {
                let mut yes = at.clone();
                self.suppose(&mut yes, cond, true);
                self.part(yes, then);
                self.suppose(at, cond, false);
                self.part(at.clone(), els);
            }
            ExprKind::Match { scrut, arms, .. } => {
                let arms = &b.arms[arms];
                if let [only] = arms
                    && only.guard.is_none()
                {
                    self.bind(at, only.pat, scrut);
                    return self.walk(at.clone(), only.body, model.clone());
                }
                let v = self.eval(at, scrut);
                for (i, a) in arms.iter().enumerate() {
                    let mut here = at.clone();
                    let mut c = self.o.pattern(&mut here.fr, a.pat, v, None);
                    let known = c == Arena::TRUE;
                    if i + 1 == arms.len() && a.guard.is_none() {
                        c = Arena::TRUE;
                    }
                    if a.guard.is_some() {
                        let g = self.eval(&mut here, a.guard);
                        c = self.o.ar.and(&[c, g]);
                    }
                    if !known {
                        let names = self.names(&here);
                        let text = format!("{} is {}", names.say(scrut), names.pat(a.pat));
                        here.when.push(text);
                    }
                    here.given.push(c);
                    if c != Arena::FALSE {
                        self.part(here, a.body);
                    }
                    let n = self.o.ar.not(c);
                    at.given.push(n);
                }
            }
            ExprKind::Quant { forall: true, var, lo, body, .. } if lo.is_none() => {
                let t = at.fr.local_ty(var);
                let Some(adt) = t.as_adt().and_then(|(d, _)| self.o.sh.p.adts.get(&d)) else {
                    return;
                };
                for (i, v) in adt.variants.iter().enumerate() {
                    let mut here = at.clone();
                    here.fr.env[var.0 as usize] = self.o.build(t, i as u32, &[], None);
                    here.names.insert(var, (written(v.name), TIGHT));
                    self.part(here, body);
                }
            }
            ExprKind::Quant { forall: true, var, lo, hi, body } => {
                let over = format!("{}..{}", self.words(at, lo), self.words(at, hi));
                let (lo, hi) = (self.eval(at, lo), self.eval(at, hi));
                let i = self.o.ar.sym(K::MATH, b.locals[var].name);
                at.fr.env[var.0 as usize] = i;
                let within = [self.o.ar.le(lo, i), self.o.ar.lt(i, hi)];
                at.given.extend(within);
                let goal = self.eval(&mut at.clone(), body);
                let Err(m) = self.test(at, goal) else { return };
                let name = written(b.locals[var].name);
                let name = self.element(at, i, goal, &m, &name, Some(over));
                at.names.insert(var, (name, TIGHT));
                self.walk(at.clone(), body, m);
            }
            _ if let Some((p, q)) = self.names(at).equality(e) => self.equality(at, p, q, x.span),
            ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } if at.deep < DEEP && !at.fr.in_old => {
                let targs = if at.fr.targs.is_empty() { targs } else { subst_tys(targs, at.fr.targs) };
                let values: Vec<ExprId> = b.args[args].iter().map(|a| a.value).collect();
                if let Some(call) = self.enter(at, def, targs, &values) {
                    let text = self.words(at, e);
                    let mut call = call;
                    call.inside.push(text);
                    let value = call.fr.body.value.0;
                    self.part(call, value);
                }
            }
            _ => {}
        }
    }
    fn equality(&mut self, at: &mut At<'p>, p: ExprId, q: ExprId, span: Span) {
        if at.deep == DEEP {
            return;
        }
        let span = at.span.unwrap_or(span);
        let t = self.o.bare(at.fr.ty(p));
        if let TyKind::Adt(d, _) = t.kind()
            && !self.o.sh.is_std(d)
            && self.o.variants(t) == 1
            && let Some((im, targs)) = resolve::find_impl_in(self.o.sh.p, &self.o.bounds, self.o.sh.ids.eq, t, &[], 0)
            && let Some(eq) = self.o.sh.p.impls[&im].methods.iter().find(|m| m.0.as_str() == "eq")
            && let Some(mut call) = self.enter(at, *eq.1, targs, &[p, q])
        {
            call.span = Some(span);
            let (value, before) = (call.fr.body.value.0, self.found.len());
            self.part(call, value);
            if self.found[before..].iter().any(|m| m.gave_up) {
                self.found.truncate(before);
            }
            return;
        }
        let (a, c) = (self.eval(at, p), self.eval(at, q));
        let text = |e| self.names(at).atom(e).trim_end_matches("[..]").to_string();
        let (l, r) = (text(p), text(q));
        self.equal(at, (a, l), (c, r), t, span, 0);
    }
    fn enter(&mut self, at: &mut At<'p>, def: DefId, targs: Tys, args: &[ExprId]) -> Option<At<'p>> {
        let sh = self.o.sh;
        let body = sh.p.body(def).filter(|b| b.value.0.is_some())?;
        if sh.is_std(def) || !sh.info(def).inline || !self.o.runs(def, targs) {
            return None;
        }
        let mut fr = Frame::new(def, body, targs);
        fr.math = sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
        let mut names = Names::default();
        for (l, a) in body.params.iter().zip(args) {
            fr.env[l.0 as usize] = self.eval(at, *a);
            if let Some(text) = self.short(at.fr.body, &at.names, *a) {
                names.insert(*l, text);
            }
        }
        Some(At { fr, names, deep: at.deep + 1, ..at.clone() })
    }
    fn bind(&mut self, at: &mut At<'p>, pat: PatId, init: ExprId) {
        let v = self.eval(at, init);
        let named = self.short(at.fr.body, &at.names, init);
        self.o.pattern(&mut at.fr, pat, v, None);
        at.given.append(&mut self.o.side);
        if let PatKind::Bind { local, .. } = at.fr.body.pats[pat].kind
            && let Some(text) = named
        {
            at.names.insert(local, text);
        }
    }
    fn suppose(&mut self, at: &mut At<'p>, e: ExprId, truth: bool) {
        match (at.fr.body.exprs[e].kind, truth) {
            (ExprKind::Logic(LogicOp::And, p, q), true) => {
                self.suppose(at, p, true);
                self.suppose(at, q, true);
            }
            (ExprKind::Logic(LogicOp::Or, p, q), false) => {
                self.suppose(at, p, false);
                self.suppose(at, q, false);
            }
            (ExprKind::Unary(UnOp::Not, _, a), _) if at.fr.ty(a) == Ty::BOOL => self.suppose(at, a, !truth),
            (ExprKind::Block { stmts, tail }, _) if stmts.is_empty() && tail.is_some() => self.suppose(at, tail, truth),
            _ => {
                let v = self.eval(at, e);
                let text = self.words(at, e);
                let v = if truth { v } else { self.o.ar.not(v) };
                if v != Arena::TRUE {
                    if truth {
                        at.when.push(text)
                    } else {
                        at.unless.push(text)
                    }
                    at.given.push(v);
                }
            }
        }
    }

    fn element(&mut self, at: &mut At<'p>, i: T, goal: T, model: &Counter, name: &str, over: Option<String>) -> String {
        if let Some((c, name)) = self.pick(at, i, goal, model) {
            let same = self.o.ar.eq(i, c);
            at.given.push(same);
            return name;
        }
        let own = self.own.body;
        let taken = |n: &str| own.locals.iter().any(|l| l.name.as_str() == n && l.kind != LocalKind::Quant) || at.each.iter().any(|e| e.1 == n);
        let named = !matches!(name, "" | "_");
        let name = [name, "i", "j", "k", "m"].into_iter().skip(!named as usize).find(|n| !taken(n)).unwrap_or(name).to_string();
        at.each.push((i, name.clone(), over.unwrap_or_default()));
        name
    }
    fn pick(&mut self, at: &At<'p>, i: T, goal: T, model: &Counter) -> Option<(T, String)> {
        let m = model.as_ref()?;
        let is = value(&self.o.ar, m, i)?;
        let mut all: Vec<(T, String)> = vec![];
        for (l, v) in self.own.env.iter().enumerate().rev() {
            let name = self.own.body.locals[LocalId(l as u32)].name;
            if v.is_some() && self.o.ar.sort(*v) == Sort::Int && !name.as_str().is_empty() {
                all.push((*v, name.to_string()));
            }
        }
        let used = indices(&self.o.ar, goal, i);
        if !used.is_empty() {
            let shown = Shown::of(self.o, self.own);
            all.extend(used.into_iter().map(|t| (t, shown.index(t))).filter(|x| !x.1.contains('_') && x.1.len() <= ONE_NAME));
        }
        let literal = self.o.ar.int(is);
        all.push((literal, is.to_string()));
        all.retain(|x| x.0 != i && value(&self.o.ar, m, x.0) == Some(is));
        let mut seen = vec![];
        all.retain(|x| {
            !seen.contains(&x.0) && {
                seen.push(x.0);
                true
            }
        });
        let literal = all.pop();
        all.truncate(3);
        for (c, name) in all.into_iter().chain(literal) {
            let same = self.o.ar.eq(i, c);
            let elsewhere = self.o.ar.or(&[same, goal]);
            if self.test(at, elsewhere).is_ok() {
                return Some((c, name));
            }
        }
        None
    }

    fn equal(&mut self, at: &At<'p>, l: (T, String), r: (T, String), t: Ty, span: Span, depth: u32) {
        let t = self.o.bare(t);
        let mut pieces: Vec<(At<'p>, T, T, Ty, String)> = vec![];
        match t.kind() {
            TyKind::Tuple(ts) => {
                for (i, x) in ts.iter().enumerate() {
                    let p = Proj::Field { i: i as u32, k: self.o.kind(*x) };
                    pieces.push((at.clone(), self.o.get(l.0, p), self.o.get(r.0, p), *x, format!(".{i}")));
                }
            }
            TyKind::Slice(x) | TyKind::Array(x, _) => pieces.extend(self.elements(at, l.0, r.0, t, x, &l.1)),
            TyKind::Adt(d, args) if d == self.o.sh.ids.vec => pieces.extend(self.elements(at, l.0, r.0, t, args[0], &l.1)),
            _ => return,
        }
        for (here, a, c, x, step) in pieces {
            let v = self.o.equal(a, c, x);
            let Err(m) = self.test(&here, v) else {
                continue;
            };
            let (l, r) = ((a, format!("{}{step}", l.1)), (c, format!("{}{step}", r.1)));
            let before = self.found.len();
            if depth < 3 {
                self.equal(&here, l.clone(), r.clone(), x, span, depth + 1);
            }
            if self.found.len() == before {
                let known = vec![l.clone(), r.clone()];
                self.report(&here, span, format!("{} == {}", l.1, r.1), v, known, m);
            }
        }
    }
    fn elements(&mut self, at: &At<'p>, l: T, r: T, t: Ty, item: Ty, name: &str) -> Vec<(At<'p>, T, T, Ty, String)> {
        let (p, q) = (self.o.seq_of(l, t), self.o.seq_of(r, t));
        let (n, m) = (self.o.length(p, t, false), self.o.length(q, t, false));
        let same = self.o.ar.eq(n, m);
        let mut here = at.clone();
        here.given.push(same);
        let i = self.o.ar.sym(K::MATH, sym::EMPTY);
        let zero = self.o.ar.int(0);
        here.given.extend([self.o.ar.le(zero, i), self.o.ar.lt(i, n)]);
        let (a, c) = (self.o.ar.sel(p, i), self.o.ar.sel(q, i));
        let v = self.o.equal(a, c, item);
        let mut out = vec![(at.clone(), n, m, Ty::USIZE, ".len".to_string())];
        let over = format!("0..{name}.len");
        if let Err(m) = self.test(&here, v) {
            let name = self.element(&mut here, i, v, &m, "", Some(over));
            out.push((here, a, c, item, format!("[{name}]")));
        }
        out
    }

    fn leaf(&mut self, mut at: At<'p>, e: ExprId, model: Counter) {
        let b = at.fr.body;
        let goal = self.eval(&mut at, e);
        let mut order = vec![];
        if let ExprKind::Binary(op, _, p, q) = b.exprs[e].kind
            && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
        {
            order.extend([p, q]);
        }
        places(b, e, &mut order);
        let mut known = vec![];
        self.numbers(&mut at, &order, &mut known);
        for x in order {
            if let ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } = b.exprs[x].kind {
                let given: Vec<ExprId> = b.args[args].iter().map(|a| a.value).collect();
                if let Some(mut call) = self.enter(&mut at, def, targs, &given) {
                    let (body, mut inside) = (call.fr.body, vec![]);
                    if !matches!(body.exprs[body.value.0].kind, ExprKind::Block { stmts, .. } if !stmts.is_empty()) {
                        places(body, body.value.0, &mut inside);
                        self.numbers(&mut call, &inside, &mut known);
                    }
                }
            }
        }
        let text = self.words(&at, e);
        let span = at.span.unwrap_or(b.exprs[e].span);
        self.report(&at, span, text, goal, known, model);
    }
    fn numbers(&mut self, at: &mut At<'p>, all: &[ExprId], out: &mut Vec<(T, String)>) {
        for x in all {
            if matches!(at.fr.ty(*x).erase_views(), t if t.is_int() || t == Ty::BOOL) {
                out.push((self.eval(at, *x), self.words(at, *x)));
            }
        }
    }
    fn report(&mut self, at: &At<'p>, span: Span, text: String, goal: T, mut known: Vec<(T, String)>, model: Counter) {
        if self.found.len() == FOUND || self.found.iter().any(|m| m.text == text) {
            return;
        }
        let mut values: Vec<String> = vec![];
        let facts = if model.is_some() { [at.given.clone(), self.engine.facts_at(self.o, self.ground, self.node)].concat() } else { vec![] };
        let given = self.o.ar.and(&at.given);
        let asked = self.o.ar.implies(given, goal);
        let example = model.as_ref().map(|m| self.engine.example(self.o, self.ground, self.node, m, asked, &facts));
        if let Some(Ok(m)) = &example {
            known.extend(at.each.iter().map(|e| (e.0, e.1.clone())));
            let shown = Shown::of(self.o, self.own);
            known.extend(shown.related(goal));
            let mut names: Vec<String> = vec![];
            for (t, name) in known {
                let is = match value(&self.o.ar, m, t) {
                    Some(v) => v.to_string(),
                    None => match truth(&self.o.ar, m, t) {
                        Some(v) => v.to_string(),
                        None => continue,
                    },
                };
                if name != is && name.contains(char::is_alphabetic) && !name.contains('…') && !names.contains(&name) && values.len() < VALUES {
                    values.push(format!("{name} = {is}"));
                    names.push(name);
                }
            }
        }
        let quoted = |v: &[String], by: &str| v.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(by);
        let mut conditions = String::new();
        let every: Vec<String> = at.each.iter().map(|e| if e.2.is_empty() { format!("`{}`", e.1) } else { format!("`{}` in `{}`", e.1, e.2) }).collect();
        if !every.is_empty() {
            conditions += &format!(" for every {}", every.join(" and "));
        }
        if !at.when.is_empty() {
            conditions += &format!(" when {}", quoted(&at.when, " and "));
        }
        if !at.unless.is_empty() {
            conditions += &format!(" unless {}", quoted(&at.unless, " or "));
        }
        if let Some(call) = at.inside.last() {
            conditions += &format!(", which `{call}` asks for");
        }
        self.found.push(Missing { span, text, conditions, values, never: goal == Arena::FALSE, gave_up: model.is_none(), no_example: example.and_then(Result::err) });
    }
}

fn truth(ar: &Arena, m: &Model, t: T) -> Option<bool> {
    match ar.op(t) {
        Op::True => Some(true),
        Op::False => Some(false),
        Op::Not => truth(ar, m, ar.arg(t, 0)).map(|v| !v),
        _ => m.bools.get(&t).copied(),
    }
}
fn places(b: &Body, e: ExprId, out: &mut Vec<ExprId>) {
    match b.exprs[e].kind {
        ExprKind::Quant { .. } | ExprKind::Match { .. } => return,
        ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Len(_) | ExprKind::Call { .. } | ExprKind::Old(_) => out.push(e),
        _ => {}
    }
    crate::visit::children(b, e, &mut |c| places(b, c, out));
}
fn indices(ar: &Arena, goal: T, i: T) -> Vec<T> {
    let (mut stack, mut seen, mut out) = (vec![goal], dream_base::FxHashSet::default(), vec![]);
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        stack.extend_from_slice(ar.args(t));
        if matches!(ar.op(t), Op::Sel | Op::Store) {
            let at = ar.arg(t, 1);
            if at != i && ar.node(at).free == 0 && ar.as_int(at).is_none() && !out.contains(&at) {
                out.push(at);
            }
        }
    }
    out
}
