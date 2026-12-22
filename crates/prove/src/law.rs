use crate::ctx::*;
use crate::discharge::{Engine, Failure};
use crate::exec::Exec;
use crate::ops::{Frame, INLINE_DEPTH, Key, Ops};
use crate::shared::Shared;
use crate::smt::{Limits, Verdict};
use crate::term::{Arena, K, Sort, T};
use dream_base::{FxHashMap, Symbol, sym};
use dream_sema::resolve;
use dream_thir::reads::{Reads, replay, tracked};
use dream_thir::*;
use std::cell::RefCell;

type Answers = FxHashMap<DefId, Answer>;

#[derive(Clone)]
pub struct Answer {
    holds: bool,
    reads: Reads,
    met_a_cycle: bool,
}

#[derive(Default)]
struct Asking {
    open: Vec<DefId>,
    meanwhile: Answers,
    met_a_cycle: bool,
}

thread_local! {
    static ASKING: RefCell<Asking> = RefCell::default();
}

fn once(known: &std::sync::Mutex<Answers>, d: DefId, f: impl FnOnce() -> bool) -> bool {
    let from_outside = ASKING.with_borrow(|a| a.open.is_empty());
    let known_for_all = || known.lock().unwrap().get(&d).filter(|a| from_outside || !a.met_a_cycle).cloned();
    if let Some(a) = known_for_all().or_else(|| ASKING.with_borrow(|a| a.meanwhile.get(&d).cloned())) {
        replay(&a.reads);
        ASKING.with_borrow_mut(|x| x.met_a_cycle |= a.met_a_cycle && !from_outside);
        return a.holds;
    }
    let around = ASKING.with_borrow_mut(|a| {
        if a.open.contains(&d) {
            a.met_a_cycle = true;
            return None;
        }
        a.open.push(d);
        Some(std::mem::take(&mut a.met_a_cycle))
    });
    let Some(around) = around else { return false };
    let (holds, reads) = tracked(f);
    let (met_a_cycle, last) = ASKING.with_borrow_mut(|a| {
        a.open.pop();
        let met = std::mem::replace(&mut a.met_a_cycle, false);
        a.met_a_cycle = (around || met) && !from_outside;
        (met, from_outside.then(|| std::mem::take(&mut a.meanwhile)))
    });
    drop(last);
    let answer = Answer { holds, reads, met_a_cycle };
    if from_outside || !met_a_cycle {
        known.lock().unwrap().insert(d, answer);
    } else {
        ASKING.with_borrow_mut(|a| a.meanwhile.insert(d, answer));
    }
    holds
}

fn valid(e: &mut Engine, o: &mut Ops, facts: &[T], goal: T) -> bool {
    let mut f = facts.to_vec();
    f.append(&mut o.side);
    f.push(o.ar.not(goal));
    matches!(e.solve(o, &f, Limits::FULL), Verdict::Unsat)
}

pub fn lawful_if_compared<'p>(sh: &'p Shared<'p>, im: DefId) -> bool {
    match sh.p.impls[&im].of {
        ImplOf::Trait(t) if [sh.ids.ord, sh.ids.eq].contains(&t.def) => lawful(sh, im),
        _ => true,
    }
}
pub fn lawful<'p>(sh: &'p Shared<'p>, im: DefId) -> bool {
    if sh.is_std(im) {
        return true;
    }
    once(&sh.lawful, im, || {
        let i = &sh.p.impls[&im];
        let ImplOf::Trait(of) = i.of else { return false };
        let total = of.def == sh.ids.ord;
        let method = |n: &str| i.methods.get(&Symbol::intern(n)).copied();
        if i.methods.len() != 1 {
            return false;
        }
        let Some(f) = method(if total { "cmp" } else { "eq" }) else { return false };
        let info = sh.info(f);
        if !info.inline || info.recursive {
            return false;
        }
        let mut o = Ops::new(sh);
        o.bounds = i.generics.bounds.clone();
        let mut e = Engine::default();
        let v: Vec<T> = (0..3).map(|_| o.fresh(i.ty, sym::EMPTY)).collect();
        let targs: Vec<Ty> = i.generics.params.iter().enumerate().map(|(n, p)| Ty::param(n as u32, p.name)).collect();
        let targs = intern_tys(&targs);
        let on = |o: &mut Ops<'p>, a: T, b: T| {
            let (r, ok) = o.open(f, targs, &[a, b]);
            (if total { o.ar.tag(r, 3) } else { r }, ok)
        };
        let at = |x: usize, y: usize| (v[x], v[y]);
        let mut oks = vec![];
        let mut run = |o: &mut Ops<'p>, p: (T, T)| {
            let (r, ok) = on(o, p.0, p.1);
            oks.push(ok);
            r
        };
        let (ab, ba, bc, ac) = (run(&mut o, at(0, 1)), run(&mut o, at(1, 0)), run(&mut o, at(1, 2)), run(&mut o, at(0, 2)));
        let ok = o.ar.and(&oks);
        if ok != Arena::TRUE {
            return false;
        }
        if !total {
            let sym = o.ar.implies(ab, ba);
            let both = o.ar.and(&[ab, bc]);
            let trans = o.ar.implies(both, ac);
            return valid(&mut e, &mut o, &[], sym) && valid(&mut e, &mut o, &[], trans);
        }
        let two = o.ar.int(2);
        let sum = o.ar.add(ab, ba);
        let flipped = o.ar.eq(sum, two);
        let one = o.ar.int(1);
        let both = [o.ar.le(ab, one), o.ar.le(bc, one)];
        let both = o.ar.and(&both);
        let below = o.ar.le(ac, one);
        let trans = o.ar.implies(both, below);
        if !valid(&mut e, &mut o, &[], flipped) || !valid(&mut e, &mut o, &[], trans) {
            return false;
        }
        let eq = o.equal(v[0], v[1], i.ty);
        let same = o.ar.eq(ab, one);
        let agree = o.ar.iff(eq, same);
        valid(&mut e, &mut o, &[], agree)
    })
}

pub fn terminates<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    once(&sh.terminates, def, || {
        let (Some(b), Some(sig)) = (sh.p.body(def), sh.p.fns.get(&def)) else { return false };
        if !sh.info(def).inline {
            return false;
        }
        for x in &b.exprs.raw {
            if let ExprKind::Call { callee, .. } = x.kind {
                let other = match callee {
                    Callee::Fn { def: d, .. } if d == def => continue,
                    Callee::Fn { def: d, .. } => vec![d],
                    Callee::Trait { method, args, .. } => sh.may_run(method, args),
                    _ => return false,
                };
                if other.iter().any(|d| sh.reaches(*d, def)) {
                    return false;
                }
            }
        }
        let mut o = Ops::new(sh);
        o.bounds = sig.generics.bounds.clone();
        let mut fr = Frame::new(def, b, &[]);
        fr.math = sig.flavor == FnFlavor::Ghost;
        let mut params = vec![];
        for l in &b.params {
            let v = o.fresh(b.locals[*l].ty, b.locals[*l].name);
            fr.env[l.0 as usize] = v;
            params.push(v);
        }
        o.watch = Some((def, vec![]));
        o.needs = Some(vec![]);
        o.eval(&mut fr, b.value.0);
        o.needs = None;
        let calls = o.watch.take().unwrap().1;
        let facts = std::mem::take(&mut o.side);
        let mut e = Engine::default();
        (0..params.len()).any(|i| {
            let x = params[i];
            let t = b.locals[b.params[i]].ty;
            calls.iter().all(|(path, args)| {
                let y = args[i];
                match measure(&mut o, x, t) {
                    Some(m) => {
                        let n = measure(&mut o, y, t).unwrap();
                        let z = o.ar.int(0);
                        let goal = [o.ar.le(z, n), o.ar.lt(n, m)];
                        let goal = o.ar.and(&goal);
                        let mut f = facts.clone();
                        f.push(*path);
                        valid(&mut e, &mut o, &f, goal)
                    }
                    None => part_of(&o.ar, y, x),
                }
            })
        })
    })
}
fn measure(o: &mut Ops, v: T, t: Ty) -> Option<T> {
    if o.ar.sort(v) == Sort::Int {
        return Some(v);
    }
    let seq = o.is_vec(t) || o.ar.is_seq(v) || matches!(o.bare(t).kind(), TyKind::Adt(d, _) if d == o.sh.ids.string);
    if !seq {
        return None;
    }
    let s = o.seq_of(v, t);
    Some(o.ar.seq_len(s))
}
fn part_of(ar: &Arena, mut y: T, x: T) -> bool {
    use crate::term::Op;
    let mut deep = false;
    while y != x {
        match ar.op(y) {
            Op::Fld | Op::Sel => y = ar.arg(y, 0),
            _ => return false,
        }
        deep = true;
    }
    deep
}

fn holds<'p>(o: &mut Ops<'p>, fr: &mut Frame<'p>, e: ExprId) -> (T, T) {
    fr.math = true;
    let outer = o.needs.replace(vec![]);
    let v = o.eval(fr, e);
    let needs = std::mem::replace(&mut o.needs, outer).unwrap();
    let conds: Vec<T> = needs.iter().map(|n| n.1).collect();
    (v, o.ar.and(&conds))
}
pub fn statement<'p>(o: &mut Ops<'p>, def: DefId, targs: Tys, vals: &[T]) -> Option<T> {
    let b = o.sh.p.body(def)?;
    let mut fr = Frame::new(def, b, targs);
    for (l, v) in b.params.iter().zip(vals) {
        fr.env[l.0 as usize] = *v;
    }
    let ExprKind::Block { stmts, .. } = b.exprs[b.value.0].kind else { return None };
    let fits = o.fits(b, targs, vals);
    let mut all = vec![];
    for s in &b.stmts[stmts] {
        match s.kind {
            StmtKind::Expr(e) => {
                let (v, ok) = holds(o, &mut fr, e);
                all.push(o.ar.implies(ok, v));
            }
            StmtKind::Let { pat, init, .. } if init.is_some() => {
                let v = o.eval(&mut fr, init);
                o.pattern(&mut fr, pat, v, None);
            }
            _ => {}
        }
    }
    let all = o.ar.and(&all);
    Some(o.ar.implies(fits, all))
}

pub fn prove_law<'p>(o: &mut Ops<'p>, engine: &mut Engine, def: DefId) -> (Vec<Failure>, Vec<LawShape>, Vec<Scene>, Vec<Assumption>) {
    let b = o.sh.p.body(def).unwrap();
    let mut x = Exec::new(o, Frame::new(def, b, &[]));
    let mut params = vec![];
    for l in &b.params {
        let v = x.o.fresh(b.locals[*l].ty, b.locals[*l].name);
        x.fr.env[l.0 as usize] = v;
        params.push((v, b.locals[*l].ty));
    }
    x.flush();
    let mut stated = vec![];
    if let ExprKind::Block { stmts, .. } = b.exprs[b.value.0].kind {
        for s in &b.stmts[stmts] {
            if let StmtKind::Expr(e) = s.kind {
                let (v, ok) = holds(x.o, &mut x.fr, e);
                let goal = x.o.ar.implies(ok, v);
                stated.push((e, s.span));
                x.oblige(goal, Why::Law(s.span));
            } else {
                x.stmt(s);
            }
        }
    }
    let Exec { tree, mut loops, obligations, expected, scenes, assumptions, .. } = x;
    let mut bits = vec![0; b.exprs.len()];
    let mut failures = engine.run(o, &tree, &mut loops, &obligations, &expected, &mut bits);
    let steps = (0..params.len()).map(|i| (i, true)).chain((0..params.len()).map(|i| (i, false)));
    for (i, near) in steps {
        if failures.is_empty() {
            break;
        }
        let Some(given) = (if near { neighbours(o, def, &params, i) } else { hypothesis(o, def, &params, i) }) else { continue };
        failures.retain(|f| {
            if !matches!(f.obligation.why, Why::Law(_)) {
                return true;
            }
            let mut facts = given.clone();
            let mut at = f.obligation.node;
            while at != ROOT {
                if let NodeKind::Fact(t) = tree.nodes[at as usize].kind {
                    facts.push(t);
                }
                at = tree.nodes[at as usize].prev;
            }
            !valid(engine, o, &facts, f.part)
        });
    }
    let mut shapes: Vec<LawShape> = vec![];
    for (e, span) in stated {
        if !failures.iter().any(|f| f.obligation.why == Why::Law(span))
            && let Some((mut s, l, r)) = shape(o.sh, b, e)
            && !shapes.iter().any(|x| (x.kind, x.of) == (s.kind, s.of))
        {
            let mut fr = Frame::new(def, b, &[]);
            for (l, v) in b.params.iter().zip(&params) {
                fr.env[l.0 as usize] = v.0;
            }
            let ((l, left), (r, right)) = (holds(o, &mut fr, l), holds(o, &mut fr, r));
            let same = identical(o, l, r, operand(b, e), 0);
            let same = o.ar.implies(left, same);
            let involved = [Some(s.of), if let LawKind::Undoes(g) = s.kind { Some(g) } else { None }];
            let mut involved = involved.into_iter().flatten();
            if involved.clone().all(|f| !o.sh.demands(f)) && valid(engine, o, &[], same) {
                let alike = o.ar.iff(left, right);
                s.defined_alike = involved.all(|f| nothing_hidden(o.sh, f, &[], 1)) && valid(engine, o, &[], alike);
                shapes.push(s);
            }
        }
    }
    (failures, shapes, scenes, assumptions)
}

fn size(o: &mut Ops, t: Ty, v: T) -> T {
    let t = o.bare(t);
    o.app(Key::Prim("size", t), &[v], K::NAT)
}
fn neighbours<'p>(o: &mut Ops<'p>, def: DefId, params: &[(T, Ty)], i: usize) -> Option<Vec<T>> {
    let (x, t) = params[i];
    let bare = o.bare(t);
    let (zero, mut smaller) = (o.ar.int(0), vec![]);
    if o.ar.sort(x) == Sort::Int {
        let y = o.ar.add_k(x, -1);
        let least = o.ar.int(o.ar.range(x).0.max(0));
        smaller.push((o.ar.le(least, y), y));
    } else if o.ar.is_seq(x) {
        if matches!(bare.kind(), TyKind::Array(..)) {
            return None;
        }
        let (n, one) = (o.ar.seq_len(x), o.ar.int(1));
        let (some, last) = (o.ar.lt(zero, n), o.ar.sub(n, one));
        smaller.push((some, o.ar.sub_seq(x, zero, last)));
        smaller.push((some, o.ar.sub_seq(x, one, n)));
    } else {
        let TyKind::Adt(d, _) = bare.kind() else { return None };
        o.sh.p.adts.get(&d)?;
        let variants = o.variants(bare);
        for v in 0..variants {
            let (tag, k) = (o.ar.tag(x, variants), o.ar.int(v as i128));
            let here = o.ar.eq(tag, k);
            for f in 0..o.field_count(bare, v) {
                let ft = o.field_ty(bare, v, f);
                if o.bare(ft) == bare {
                    let p = o.field_proj(bare, v, f);
                    smaller.push((here, o.get(x, p)));
                }
            }
        }
    }
    let mut facts = vec![];
    for (given, y) in smaller {
        let mut args: Vec<T> = params.iter().map(|p| p.0).collect();
        args[i] = y;
        let p = statement(o, def, &[], &args)?;
        facts.push(o.ar.implies(given, p));
        facts.append(&mut o.side);
    }
    (!facts.is_empty()).then_some(facts)
}
fn hypothesis<'p>(o: &mut Ops<'p>, def: DefId, params: &[(T, Ty)], i: usize) -> Option<Vec<T>> {
    let (x, t) = params[i];
    let mut facts = vec![];
    let quant: Vec<T> = params
        .iter()
        .map(|(v, _)| {
            let k = o.ar.node(*v).k;
            o.ar.sym(k, sym::EMPTY)
        })
        .collect();
    let (m, n) = match measure(o, x, t) {
        Some(m) => (m, measure(o, quant[i], t).unwrap()),
        None => {
            let bare = o.bare(t);
            let TyKind::Adt(d, _) = bare.kind() else { return None };
            o.sh.p.adts.get(&d)?;
            let m = size(o, bare, x);
            for v in 0..o.variants(bare) {
                let (tag, k) = (o.variants(bare), o.ar.int(v as i128));
                let tag = o.ar.tag(x, tag);
                let here = o.ar.eq(tag, k);
                for f in 0..o.field_count(bare, v) {
                    let ft = o.field_ty(bare, v, f);
                    let p = o.field_proj(bare, v, f);
                    let y = o.get(x, p);
                    if o.bare(ft) == bare {
                        let s = size(o, bare, y);
                        let less = o.ar.lt(s, m);
                        facts.push(o.ar.implies(here, less));
                    } else if let TyKind::Adt(d, a) = o.bare(ft).kind()
                        && d == o.sh.ids.vec
                        && o.bare(a[0]) == bare
                    {
                        let s = o.seq_of(y, ft);
                        let j = o.ar.sym(K::MATH, sym::EMPTY);
                        let (z, len, at) = (o.ar.int(0), o.ar.seq_len(s), o.ar.sel(s, j));
                        let s = size(o, bare, at);
                        let parts = [here, o.ar.le(z, j), o.ar.lt(j, len)];
                        let (given, less) = (o.ar.and(&parts), o.ar.lt(s, m));
                        let body = o.ar.implies(given, less);
                        facts.push(o.ar.forall(&[j], body));
                    }
                }
            }
            if facts.is_empty() {
                return None;
            }
            (m, size(o, bare, quant[i]))
        }
    };
    let z = o.ar.int(0);
    let mut given = vec![o.ar.le(z, n), o.ar.lt(n, m)];
    for (q, _) in quant.iter().zip(params) {
        let (lo, hi) = o.ar.range(*q);
        if o.ar.sort(*q) == Sort::Int {
            if lo > crate::term::NEG_INF {
                let l = o.ar.int(lo);
                given.push(o.ar.le(l, *q));
            }
            if hi < crate::term::INF {
                let h = o.ar.int(hi);
                given.push(o.ar.le(*q, h));
            }
        }
    }
    o.bound = quant.clone();
    let p = statement(o, def, &[], &quant);
    o.bound.clear();
    let given = o.ar.and(&given);
    let body = o.ar.implies(given, p?);
    facts.push(o.ar.forall(&quant, body));
    facts.append(&mut o.side);
    Some(facts)
}

fn shape<'p>(sh: &'p Shared<'p>, b: &Body, e: ExprId) -> Option<(LawShape, ExprId, ExprId)> {
    let (x, y) = match b.exprs[e].kind {
        ExprKind::Binary(BinOp::Eq, _, x, y) => (x, y),
        ExprKind::Call { callee, args, .. } => {
            let [x, y] = &b.args[args] else { return None };
            let (parent, name) = match callee {
                Callee::Fn { def, .. } => (sh.comparison_impl(def)?.0, sh.p.defs[def].name),
                Callee::Trait { method, .. } => (sh.p.defs[method].parent, sh.p.defs[method].name),
                _ => return None,
            };
            if parent != sh.ids.eq || name.as_str() != "eq" {
                return None;
            }
            (x.value, y.value)
        }
        _ => return None,
    };
    let call = |e: ExprId| -> Option<(DefId, Vec<ExprId>)> {
        let ExprKind::Call { callee, args, .. } = b.exprs[peel(b, e)].kind else { return None };
        let (def, targs) = match callee {
            Callee::Fn { def, args } => (def, args),
            Callee::Trait { method, args, .. } => resolve::resolve_method(sh.p, method, args)?,
            _ => return None,
        };
        let plain = |a: &Arg| a.mode != Mode::Mut;
        (targs.is_empty() && b.args[args].iter().all(plain)).then(|| (def, b.args[args].iter().map(|a| peel(b, a.value)).collect()))
    };
    let op = |e: ExprId| match call(e) {
        Some((f, args)) if args.len() == 2 => Some((f, args[0], args[1])),
        _ => None,
    };
    let known = |kind: LawKind, of: DefId| Some((LawShape { kind, of, at: ExprId::NONE, defined_alike: false }, x, y));
    let param = |e: ExprId| if let ExprKind::Local(l) = b.exprs[peel(b, e)].kind { b.params.contains(&l).then_some(l) } else { None };
    for (l, r) in [(x, y), (y, x)] {
        if let Some((f, inner)) = call(l)
            && let [inner] = inner[..]
            && let Some((g, given)) = call(inner)
            && let [given] = given[..]
            && param(given).is_some()
            && param(given) == param(r)
        {
            return known(LawKind::Undoes(g), f);
        }
        let Some((f, p, q)) = op(l) else { continue };
        if let (Some((g, a, b1)), Some(c), Some((h, a2, r2))) = (op(p), param(q), op(r))
            && let Some((i, b2, c2)) = op(r2)
            && [g, h, i].iter().all(|x| *x == f)
            && let (Some(a), Some(b1)) = (param(a), param(b1))
            && (param(a2), param(b2), param(c2)) == (Some(a), Some(b1), Some(c))
            && a != b1
            && b1 != c
            && a != c
        {
            return known(LawKind::Associative, f);
        }
        if let (Some(a), Some(c), Some((g, c2, a2))) = (param(p), param(q), op(r))
            && g == f
            && a != c
            && (param(c2), param(a2)) == (Some(c), Some(a))
        {
            return known(LawKind::Commutative, f);
        }
        if let Some(v) = param(r) {
            let fixed = |e: ExprId| {
                let mut free = true;
                visit(b, e, &mut |x| free &= !matches!(b.exprs[x].kind, ExprKind::Local(_)));
                free
            };
            match (param(p), param(q)) {
                (Some(a), Some(c)) if a == v && c == v => return known(LawKind::Idempotent, f),
                (Some(a), None) if a == v && fixed(q) => return Some((LawShape { kind: LawKind::RightIdentity, of: f, at: q, defined_alike: false }, x, y)),
                (None, Some(c)) if c == v && fixed(p) => return Some((LawShape { kind: LawKind::LeftIdentity, of: f, at: p, defined_alike: false }, x, y)),
                _ => {}
            }
        }
    }
    None
}
fn nothing_hidden(sh: &Shared, f: DefId, targs: Tys, depth: u32) -> bool {
    let info = sh.info(f);
    let Some(b) = sh.p.body(f) else { return false };
    let given = |args: Tys| intern_tys(&args.iter().map(|t| t.subst(targs)).collect::<Vec<_>>());
    let calls = |x: &Expr| match x.kind {
        ExprKind::Call { callee: Callee::Fn { def, args }, .. } => nothing_hidden(sh, def, given(args), depth + 1),
        ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } => {
            let args = given(args);
            let compares = [sh.ids.eq, sh.ids.ord].contains(&sh.p.defs[method].parent) && matches!(args[0].kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char);
            compares || resolve::resolve_method(sh.p, method, args).is_some_and(|m| nothing_hidden(sh, m.0, m.1, depth + 1))
        }
        ExprKind::Call { .. } => false,
        _ => true,
    };
    depth < INLINE_DEPTH && info.inline && !info.recursive && b.requires.is_empty() && b.exprs.raw.iter().all(calls)
}
fn operand(b: &Body, e: ExprId) -> Ty {
    match b.exprs[e].kind {
        ExprKind::Binary(_, _, x, _) => b.ty(x),
        ExprKind::Call { args, .. } => b.ty(b.args[args][0].value),
        _ => Ty::ERROR,
    }
}
fn identical(o: &mut Ops, a: T, b: T, t: Ty, depth: u32) -> T {
    let n = o.variants(t);
    let t = o.bare(t);
    if o.is_vec(t) || depth > 4 || !matches!(t.kind(), TyKind::Adt(..) | TyKind::Tuple(_)) {
        return o.ar.eq(a, b);
    }
    let (x, y) = (o.ar.tag(a, n), o.ar.tag(b, n));
    let mut all = vec![o.ar.eq(x, y)];
    for v in 0..n {
        let k = o.ar.int(v as i128);
        let here = o.ar.eq(x, k);
        for i in 0..o.field_count(t, v) {
            let p = o.field_proj(t, v, i);
            let (c, d) = (o.get(a, p), o.get(b, p));
            let same = identical(o, c, d, o.field_ty(t, v, i), depth + 1);
            all.push(o.ar.implies(here, same));
        }
    }
    o.ar.and(&all)
}
fn visit(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    f(e);
    let mut kids = vec![];
    crate::visit::children(b, e, &mut |c| kids.push(c));
    kids.into_iter().for_each(|k| visit(b, k, f));
}
fn peel(b: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Block { stmts, tail } = b.exprs[e].kind {
        if !stmts.is_empty() || tail.is_none() {
            break;
        }
        e = tail;
    }
    e
}
pub fn law_uses(b: &Body) -> Vec<DefId> {
    b.stmts.raw.iter().filter_map(|s| if let StmtKind::Assert { by, .. } = s.kind { by.some() } else { None }).filter_map(|e| if let ExprKind::Call { callee: Callee::Fn { def, .. }, .. } = b.exprs[e].kind { Some(def) } else { None }).collect()
}
pub fn uses_law(sh: &Shared, from: DefId, to: DefId) -> bool {
    let mut stack = vec![from];
    let mut seen = vec![];
    while let Some(d) = stack.pop() {
        if d == to {
            return true;
        }
        if seen.contains(&d) {
            continue;
        }
        seen.push(d);
        stack.extend(sh.p.body(d).map_or(vec![], law_uses));
    }
    false
}
