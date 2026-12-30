use crate::ctx::*;
use crate::discharge::{Engine, Failure, Ground};
use crate::exec::Exec;
use crate::ops::{Frame, INLINE_DEPTH, Key, Ops, Watch, Watched};
use crate::shared::Shared;
use crate::smt::{Limits, Verdict};
use crate::term::{Arena, K, Sort, T};
use dream_base::{Diag, FxHashMap, Symbol, sym};
use dream_sema::resolve;
use dream_thir::reads::{Reads, replay, tracked};
use dream_thir::*;
use std::cell::RefCell;
use std::sync::Arc;

type Answers = FxHashMap<DefId, Answer>;

#[derive(Clone)]
pub struct Answer {
    holds: bool,
    reads: Reads,
    met_a_cycle: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Asked {
    IsLawful,
    Terminates,
    TerminatesInAnyOrder,
    GivesAValue,
    GivesAValueInAnyOrder,
    InAnyOrder,
}

#[derive(Default)]
struct Asking {
    open: Vec<(Asked, DefId)>,
    meanwhile: FxHashMap<(Asked, DefId), Answer>,
    met_a_cycle: bool,
}

thread_local! {
    static ASKING: RefCell<Asking> = RefCell::default();
}

pub fn once(known: &std::sync::Mutex<Answers>, asked: Asked, d: DefId, f: impl FnOnce() -> bool) -> bool {
    let from_outside = ASKING.with_borrow(|a| a.open.is_empty());
    let known_for_all = || known.lock().unwrap().get(&d).filter(|a| from_outside || !a.met_a_cycle).cloned();
    if let Some(a) = known_for_all().or_else(|| ASKING.with_borrow(|a| a.meanwhile.get(&(asked, d)).cloned())) {
        replay(&a.reads);
        ASKING.with_borrow_mut(|x| x.met_a_cycle |= a.met_a_cycle && !from_outside);
        return a.holds;
    }
    let around = ASKING.with_borrow_mut(|a| {
        if a.open.contains(&(asked, d)) {
            a.met_a_cycle = true;
            return None;
        }
        a.open.push((asked, d));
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
        ASKING.with_borrow_mut(|a| a.meanwhile.insert((asked, d), answer));
    }
    holds
}

fn valid(e: &mut Engine, o: &mut Ops, facts: &[T], goal: T) -> bool {
    valid_within(e, o, facts, goal, Limits::FULL)
}
fn valid_within(e: &mut Engine, o: &mut Ops, facts: &[T], goal: T, limits: Limits) -> bool {
    let mut f = facts.to_vec();
    f.append(&mut o.side);
    f.push(o.ar.not(goal));
    matches!(e.solve(o, &f, limits), Verdict::Unsat)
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
    let sh = sh.p.impls[&im].methods.values().next().map_or(sh, |f| sh.as_wide_as_possible(*f));
    once(&sh.lawful, Asked::IsLawful, im, || {
        let i = &sh.p.impls[&im];
        let ImplOf::Trait(of) = i.of else { return false };
        let total = of.def == sh.ids.ord;
        let method = |n: &str| i.methods.get(&Symbol::intern(n)).copied();
        if i.methods.len() != 1 {
            return false;
        }
        let Some(f) = method(if total { "cmp" } else { "eq" }) else { return false };
        if !total && crate::parts::compares_parts(sh, &i.generics.bounds, f) {
            return true;
        }
        let info = sh.info(f);
        if !info.inline || info.recursive {
            return false;
        }
        let mut o = Ops::new(sh);
        o.bounds = i.generics.bounds.to_vec();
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

struct Member<'p> {
    ops: Ops<'p>,
    engine: Engine,
    params: Vec<(T, Ty)>,
    facts: Vec<T>,
    defined: T,
    required: Option<T>,
}
struct Edge {
    from: usize,
    to: usize,
    call: Watched,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Measure {
    Part(u8),
    Number(u8),
    Ahead(u8, u8),
}

fn first_of_its_family<'p>(sh: &'p Shared<'p>, def: DefId) -> (&'p Shared<'p>, &'p Arc<[DefId]>, DefId) {
    let sh = sh.as_wide_as_possible(def);
    let family = sh.family(def);
    (sh, family, if family.binary_search(&def).is_ok() { family[0] } else { def })
}
pub fn is_given_up<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    let (sh, _, def) = first_of_its_family(sh, def);
    sh.given_up.lock().unwrap().contains(&def)
}
pub fn terminates_somehow<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    terminates(sh, def) || terminates_in_any_order(sh, def)
}
pub fn terminates<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    terminates_by(sh, def, false)
}
pub fn terminates_in_any_order<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    terminates_by(sh, def, sh.as_wide_as_possible(def).family(def).iter().any(|d| relies_on_laws(sh, *d)))
}
pub fn relies_on_laws(sh: &Shared, def: DefId) -> bool {
    sh.p.fns.get(&def).is_some_and(|s| !crate::promising_params(sh.p, &s.generics.bounds).is_empty())
}
fn terminates_by<'p>(sh: &'p Shared<'p>, def: DefId, in_any_order: bool) -> bool {
    let (sh, family, def) = first_of_its_family(sh, def);
    let (known, asked) = if in_any_order { (&sh.terminates_in_any_order, Asked::TerminatesInAnyOrder) } else { (&sh.terminates, Asked::Terminates) };
    once(known, asked, def, || {
        let before = ASKING.with_borrow_mut(|a| {
            let before = a.open.len();
            a.open.extend(family.iter().filter(|d| **d != def).map(|d| (asked, *d)));
            before
        });
        let ends = ends(sh, family, in_any_order);
        ASKING.with_borrow_mut(|a| a.open.truncate(before));
        if ends.is_none() {
            sh.given_up.lock().unwrap().insert(def);
        }
        ends == Some(true)
    })
}
fn member<'p>(sh: &'p Shared<'p>, def: DefId, family: &Arc<[DefId]>, in_any_order: bool) -> Option<(Member<'p>, Vec<Watched>)> {
    let (b, sig) = (sh.p.body(def)?, sh.p.fns.get(&def)?);
    let lemma = sig.flavor == FnFlavor::Ghost && sig.ret == Ty::UNIT;
    if !sh.info(def).inline && !(lemma && crate::shared::simple(b, b.value.0)) {
        return None;
    }
    let mut o = Ops::new(sh);
    o.bounds = sig.generics.bounds.to_vec();
    if in_any_order {
        o.lawless = crate::promising_params(sh.p, &o.bounds);
    }
    let mut fr = Frame::new(def, b, &[]);
    fr.math = sig.flavor == FnFlavor::Ghost;
    let mut params = vec![];
    for l in &b.params {
        let t = b.locals[*l].ty;
        let v = o.fresh(t, b.locals[*l].name);
        fr.env[l.0 as usize] = v;
        params.push((v, t));
    }
    o.watch = Some(Watch { family: family.clone(), ..Watch::default() });
    o.needs = Some(vec![]);
    o.eval(&mut fr, b.value.0);
    let calls = o.watch.replace(Watch::default()).unwrap().calls;
    let defined: Vec<T> = o.needs.take().unwrap().iter().map(|n| n.1).collect();
    let defined = o.ar.and(&defined);
    let required = (!b.ensures.is_empty()).then(|| {
        fr.math = true;
        let r: Vec<T> = b.requires.iter().map(|e| o.eval(&mut fr, *e)).collect();
        o.ar.and(&r)
    });
    if o.partly_lawless || !in_any_order && calls.iter().any(|c| !c.keeps_orders) {
        return None;
    }
    let facts = std::mem::take(&mut o.side);
    Some((Member { ops: o, engine: Engine::default(), params, facts, defined, required }, calls))
}
fn ends<'p>(sh: &'p Shared<'p>, family: &Arc<[DefId]>, in_any_order: bool) -> Option<bool> {
    let (mut members, mut edges) = (vec![], vec![]);
    for (from, d) in family.iter().enumerate() {
        let Some((m, calls)) = member(sh, *d, family, in_any_order) else { return Some(false) };
        members.push(m);
        edges.extend(calls.into_iter().map(|call| Edge { from, to: family.binary_search(&call.to).unwrap(), call }));
    }
    let measures: Vec<Vec<Measure>> = members
        .iter_mut()
        .map(|m| {
            let mut all = vec![];
            for (i, (x, t)) in m.params.clone().into_iter().enumerate().take(64) {
                if m.ops.ar.sort(x) != Sort::Int {
                    all.push(Measure::Part(i as u8));
                }
                if measure(&mut m.ops, x, t).is_some() {
                    all.push(Measure::Number(i as u8));
                }
            }
            let values: Vec<T> = m.params.iter().map(|p| p.0).collect();
            let ends: Vec<u8> = lengths(&mut m.ops, &m.params, &values).iter().enumerate().filter(|(_, x)| x.is_some()).map(|(i, _)| i as u8).take(8).collect();
            let numbers = (0..values.len().min(64)).filter(|i| m.ops.ar.sort(values[*i]) == Sort::Int);
            all.extend(numbers.flat_map(|i| ends.iter().map(move |end| Measure::Ahead(*end, i as u8))));
            all
        })
        .collect();
    let asked: Vec<Vec<(T, Ty)>> = members.iter().map(|m| m.params.clone()).collect();
    let mut known = FxHashMap::default();
    let mut left: Vec<usize> = (0..edges.len()).collect();
    loop {
        without_dead_ends(&edges, &mut left, family.len());
        if left.is_empty() {
            return Some(true);
        }
        let mut chosen = vec![None; family.len()];
        let most = measures.iter().map(Vec::len).max().unwrap_or(0);
        let mut tries = 4000 + family.len() * most * most;
        let mut near = vec![vec![]; family.len()];
        for e in &left {
            near[edges[*e].from].push(*e);
            near[edges[*e].to].push(*e);
        }
        let mut compare = |e: usize, a: Measure, b: Measure| *known.entry((e, a, b)).or_insert_with(|| compared(&mut members[edges[e].from], &edges[e].call, &asked[edges[e].to], a, b));
        if !choose(&edges, (&left, 0), &near, &measures, &mut chosen, &mut tries, &mut compare) {
            return (tries != 0).then_some(false);
        }
        left.retain(|e| !compare(*e, chosen[edges[*e].from].unwrap(), chosen[edges[*e].to].unwrap()).1);
    }
}
fn without_dead_ends(edges: &[Edge], left: &mut Vec<usize>, many: usize) {
    let mut goes_on = vec![0; many];
    let mut comes_from: Vec<Vec<usize>> = vec![vec![]; many];
    for e in left.iter() {
        goes_on[edges[*e].from] += 1;
        comes_from[edges[*e].to].push(edges[*e].from);
    }
    let mut ends: Vec<usize> = (0..many).filter(|n| goes_on[*n] == 0).collect();
    while let Some(n) = ends.pop() {
        for from in std::mem::take(&mut comes_from[n]) {
            goes_on[from] -= 1;
            if goes_on[from] == 0 {
                ends.push(from);
            }
        }
    }
    left.retain(|e| goes_on[edges[*e].to] != 0);
}
#[allow(clippy::too_many_arguments)]
fn choose(edges: &[Edge], (left, from): (&[usize], usize), near: &[Vec<usize>], measures: &[Vec<Measure>], chosen: &mut Vec<Option<Measure>>, tries: &mut usize, compare: &mut dyn FnMut(usize, Measure, Measure) -> (bool, bool)) -> bool {
    let next = (from..left.len()).find_map(|i| [edges[left[i]].from, edges[left[i]].to].into_iter().find(|m| chosen[*m].is_none()).map(|m| (i, m)));
    let Some((from, next)) = next else {
        return left.iter().any(|e| compare(*e, chosen[edges[*e].from].unwrap(), chosen[edges[*e].to].unwrap()).1);
    };
    for m in &measures[next] {
        if *tries == 0 {
            return false;
        }
        *tries -= 1;
        chosen[next] = Some(*m);
        let fits = near[next].iter().all(|e| match (chosen[edges[*e].from], chosen[edges[*e].to]) {
            (Some(a), Some(b)) => compare(*e, a, b).0,
            _ => true,
        });
        if fits && choose(edges, (left, from), near, measures, chosen, tries, compare) {
            return true;
        }
    }
    chosen[next] = None;
    false
}
fn compared(m: &mut Member, call: &Watched, asked: &[(T, Ty)], from: Measure, to: Measure) -> (bool, bool) {
    let o = &mut m.ops;
    let (stays, falls) = match (from, to) {
        (Measure::Part(i), Measure::Part(j)) => {
            let (x, t) = m.params[i as usize];
            let Some((fits, less, _)) = within(o, call.args[j as usize], x, t) else { return (false, false) };
            (fits, o.ar.and(&[fits, less]))
        }
        (Measure::Part(_), _) | (_, Measure::Part(_)) => return (false, false),
        _ => {
            let values: Vec<T> = m.params.iter().map(|p| p.0).collect();
            let (Some(a), Some(b)) = (amount(o, from, &m.params, &values), amount(o, to, asked, &call.args)) else { return (false, false) };
            let zero = o.ar.int(0);
            let falls = [o.ar.le(zero, b), o.ar.lt(b, a)];
            (o.ar.le(b, a), o.ar.and(&falls))
        }
    };
    let mut facts = m.facts.clone();
    facts.push(call.path);
    let given: Vec<T> = if call.in_a_step { m.required.into_iter().collect() } else { [m.defined].into_iter().chain(m.required).collect() };
    let mut holds = |goal: T| {
        goal != Arena::FALSE
            && given.iter().all(|g| {
                let facts: Vec<T> = facts.iter().copied().chain([*g]).collect();
                valid(&mut m.engine, o, &facts, goal)
            })
    };
    if holds(falls) { (true, true) } else { (holds(stays), false) }
}
fn amount(o: &mut Ops, m: Measure, params: &[(T, Ty)], values: &[T]) -> Option<T> {
    match m {
        Measure::Part(_) => None,
        Measure::Number(i) => measure(o, *values.get(i as usize)?, params.get(i as usize)?.1),
        Measure::Ahead(end, i) => {
            let end = (*lengths(o, params, values).get(end as usize)?)?;
            Some(o.ar.sub(end, *values.get(i as usize)?))
        }
    }
}
fn lengths(o: &mut Ops, params: &[(T, Ty)], values: &[T]) -> Vec<Option<T>> {
    let mut all = vec![];
    for (v, (_, t)) in values.iter().zip(params) {
        all.push(length(o, *v, *t));
        let bare = o.bare(*t);
        let TyKind::Adt(d, _) = bare.kind() else { continue };
        if o.is_vec(bare) || !o.sh.p.adts.contains_key(&d) || o.variants(bare) != 1 {
            continue;
        }
        for f in 0..o.field_count(bare, 0).min(32) {
            let (ft, p) = (o.field_ty(bare, 0, f), o.field_proj(bare, 0, f));
            let part = o.get(*v, p);
            all.push(length(o, part, ft));
        }
    }
    all
}
fn measure(o: &mut Ops, v: T, t: Ty) -> Option<T> {
    if o.ar.sort(v) == Sort::Int {
        return Some(v);
    }
    length(o, v, t)
}
fn length(o: &mut Ops, v: T, t: Ty) -> Option<T> {
    let seq = o.is_vec(t) || o.ar.is_seq(v) || matches!(o.bare(t).kind(), TyKind::Adt(d, _) if d == o.sh.ids.string);
    if !seq {
        return None;
    }
    let s = o.seq_of(v, t);
    Some(o.ar.seq_len(s))
}
fn within(o: &mut Ops, y: T, x: T, t: Ty) -> Option<(T, T, Ty)> {
    use crate::term::Op;
    if y == x {
        return Some((Arena::TRUE, Arena::FALSE, t));
    }
    let zero = o.ar.int(0);
    match o.ar.op(y) {
        Op::Fld => {
            let (fits, less, t) = within(o, o.ar.arg(y, 0), x, t)?;
            let whole = o.ar.arg(y, 0);
            let (variant, i) = ((o.ar.payload(y) >> 32) as u32, o.ar.payload(y) as u32);
            let t = o.bare(t);
            let t = o.sh.ghost(t).map_or(t, |x| o.bare(x));
            if o.is_vec(t) {
                return ((variant, i) == (0, 0)).then_some((fits, less, t));
            }
            let n = o.variants(t);
            let (tag, k) = (o.ar.tag(whole, n), o.ar.int(variant as i128));
            let here = if n > 1 { o.ar.eq(tag, k) } else { Arena::TRUE };
            let inner = o.field_ty(t, variant, i);
            (inner != Ty::ERROR).then(|| (o.ar.and(&[fits, here]), Arena::TRUE, inner))
        }
        Op::Sel => {
            let (list, i) = (o.ar.arg(y, 0), o.ar.arg(y, 1));
            let (fits, _, t) = within(o, list, x, t)?;
            let t = o.bare(t);
            let elem = match o.sh.ghost(t).map_or(t, |x| o.bare(x)).kind() {
                TyKind::Slice(e) | TyKind::Array(e, _) => e,
                TyKind::Adt(_, [e]) => *e,
                _ => return None,
            };
            let n = o.ar.seq_len(list);
            let all = [fits, o.ar.le(zero, i), o.ar.lt(i, n)];
            Some((o.ar.and(&all), Arena::TRUE, elem))
        }
        Op::Sub => {
            let (list, lo, hi) = (o.ar.arg(y, 0), o.ar.arg(y, 1), o.ar.arg(y, 2));
            let (fits, less, t) = within(o, list, x, t)?;
            let n = o.ar.seq_len(list);
            let all = [fits, o.ar.le(zero, lo), o.ar.le(lo, hi), o.ar.le(hi, n)];
            let any = [less, o.ar.lt(zero, lo), o.ar.lt(hi, n)];
            Some((o.ar.and(&all), o.ar.or(&any), t))
        }
        Op::App => {
            let Some(t) = o.held_by_a_box(y) else { return None };
            let (fits, _, _) = within(o, o.ar.arg(y, 0), x, t)?;
            Some((fits, Arena::TRUE, t))
        }
        Op::Ite => {
            let (c, a, b) = (o.ar.arg(y, 0), o.ar.arg(y, 1), o.ar.arg(y, 2));
            let ((f, l, t), (g, m, _)) = (within(o, a, x, t)?, within(o, b, x, t)?);
            Some((o.ar.ite(c, f, g), o.ar.ite(c, l, m), t))
        }
        _ => None,
    }
}

fn holds<'p>(o: &mut Ops<'p>, fr: &mut Frame<'p>, e: ExprId) -> (T, T) {
    fr.math = true;
    let outer = o.needs.replace(vec![]);
    let v = o.eval(fr, e);
    let needs = std::mem::replace(&mut o.needs, outer).unwrap();
    let conds: Vec<T> = needs.iter().map(|n| n.1).collect();
    (v, o.ar.and(&conds))
}
fn named<'p>(o: &mut Ops<'p>, fr: &mut Frame<'p>, pat: PatId, init: ExprId) -> [T; 2] {
    let (v, ok) = holds(o, fr, init);
    [ok, o.pattern(fr, pat, v, None)]
}
pub fn statement<'p>(o: &mut Ops<'p>, def: DefId, targs: Tys, vals: &[T]) -> Option<T> {
    if o.sh.p.laws.get(&def).is_some_and(|l| l.sampled) {
        return None;
    }
    let b = o.sh.p.body(def)?;
    let mut fr = Frame::new(def, b, targs);
    for (l, v) in b.params.iter().zip(vals) {
        fr.env[l.0 as usize] = *v;
    }
    let ExprKind::Block { stmts, .. } = b.exprs[b.value.0].kind else { return None };
    let fits = o.fits(b, targs, vals);
    let (mut all, mut given) = (vec![], vec![]);
    for s in &b.stmts[stmts] {
        match s.kind {
            StmtKind::Expr(e) => {
                let (v, ok) = holds(o, &mut fr, e);
                let ok = o.ar.and(&[&given[..], &[ok]].concat());
                all.push(o.ar.implies(ok, v));
            }
            StmtKind::Let { pat, init, .. } if init.is_some() => given.extend(named(o, &mut fr, pat, init)),
            _ => {}
        }
    }
    let all = o.ar.and(&all);
    Some(o.ar.implies(fits, all))
}

pub fn prove_law<'p>(o: &mut Ops<'p>, engine: &mut Engine, def: DefId) -> (Vec<Diag>, Vec<LawShape>, Vec<Assumption>) {
    let b = o.sh.p.body(def).unwrap();
    let mut x = Exec::new(o, Frame::new(def, b, &[]));
    let mut params = vec![];
    for l in &b.params {
        let v = x.o.fresh(b.locals[*l].ty, b.locals[*l].name);
        x.fr.env[l.0 as usize] = v;
        params.push((v, b.locals[*l].ty));
    }
    x.flush();
    b.params.iter().for_each(|l| x.trust_local(*l));
    let (mut stated, mut given) = (vec![], vec![]);
    if let ExprKind::Block { stmts, .. } = b.exprs[b.value.0].kind {
        for s in &b.stmts[stmts] {
            match s.kind {
                StmtKind::Expr(e) => {
                    let (v, ok) = holds(x.o, &mut x.fr, e);
                    x.exists(e);
                    let ok = x.o.ar.and(&[&given[..], &[ok]].concat());
                    let goal = x.o.ar.implies(ok, v);
                    stated.push(e);
                    x.owes(goal, Why::Law(s.span), |own| Some(Clause { given: vec![ok], ..Clause::of(own, e, Named::Alike) }));
                }
                StmtKind::Let { pat, init, .. } if init.is_some() => {
                    x.exists(init);
                    given.extend(named(x.o, &mut x.fr, pat, init));
                    x.flush();
                }
                _ => x.stmt(s),
            }
        }
    }
    let Exec { tree, mut loops, obligations, expected, scenes, assumptions, .. } = x;
    let mut bits = vec![0; b.exprs.len()];
    let mut open: Option<Vec<(Why, T)>> = None;
    let (mut failures, mut inductions) = (vec![], vec![]);
    for limits in [Limits::NEAR, Limits::FULL] {
        engine.budget = limits;
        failures = engine.run(o, &tree, &mut loops, &obligations, &expected, &mut bits);
        failures.retain(|f| !matches!(f.obligation.why, Why::Law(_)) || open.as_ref().is_none_or(|o| o.contains(&(f.obligation.why, f.part))));
        let mut still_open = |o: &mut Ops<'p>, given: &[T], f: &Failure| {
            if !matches!(f.obligation.why, Why::Law(_)) {
                return true;
            }
            let mut facts = given.to_vec();
            let mut at = f.obligation.node;
            while at != ROOT {
                if let NodeKind::Fact(t) = tree.nodes[at as usize].kind {
                    facts.push(t);
                }
                at = tree.nodes[at as usize].prev;
            }
            !valid_within(engine, o, &facts, f.part, limits)
        };
        for i in 0..params.len() {
            if failures.is_empty() {
                break;
            }
            let Some(given) = neighbours(o, def, &params, i) else { continue };
            failures.retain(|f| still_open(o, &given, f));
            inductions.push(given);
        }
        open = Some(failures.iter().map(|f| (f.obligation.why, f.part)).collect());
        let mut least: Option<Vec<bool>> = None;
        for i in 0..params.len() {
            let left = |l: &Vec<bool>| l.iter().filter(|x| **x).count();
            if least.as_ref().map_or(failures.len(), left) == 0 {
                break;
            }
            let Some(given) = hypothesis(o, def, &params, i) else { continue };
            let now: Vec<bool> = failures.iter().map(|f| still_open(o, &given, f)).collect();
            if least.as_ref().is_none_or(|l| left(&now) < left(l)) {
                least = Some(now);
            }
            inductions.push(given);
        }
        if let Some(least) = least {
            let mut least = least.into_iter();
            failures.retain(|_| least.next().unwrap());
        }
        if failures.is_empty() {
            break;
        }
        if limits.depth != Limits::FULL.depth {
            inductions.clear();
        }
    }
    engine.budget = Limits::FULL;
    failures.dedup_by(|b, a| matches!(a.obligation.why, Why::Law(_)) && a.obligation.why == b.obligation.why);
    let mut shapes: Vec<LawShape> = vec![];
    for e in stated {
        if !failures.iter().any(|f| matches!(f.obligation.why, Why::Law(_)))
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
    let mut ground = Ground { tree, loops, inductions };
    let diags = failures.iter().map(|f| crate::report::diagnose(o, engine, &mut ground, b, f, &scenes)).collect();
    (diags, shapes, assumptions)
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
    let given = [o.ar.le(z, n), o.ar.lt(n, m)];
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
pub fn identical(o: &mut Ops, a: T, b: T, t: Ty, depth: u32) -> T {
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
pub fn visit(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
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
