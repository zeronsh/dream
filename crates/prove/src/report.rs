use crate::ctx::{ROOT, Scene, When, Why};
use crate::discharge::{Engine, Failure, Ground};
use crate::ends::{Doubt, doubt};
use crate::exec::{Belief, Believed};
use crate::locate::locate;
use crate::ops::{Frame, Key, Lack, Need, Ops};
use crate::smt::Model;
use crate::term::{Arena, Op, Sort, T};
use dream_base::{Diag, FxHashMap, FxHashSet, Symbol};
use dream_thir::reads::Read;
use dream_thir::*;

const BOUND: [&str; 4] = ["i", "j", "k", "m"];

pub struct Shown<'a, 'p> {
    o: &'a mut Ops<'p>,
    of: FxHashMap<T, String>,
    shown: Vec<T>,
}

impl<'p> Shown<'_, 'p> {
    pub fn of<'a>(o: &'a mut Ops<'p>, own: &Frame<'p>) -> Shown<'a, 'p> {
        let mut n = Shown { o, of: FxHashMap::default(), shown: vec![] };
        for (l, v) in own.env.iter().enumerate().filter(|x| x.1.is_some()) {
            let local = &own.body.locals[LocalId(l as u32)];
            if !local.name.as_str().is_empty() {
                n.bind(*v, own.local_ty(LocalId(l as u32)), crate::words::written(local.name), 0);
            }
        }
        n
    }
    pub fn related(&self, goal: T) -> Vec<(T, String)> {
        related(&self.o.ar, goal, &self.shown).into_iter().map(|t| (t, self.of.get(&t).cloned().unwrap_or_else(|| self.term(t)))).collect()
    }
    fn bind(&mut self, v: T, t: Ty, name: String, depth: u32) {
        if matches!(self.o.ar.op(v), Op::Lin if self.o.ar.args(v).is_empty()) || matches!(self.o.ar.op(v), Op::True | Op::False) {
            return;
        }
        let own_step = |x: &T| self.o.ar.hint(*x).is_some_and(|h| h.as_str() == name);
        if self.o.ar.op(v) == Op::Lin && self.o.ar.args(v).iter().any(own_step) {
            return;
        }
        let bare = self.o.bare(t);
        self.shown.push(v);
        self.of.entry(v).or_insert_with(|| name.clone());
        if self.o.ar.sort(v) != Sort::Val {
            return;
        }
        let string = matches!(bare.kind(), TyKind::Adt(d, _) if d == self.o.sh.ids.string);
        if self.o.is_vec(bare) || self.o.ar.is_seq(v) || string {
            let s = self.o.seq_of(v, bare);
            let n = self.o.ar.seq_len(s);
            self.of.entry(s).or_insert_with(|| name.clone());
            self.of.entry(n).or_insert_with(|| format!("{name}.len"));
            self.shown.push(n);
            return;
        }
        if self.o.variants(bare) > 1 {
            return self.bind_variants(v, bare, &name);
        }
        if depth == 3 {
            return;
        }
        let names: Vec<String> = match bare.kind() {
            TyKind::Adt(d, _) => self.o.sh.p.adts.get(&d).and_then(|a| a.variants.first()).map_or(vec![], |v| v.fields.iter().map(|f| f.name.to_string()).collect()),
            TyKind::Tuple(ts) => (0..ts.len()).map(|i| i.to_string()).collect(),
            _ => vec![],
        };
        for (i, f) in names.iter().enumerate() {
            let p = self.o.field_proj(bare, 0, i as u32);
            let x = self.o.get(v, p);
            self.bind(x, self.o.field_ty(bare, 0, i as u32), format!("{name}.{f}"), depth + 1);
        }
    }
    fn bind_variants(&mut self, v: T, t: Ty, name: &str) {
        let Some(a) = t.as_adt().and_then(|(d, _)| self.o.sh.p.adts.get(&d)) else { return };
        let n = a.variants.len() as u32;
        let tag = self.o.ar.tag(v, n);
        for (i, x) in a.variants.iter().enumerate() {
            let k = self.o.ar.int(i as i128);
            let here = self.o.ar.eq(tag, k);
            let fields = match (x.tuple, x.fields.len()) {
                (_, 0) => String::new(),
                (true, k) => format!("({})", vec!["_"; k].join(", ")),
                _ => " { .. }".to_string(),
            };
            self.of.entry(here).or_insert_with(|| format!("{name} is {}{fields}", x.name));
        }
    }
    pub fn index(&self, t: T) -> String {
        self.int(t, false)
    }
    fn int(&self, t: T, tight: bool) -> String {
        let ar = &self.o.ar;
        if let Some(n) = self.of.get(&t) {
            return n.clone();
        }
        if ar.op(t) != Op::Lin {
            return self.term(t);
        }
        let mut s = String::new();
        let list: Vec<(T, i128)> = ar.args(t).iter().copied().zip(ar.lin_coefs(t).iter().copied()).collect();
        let (pos, neg): (Vec<_>, Vec<_>) = list.into_iter().partition(|x| x.1 > 0);
        for (x, c) in pos.into_iter().chain(neg) {
            let (sign, c) = (c < 0, c.abs());
            if !s.is_empty() || sign {
                s += if s.is_empty() { "-" } else if sign { " - " } else { " + " };
            }
            if c != 1 {
                s += &format!("{c} * ");
            }
            s += &self.term(x);
        }
        let k = ar.lin_const(t);
        if s.is_empty() {
            return k.to_string();
        }
        if k != 0 {
            s += &format!(" {} {}", if k < 0 { '-' } else { '+' }, k.abs());
        }
        if tight { format!("({s})") } else { s }
    }
    fn list(&self, t: T) -> String {
        self.o.ar.args(t).iter().map(|a| self.term(*a)).collect::<Vec<_>>().join(", ")
    }
    fn term(&self, t: T) -> String {
        let ar = &self.o.ar;
        if let Some(n) = self.of.get(&t) {
            return n.clone();
        }
        let a = |i: usize| ar.arg(t, i);
        let infix = |op: &str| format!("({} {op} {})", self.term(a(0)), self.term(a(1)));
        match ar.op(t) {
            Op::Lin => self.int(t, true),
            Op::Sym => ar.hint(t).filter(|h| !h.as_str().is_empty()).map_or("_".into(), |h| h.to_string()),
            Op::BVar => BOUND[(ar.payload(t) % 4) as usize].into(),
            Op::Mul => infix("*"),
            Op::Div => infix("/"),
            Op::Rem => infix("%"),
            Op::BitAnd => infix("&"),
            Op::BitOr => infix("|"),
            Op::BitXor => infix("^"),
            Op::Shl => infix("<<"),
            Op::Shr => infix(">>"),
            Op::Wrap => format!("{} as {}", self.term(a(0)), crate::term::int_ty_of(ar.payload(t)).name()),
            Op::Len => format!("{}.len", self.term(a(0))),
            Op::Sel => format!("{}[{}]", self.term(a(0)), self.int(a(1), false)),
            Op::Sub => format!("{}[{}..{}]", self.term(a(0)), self.int(a(1), false), self.int(a(2), false)),
            Op::Lit => format!("[{}]", self.list(t)),
            Op::Str => format!("{:?}", Symbol(ar.payload(t) as u32).as_str()),
            Op::Rep => format!("[{}; {}]", self.term(a(0)), self.term(a(1))),
            Op::Rank => self.term(a(0)),
            Op::Store => format!("({} with [{}] = {})", self.term(a(0)), self.int(a(1), false), self.term(a(2))),
            Op::Sorted | Op::Perm | Op::Not | Op::And | Op::Or | Op::Le | Op::Eq | Op::Iff | Op::Forall | Op::True | Op::False => self.formula(t, true),
            Op::App => match self.o.keys.get((ar.payload(t) as usize).wrapping_sub(16)) {
                Some(Key::Fn(d, _)) => format!("{}({})", self.o.sh.p.defs[*d].name, self.list(t)),
                Some(Key::Ran(d, _)) => format!("{}({}) returns", self.o.sh.p.defs[*d].name, self.list(t)),
                Some(Key::Behind(_)) => self.list(t),
                Some(Key::Prim(n, _)) => format!("{n}({})", self.list(t)),
                None => "_".into(),
            },
            Op::Ite => format!("(if {} {{ {} }} else {{ {} }})", self.formula(a(0), true), self.term(a(1)), self.term(a(2))),
            Op::Fld => format!("{}.{}", self.term(a(0)), ar.payload(t) as u32),
            _ => "_".into(),
        }
    }
    fn compare(&self, l: T, truth: bool) -> String {
        let l = self.o.ar.lin(l);
        let side = |up: bool| {
            let v: Vec<String> = l.v.iter().filter(|x| (x.1 > 0) == up).map(|(t, c)| if c.abs() == 1 { self.term(*t) } else { format!("{} * {}", c.abs(), self.term(*t)) }).collect();
            (!v.is_empty()).then(|| v.join(" + "))
        };
        match (side(true), side(false), truth, l.k) {
            (Some(p), None, true, k) => format!("{p} <= {}", -k),
            (Some(p), None, false, 0) => format!("{p} > 0"),
            (Some(p), None, false, k) => format!("{p} >= {}", 1 - k),
            (None, Some(n), true, 1) => format!("{n} > 0"),
            (None, Some(n), true, k) => format!("{n} >= {k}"),
            (None, Some(n), false, k) => format!("{n} < {k}"),
            (Some(p), Some(n), true, 1) => format!("{p} < {n}"),
            (Some(p), Some(n), true, 0) => format!("{p} <= {n}"),
            (Some(p), Some(n), true, k) if k > 0 => format!("{p} + {k} <= {n}"),
            (Some(p), Some(n), true, k) => format!("{p} <= {n} + {}", -k),
            (Some(p), Some(n), false, 1) => format!("{n} <= {p}"),
            (Some(p), Some(n), false, 0) => format!("{n} < {p}"),
            (Some(p), Some(n), false, k) if k > 0 => format!("{n} < {p} + {k}"),
            (Some(p), Some(n), false, k) => format!("{n} + {} < {p}", -k),
            (None, None, _, k) => ((k <= 0) == truth).to_string(),
        }
    }
    fn bound_names(&self, t: T) -> String {
        let (base, n) = self.o.ar.forall_shape(t);
        (base..base + n).map(|i| BOUND[(i % 4) as usize]).collect::<Vec<_>>().join(", ")
    }
    fn formula(&self, t: T, truth: bool) -> String {
        let ar = &self.o.ar;
        if let Some(n) = self.of.get(&t) {
            return if truth { n.clone() } else if n.contains(' ') { format!("!({n})") } else { format!("!{n}") };
        }
        let a = |i: usize| ar.arg(t, i);
        match (ar.op(t), truth) {
            (Op::True, _) | (Op::False, _) => ((ar.op(t) == Op::True) == truth).to_string(),
            (Op::Not, _) => self.formula(a(0), !truth),
            (Op::And, true) | (Op::Or, false) => ar.args(t).iter().map(|x| self.formula(*x, truth)).collect::<Vec<_>>().join(" && "),
            (Op::Or, _) | (Op::And, _) => {
                let v = ar.args(t);
                let (given, goals): (Vec<T>, Vec<T>) = v.iter().partition(|x| (ar.op(**x) == Op::Not) == truth);
                let show = |v: &[T], truth: bool, by: &str| v.iter().map(|x| self.formula(*x, truth)).collect::<Vec<_>>().join(by);
                if given.is_empty() || goals.is_empty() { format!("({})", show(v, truth, " || ")) } else { format!("({} implies {})", show(&given, !truth, " && "), show(&goals, truth, " || ")) }
            }
            (Op::Le, _) => self.compare(a(0), truth),
            (Op::Eq, _) => {
                let (l, r) = if ar.as_int(a(0)).is_some() { (a(1), a(0)) } else { (a(0), a(1)) };
                format!("{} {} {}", self.int(l, false), if truth { "==" } else { "!=" }, self.int(r, false))
            }
            (Op::Iff, _) => format!("({}) {} ({})", self.formula(a(0), true), if truth { "==" } else { "!=" }, self.formula(a(1), true)),
            (Op::Forall, true) => format!("forall {}: {}", self.bound_names(t), self.formula(a(0), true)),
            (Op::Forall, false) => format!("exists {}: {}", self.bound_names(t), self.formula(a(0), false)),
            (Op::Sorted, _) => format!("{}sorted({})", if truth { "" } else { "!" }, self.term(a(0))),
            (Op::Perm, _) => format!("{}permutation({})", if truth { "" } else { "!" }, self.list(t)),
            _ => {
                let s = self.term(t);
                if truth { s } else { format!("!{s}") }
            }
        }
    }
}

fn hinted(ar: &Arena, goal: T) -> Vec<T> {
    let (mut stack, mut seen, mut out) = (vec![goal], FxHashSet::default(), vec![]);
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            stack.extend_from_slice(ar.args(t));
            if ar.hint(t).is_some() {
                out.push(t);
            }
        }
    }
    out
}
fn related(ar: &Arena, goal: T, known: &[T]) -> Vec<T> {
    let (mut stack, mut seen, mut out) = (vec![goal], FxHashSet::default(), vec![]);
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            stack.extend_from_slice(ar.args(t));
        }
    }
    for t in known {
        if seen.contains(t) && !out.contains(t) {
            out.push(*t);
        }
    }
    out
}

fn folded_in(o: &Ops, goal: T) -> Option<DefId> {
    let (mut stack, mut seen) = (vec![goal], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            if let Some(def) = o.folded_call(&o.ar, t) {
                return Some(def);
            }
            stack.extend_from_slice(o.ar.args(t));
        }
    }
    None
}

fn keeps_no_word(o: &Ops, f: &Failure) -> Option<(DefId, Doubt)> {
    let (mut stack, mut seen) = (vec![f.part], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if o.ar.op(t) == Op::App
            && let Some(Key::Fn(def, _)) = o.keys.get((o.ar.payload(t) as usize).wrapping_sub(16))
            && let Some(doubt) = doubt(o.sh, *def)
        {
            return Some((*def, doubt));
        }
        stack.extend_from_slice(o.ar.args(t));
    }
    None
}

fn has_no_bounds(o: &Ops, f: &Failure) -> Option<(DefId, IntTy)> {
    let (mut stack, mut seen) = (vec![f.part], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        stack.extend_from_slice(o.ar.args(t));
        let Some(Key::Fn(def, _)) = (o.ar.op(t) == Op::App).then(|| o.keys.get((o.ar.payload(t) as usize).wrapping_sub(16))).flatten() else { continue };
        let Some(sig) = o.sh.p.fns.get(def).filter(|s| s.flavor == FnFlavor::Ghost && o.sh.p.traits.contains_key(&o.sh.p.defs[*def].parent)) else { continue };
        let TyKind::Int(ty) = sig.ret.kind() else { continue };
        let (least, most) = crate::term::int_bounds(ty);
        let is_outside = match f.model.as_ref().and_then(|m| value(&o.ar, m, t)) {
            Some(v) => v < least || v > most,
            None => o.sh.p.contract(*def).is_none_or(|b| b.ensures.is_empty()),
        };
        if is_outside {
            return Some((*def, ty));
        }
    }
    None
}

impl crate::Kept {
    pub fn not_looked_at_for(&self, left_out: &[DefId]) -> Vec<DefId> {
        if left_out.is_empty() {
            return vec![];
        }
        let reads: Vec<Read> = left_out.iter().flat_map(|d| [Read::body(*d), Read::summary(*d)]).collect();
        let nodes = self.settled.closures_with(&reads);
        self.known.iter().filter(|k| nodes.contains(&k.0)).map(|k| k.1).collect()
    }
}

pub fn contradicts(sh: &crate::shared::Shared, def: DefId, x: Believed) -> Diag {
    let name = sh.p.defs[def].name;
    match x.what {
        Belief::Required => Diag::warning("W0715", x.at, format!("nothing satisfies what `{name}` requires")).note(format!("nobody can call `{name}`, and whatever its body claims counts as proven")),
        Belief::Assumed => Diag::warning("W0715", x.at, "this `assume` contradicts what is known here").note("whatever comes after it counts as proven"),
    }
}
pub fn diagnose<'p>(o: &mut Ops<'p>, engine: &mut Engine, ground: &mut Ground, body: &Body, f: &Failure, scenes: &[Scene<'p>]) -> Diag {
    engine.begin_to_tell();
    let mut d = what_is_missing(o, engine, ground, body, f, scenes);
    if let Some((method, ty)) = has_no_bounds(o, f) {
        let p = o.sh.p;
        let (name, of) = (p.defs[method].name, p.defs[p.defs[method].parent].name);
        d = d.note(format!("`{name}` of the trait `{of}` promises no bounds for its number, so it can be outside of `{}`: say them in its `ensures`", ty.name()));
    }
    if let Some((def, doubt)) = keeps_no_word(o, f) {
        let name = o.sh.p.defs[def].name;
        d = match doubt {
            Doubt::MayGoOn(at) => d.label(at, format!("nothing shows that this ends, so what `{name}` ensures is known only after it has run")).note(format!("a claim may use what `{name}` ensures when its loops end: write `decreases` with a number of at least 0 that gets smaller in every round, for example `decreases n - i`")),
            Doubt::MayStop(at) => d.label(at, format!("nothing shows that `{name}` gives a value for all that it takes, so what it ensures is known only after it has run")).note(format!("a claim may use what `{name}` ensures when all checks in it, and in what it calls, are proven")),
        };
    }
    d = tells_what_is_left_out(o, ground, f.obligation.node, d);
    match folded_in(o, f.part) {
        Some(def) => {
            let name = o.sh.p.defs[def].name;
            d.note(format!("`{name}` is `@folded`: what it says is seen by the proofs of its own file only, where a `ghost fn` can state what follows from it"))
        }
        None => d,
    }
}
fn tells_what_is_left_out(o: &mut Ops, ground: &Ground, node: u32, mut d: Diag) -> Diag {
    let p = o.sh.p;
    let nodes = &ground.tree.nodes;
    let mut before = std::iter::successors(Some(node), |n| (*n != ROOT).then(|| nodes[*n as usize].prev)).collect::<Vec<_>>();
    before.sort_unstable();
    let mut told: Vec<DefId> = vec![];
    for x in std::mem::take(&mut o.left_out) {
        if before.binary_search(&x.node).is_ok() && !told.contains(&x.def) && o.sh.contracts(x.def, x.targs).iter().any(|s| !s.body.ensures.is_empty()) {
            told.push(x.def);
            let name = p.defs[x.def].name;
            d = d.label(x.at, format!("what `{name}` ensures is not known here"));
            if let Some((t, total)) = o.who_breaks_the_laws(x.def, x.targs) {
                let (of, sign) = if total { ("Ord", "<") } else { ("Eq", "==") };
                let why = if holds_a_float(p, t, &mut FxHashSet::default()) { "holds a float, and `nan` is not equal to itself" } else { "compares in a way of its own, which nothing shows to agree with itself" };
                let by = if crate::any_order::is_told_of(o.sh, x.def) { format!("the proof of `{name}` relies on laws of `{sign}`") } else { format!("`{name}` is only proven for types that keep the laws of `{sign}`") };
                d = d.note(format!("{by}, and `{}` breaks them: it {why}; what does not compare can go into a function without `{of}`, whose `ensures` is known for every type", p.ty_str(t)));
            }
        }
    }
    d
}
fn holds_a_float(p: &Program, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
    seen.insert(t)
        && match t.kind() {
            TyKind::Float(_) => true,
            TyKind::Slice(x) | TyKind::Array(x, _) | TyKind::View(x) | TyKind::MutRef(x) => holds_a_float(p, x, seen),
            TyKind::Tuple(ts) => ts.iter().any(|x| holds_a_float(p, *x, seen)),
            TyKind::Adt(d, args) => args.iter().any(|x| holds_a_float(p, *x, seen)) || p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| holds_a_float(p, f.ty.subst(args), seen))),
            _ => false,
        }
}
fn what_is_missing<'p>(o: &mut Ops<'p>, engine: &mut Engine, ground: &mut Ground, body: &Body, f: &Failure, scenes: &[Scene<'p>]) -> Diag {
    let p = o.sh.p;
    let scene = &scenes[f.obligation.scene as usize];
    let def = scene.own.def;
    let name = |d: DefId| p.defs[d].name;
    let mut d = match f.obligation.why {
        Why::Raw(_) => unreachable!("conditions of raw operations go to the ledger"),
        Why::Requires { call, callee, .. } => Diag::error("E0700", call, format!("cannot prove what `{}` requires", name(callee))),
        Why::Ensures { at, clause, promised } => {
            let d = Diag::error("E0701", clause, "cannot prove this `ensures`").label(at, "of the value returned here");
            if promised == def { d } else { d.note(format!("promised by `{}`", p.path(promised))) }
        }
        Why::Inherited { clause, promised } => Diag::error("E0701", clause, format!("this `requires` asks for more than `{}` promises its callers", p.path(promised))),
        Why::Entry(s) => Diag::error("E0702", s, "cannot prove this `invariant` when the loop starts"),
        Why::Preserved(s) => Diag::error("E0703", s, "cannot prove that the loop body keeps this `invariant`"),
        Why::Law(s) => Diag::error("E0704", s, "cannot prove this law"),
        Why::Decreases(s) => Diag::error("E0705", s, "cannot prove that this `decreases` on every iteration"),
        Why::Assert(e) => Diag::error("E0706", body.exprs[e].span, "cannot prove this `assert`, and it cannot be checked at runtime"),
        Why::Valid { at, of, when, .. } => {
            let what = match when {
                When::Built => "built here",
                When::Passed => "handed on here",
                When::Returned => "returned here",
                When::Left => "changed by the function that ends here",
                When::Failed => "left behind by the failure here",
                When::Yielded => "that others see at this `yield`",
                When::Captured => "captured here",
                When::Deferred => "that a `defer` uses",
                When::Lent => "changed here through a view, which must keep it at every step",
            };
            Diag::error("E0710", at, format!("cannot prove the `invariant` of the `{}` {what}", name(of)))
        }
        Why::Exists { at, lack, .. } => {
            let what = match lack {
                Lack::Of(Need::InBounds) => "this speaks about a part that may not exist".to_string(),
                Lack::Of(Need::Nonzero) => "this speaks about a division that may be by zero".to_string(),
                Lack::Of(Need::ShiftOk) => "this speaks about a shift that may be too wide".to_string(),
                Lack::Of(_) => "this speaks about a value that may not exist".to_string(),
                Lack::Result(f) => format!("this speaks about a result of `{}` that may not exist: the call can panic", name(f)),
                Lack::Requires(f, _) => format!("this speaks about a call of `{}`, and what that requires is not known", name(f)),
            };
            let d = Diag::error("E0713", body.exprs[at].span, what);
            let d = if let Lack::Requires(_, clause) = lack { d.label(clause, "required here") } else { d };
            return in_general(o, engine, ground, d, f, scene).note("a statement must say when its parts exist, before it speaks about them: `i < v.len && ..`, `i < v.len implies ..` or an earlier clause");
        }
        Why::Unsupported(s, what) => return Diag::error("E0708", s, what),
        Why::Handled { at, service, by } => {
            let (service, by) = (p.ty_str(service), p.ty_str(by));
            return Diag::error("E0701", at, format!("`{by}` cannot promise what `{service}` ensures")).note("this handler is only proven for types whose order keeps its laws, and one of its types breaks them: `a < b` and `b < a` never hold both, `a == b` holds where neither is less, and what is less than something small is less than something large");
        }
        Why::Check(..) | Why::Unreachable(_) | Why::Exact(_) | Why::Checked(_) => unreachable!(),
    };
    if f.ran_out {
        return if let Why::Valid { at, clause, of, .. } = f.obligation.why {
            Diag::error("E0710", at, format!("the `invariant` of `{}` takes `{}` more work to prove than one function gets: {LESS_AT_ONCE}", name(of), name(def))).label(clause, "this was being shown").note(REST_NOT_SEEN)
        } else {
            d.note(format!("all that is shown in `{}` takes more work than one function gets: {LESS_AT_ONCE}", name(def))).note(REST_NOT_SEEN)
        };
    }
    let (clause, asked) = match f.obligation.why {
        Why::Requires { clause, .. } => (clause, "required here"),
        Why::Valid { clause, .. } => (clause, "this must hold"),
        _ => (d.span, ""),
    };
    let whole = if let Why::Valid { when: When::Returned, .. } = f.obligation.why { "result" } else { "self" };
    let missing = locate(o, engine, ground, scene, f.obligation.node, whole);
    if missing.is_empty() {
        if !asked.is_empty() {
            d = d.label(clause, asked);
        }
        if let Why::Valid { path, .. } = f.obligation.why
            && !path.as_str().is_empty()
        {
            d = d.note(format!("of `{}`", if path.as_str().starts_with(['.', '[']) { format!("{whole}{path}") } else { path.to_string() }));
        }
        return in_general(o, engine, ground, d, f, scene);
    }
    if let Why::Requires { callee, call, .. } = f.obligation.why
        && let [only] = &missing[..]
        && only.text == "on_newer_cpu()"
    {
        let (name, at) = (name(callee), only.span);
        let d = d.label(at, format!("`{name}` is `@newer_cpu`, which older processors cannot run"));
        let ask = format!("if has_newer_cpu() {{ {name}(..) }} else {{ .. }}");
        return d.note(if body.exprs.iter().any(|e| e.span == call && matches!(e.kind, ExprKind::FnItem(..))) {
            format!("write a function that asks first, `{ask}` with `use std.cpu.has_newer_cpu`, and take the address of that one")
        } else {
            format!("ask first, with `use std.cpu.has_newer_cpu`: `{ask}`")
        });
    }
    let many = missing.len() > 1;
    if many && !asked.is_empty() {
        d = d.label(clause, asked);
    }
    for m in missing {
        let one = !many && !asked.is_empty();
        if one || m.span != clause {
            d = d.label(m.span, if one { asked } else { "this part is not known to hold" });
        }
        d = d.note(format!("missing: `{}`{}", m.text, m.conditions));
        if let Why::Requires { callee, .. } = f.obligation.why
            && m.text.starts_with("nobody_changes(")
            && p.path(callee).starts_with("std.")
        {
            d = d.note(LOOKED_AT_IN_ITS_PLACE);
        }
        if m.never {
            d = d.note("it is false whenever this point is reached");
        }
        if !m.values.is_empty() {
            d = d.note(format!("counterexample, as far as is known here: {}", m.values.join(", ")));
        }
        if m.gave_up {
            d = d.note(GAVE_UP);
        }
        if let Some(why) = m.no_example {
            d = d.note(why);
        }
    }
    d
}
const LESS_AT_ONCE: &str = "split it into functions that change less at once, or let the `invariant` call a `@folded` `ghost fn` of another file, which is not opened here";
const REST_NOT_SEEN: &str = "what comes after this place was not looked at";
const LOOKED_AT_IN_ITS_PLACE: &str = "other programs can change or cut a file while this one looks at it in its place, so the safe way is to read out of it and to check the copy: `read_from`, `load` and `read_text` of `Mapped`, `read` and `change` of `Shared`; where it is certain that nobody changes or cuts the file as long as the view is used, say so before the call with `assume`, which is recorded in `dream.assume`";
const GAVE_UP: &str = "the proof search ran out of budget: add an `assert` or an `invariant` with an intermediate step";

fn in_general<'p>(o: &mut Ops<'p>, engine: &mut Engine, ground: &mut Ground, mut d: Diag, f: &Failure, scene: &Scene<'p>) -> Diag {
    let mut n = Shown::of(o, &scene.own);
    let goal = n.formula(f.part, true);
    if f.part == Arena::FALSE {
        d = d.note("it is false whenever this point is reached");
    } else if !goal.contains('_') || goal.len() < 200 {
        d = d.note(format!("missing: `{goal}`"));
    }
    match &f.model {
        Some(m) => {
            let shown = std::mem::take(&mut n.shown);
            let mut chosen = related(&n.o.ar, f.part, &shown);
            for t in hinted(&n.o.ar, f.part).into_iter().chain(shown) {
                if !chosen.contains(&t) {
                    chosen.push(t);
                }
            }
            match engine.example(n.o, ground, f.obligation.node, m, f.part, &[]) {
                Err(why) => d = d.note(why),
                Ok(m) => {
                    let values = example(&n, &m, &chosen);
                    if !values.is_empty() {
                        d = d.note(format!("counterexample, as far as is known here: {}", values.join(", ")));
                    }
                }
            }
        }
        None => d = d.note(GAVE_UP),
    }
    d
}
pub fn value(ar: &Arena, m: &Model, t: T) -> Option<i128> {
    if ar.op(t) != Op::Lin {
        return m.ints.get(&t).copied();
    }
    let l = ar.lin(t);
    l.v.iter().try_fold(l.k, |sum, (x, c)| sum.checked_add(m.ints.get(x)?.checked_mul(*c)?))
}
fn example(n: &Shown, m: &Model, shown: &[T]) -> Vec<String> {
    let (mut out, mut names) = (vec![], vec![]);
    for t in shown {
        let name = n.of.get(t).cloned().unwrap_or_else(|| n.term(*t));
        let v = match (value(&n.o.ar, m, *t), m.bools.get(t)) {
            (Some(v), _) => v.to_string(),
            (_, Some(v)) => v.to_string(),
            _ => continue,
        };
        match names.iter().filter(|x| **x == name).count() {
            0 => out.push(format!("{name} = {v}")),
            1 => out.push(format!("{name} before = {v}")),
            _ => continue,
        }
        names.push(name);
        if out.len() == 6 {
            break;
        }
    }
    out
}

pub fn checkable(sh: &crate::shared::Shared, b: &Body, e: ExprId) -> bool {
    let own = match b.exprs[e].kind {
        ExprKind::Quant { .. } | ExprKind::Old(_) | ExprKind::Coerce(Coercion::ToGhost | Coercion::FromGhost, _) => false,
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => sh.p.fns.get(&def).is_none_or(|s| s.flavor != FnFlavor::Ghost),
        _ => true,
    };
    let mut all = own;
    crate::visit::children(b, e, &mut |c| all = all && checkable(sh, b, c));
    all
}

pub fn cannot_run(sh: &crate::shared::Shared, law: DefId) -> Option<Diag> {
    let lists = |t: Ty| matches!(t.kind(), TyKind::Adt(d, _) if sh.p.adts.get(&d).is_some_and(|a| a.is_enum && a.variants.iter().all(|v| v.fields.is_empty())));
    let mut seen = vec![law];
    let mut next = 0;
    while next < seen.len() {
        let d = seen[next];
        next += 1;
        let Some(b) = sh.p.contract(d).filter(|b| b.value.0.is_some()) else { continue };
        for x in &b.exprs.raw {
            let what = match x.kind {
                ExprKind::Quant { var, lo, .. } if lo.is_none() && !lists(b.locals[var].ty) => "it speaks about all values of a type".to_string(),
                ExprKind::Old(_) => "`old` needs a call".to_string(),
                ExprKind::Coerce(Coercion::ToGhost | Coercion::FromGhost, _) => "ghost state does not exist at run time".to_string(),
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost) => {
                    if sh.p.contract(def).is_some_and(|b| b.value.0.is_some()) {
                        if !seen.contains(&def) {
                            seen.push(def);
                        }
                        continue;
                    }
                    format!("`{}` has no body that can run", sh.p.defs[def].name)
                }
                _ => continue,
            };
            return Some(Diag::error("E0708", x.span, format!("the law `{}` cannot be sampled: {what}", sh.p.defs[law].name)));
        }
    }
    None
}
