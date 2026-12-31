mod meaning;
mod value;

use crate::show::raw;
use crate::smt::rules::{self, Rule};
use crate::smt::sat::{Origin, Origin2, Proof, var};
use crate::term::{Arena, K, Lin, Made, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet};
use meaning::{Local, Model, Unfolded};
use value::V;

pub const MODELS: usize = 24;
const LOCAL_MODELS: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Claim {
    Clause(String, Vec<T>),
    Instance(T, Vec<T>, T),
}

#[derive(Clone, Default, Debug)]
pub struct Tally {
    pub again: u64,
    pub models: u64,
    pub without_a_call: u64,
    pub unheard: u64,
    pub terms: u64,
    pub built: [u64; 2],
    pub clauses: [u64; 2],
    pub heard: FxHashMap<(String, usize), u64>,
    pub needed: FxHashMap<(String, usize), u64>,
}

#[cfg(test)]
impl Tally {
    pub fn add(&mut self, o: &Tally) {
        self.again += o.again;
        self.models += o.models;
        self.without_a_call += o.without_a_call;
        self.unheard += o.unheard;
        self.terms += o.terms;
        for i in 0..2 {
            self.built[i] += o.built[i];
            self.clauses[i] += o.clauses[i];
        }
        for (all, new) in [(&mut self.heard, &o.heard), (&mut self.needed, &o.needed)] {
            new.iter().for_each(|(k, n)| *all.entry(k.clone()).or_default() += n);
        }
    }
    pub fn show(&self) {
        println!("{} results proven again, {} models, {} terms, built {:?}, clauses {:?}", self.again, self.models, self.terms, self.built, self.clauses);
        let mut heard: Vec<_> = self.heard.iter().collect();
        heard.sort();
        for ((rule, len), n) in heard {
            let blind: Vec<usize> = (0..*len).filter(|i| !self.needed.contains_key(&(rule.clone(), *i))).collect();
            println!("heard {rule} of {len}: {n} times, blind for {blind:?}");
        }
    }
}

#[cfg_attr(test, derive(Clone))]
#[derive(Default)]
pub struct Judge {
    claims: Vec<Claim>,
    known: FxHashSet<Claim>,
    unfolded: Vec<Unfolded>,
    bounded: Vec<T>,
    pub tally: Tally,
}

impl Judge {
    pub fn forget(&mut self) {
        self.claims.clear();
        self.known.clear();
        self.unfolded.clear();
        self.bounded.clear();
    }
    pub fn hear(&mut self, ar: &mut Arena, p: &Proof) {
        for s in &p.steps {
            self.bounded.extend(p.items(s).iter().filter_map(|i| if let Origin2::Low(t) | Origin2::High(t) = i.0 { Some(t) } else { None }));
            let c: Vec<T> = p.clause(s).iter().map(|&l| if l & 1 == 0 { p.atoms[var(l)] } else { ar.not(p.atoms[var(l)]) }).collect();
            let claim = match &s.origin {
                Origin::Unfold(app, fact) => {
                    let heard = self.unfolded.len();
                    self.unfolded.extend(result_of(ar, *app, *fact, &[]).or_else(|| settled(ar, *app, *fact)));
                    self.unfolded.extend(returns(ar, *app, *fact));
                    self.tally.unheard += (heard == self.unfolded.len()) as u64;
                    continue;
                }
                Origin::Input(_) | Origin::Learned => continue,
                Origin::Instance(f, args) => Claim::Instance(*f, args.clone(), ar.instantiate(*f, args)),
                Origin::Rule(r) => {
                    self.hear_rule(ar, *r);
                    continue;
                }
                Origin::Definition(_) => Claim::Clause("Definition".into(), c),
                Origin::Congruence => Claim::Clause("Congruence".into(), c),
                Origin::Arithmetic => Claim::Clause("Arithmetic".into(), c),
            };
            self.claim(claim);
        }
    }
    pub fn hear_rule(&mut self, ar: &mut Arena, r: Rule) {
        let c = rules::clause(ar, r);
        let name = format!("{r:?}").split('(').next().unwrap().to_owned();
        *self.tally.heard.entry((name.clone(), c.len())).or_default() += 1;
        self.claim(Claim::Clause(name, c));
    }
    #[cfg(test)]
    pub fn hear_unfolded(&mut self, ar: &mut Arena, app: T, fact: T) {
        self.unfolded.extend(result_of(ar, app, fact, &[]));
    }
    #[cfg(test)]
    pub fn hear_told(&mut self, app: T, is: T) {
        self.unfolded.push(Unfolded { app, is, unless: vec![] });
    }
    fn claim(&mut self, claim: Claim) {
        if self.known.insert(claim.clone()) {
            self.claims.push(claim);
        }
    }

    pub fn decide(&mut self, ar: &mut Arena, seed: u64) -> Result<(), String> {
        let made = ar.made.as_mut().map(std::mem::take).unwrap_or_default();
        let mut made: Vec<(Made, T)> = made.into_iter().filter(|(how, r)| !says_the_same(ar, how, *r)).collect();
        made.sort_by_key(|m| m.1);
        let claims = std::mem::take(&mut self.claims);
        self.known.clear();
        let mut unfolded = std::mem::take(&mut self.unfolded);
        unfolded.sort_unstable_by_key(|u| u.app);
        unfolded.dedup_by_key(|u| u.app);
        let told = told(ar, &made, &claims, &unfolded, std::mem::take(&mut self.bounded));
        self.tally.terms += told.iter().filter(|t| **t).count() as u64;
        let mut holds_all_calls = false;
        for i in 0..MODELS {
            let mut m = Model::new(ar, value::mix((seed, i)) / 5 * 5 + i as u64 % 5, &told, &unfolded);
            self.tally.models += 1;
            self.tally.without_a_call += !m.holds_all_calls() as u64;
            holds_all_calls |= m.holds_all_calls();
            for t in (0..ar.len()).filter(|t| told[*t]) {
                let t = T(t as u32);
                if let Some(V::Int(v)) = m.value(t) {
                    let (lo, hi) = ar.range(t);
                    if *v < lo || *v > hi {
                        return Err(format!("{} is {v}, which is not in {lo}..={hi}{}", raw(ar, t), shown(&m, &[t])));
                    }
                }
            }
            for (how, r) in &made {
                match accepts(&mut m, how, *r, i < LOCAL_MODELS) {
                    Some(true) => self.tally.built[0] += 1,
                    None => self.tally.built[1] += 1,
                    Some(false) => return Err(format!("{} is no {}{}", raw(ar, *r), named(ar, how), shown(&m, &parts(how, *r)))),
                }
            }
            for c in &claims {
                match c {
                    Claim::Clause(name, c) => {
                        let vals: Vec<Option<bool>> = c.iter().map(|t| m.holds(*t)).collect();
                        let held = vals.iter().filter(|v| **v == Some(true)).count();
                        if held == 0 && name == "SortedNeg" && longer_than_tried(&mut m, c[0]) {
                            continue;
                        }
                        self.tally.clauses[vals.contains(&None) as usize] += 1;
                        if held == 0 && !vals.contains(&None) {
                            let c: Vec<String> = c.iter().map(|t| raw(ar, *t)).collect();
                            return Err(format!("{name} is wrong: none of {} holds{}", c.join(", "), shown(&m, &match_terms(&claims, name))));
                        }
                        if held == 1 && !vals.contains(&None) {
                            let i = vals.iter().position(|v| *v == Some(true)).unwrap();
                            *self.tally.needed.entry((name.clone(), i)).or_default() += 1;
                        }
                    }
                    Claim::Instance(f, args, got) => {
                        let vals: Option<Vec<V>> = args.iter().map(|a| m.value(*a).cloned()).collect();
                        let Some(vals) = vals else { continue };
                        let want = m.afresh(ar.arg(*f, 0), &mut Local::bound(ar.forall_shape(*f).0, vals));
                        let got_value = m.value(*got).cloned();
                        if let (Some(a), Some(b)) = (&want, &got_value)
                            && a.same(b) == Some(false)
                        {
                            return Err(format!("{} is no instance of {}{}", raw(ar, *got), raw(ar, *f), shown(&m, &[*got])));
                        }
                    }
                }
            }
        }
        if !holds_all_calls {
            let said: Vec<String> = unfolded.iter().map(|u| format!("{} is {}", raw(ar, u.app), raw(ar, u.is))).collect();
            return Err(format!("no model holds what calls were unfolded to: {}", said.join("; ")));
        }
        Ok(())
    }
}

fn says_the_same(ar: &Arena, how: &Made, r: T) -> bool {
    let nd = ar.node(r);
    let sum = |t: T, l: &Lin| ar.op(t) == Op::Lin && ar.lin_const(t) == l.k && l.v.iter().map(|x| x.0).eq(ar.args(t).iter().copied()) && l.v.iter().map(|x| x.1).eq(ar.lin_coefs(t).iter().copied());
    match how {
        Made::Of(op, k, payload, a) => nd.op == *op && (nd.k == *k || *op == Op::Ite) && nd.payload == *payload && ar.args(r) == a,
        Made::Lin(l) => sum(r, l),
        Made::Below(l) => nd.op == Op::Le && sum(ar.arg(r, 0), l),
        Made::Again(t, a) => {
            let of = ar.node(*t);
            let said = || if of.op == Op::Lin { ar.lin_const(*t) == ar.lin_const(r) && ar.lin_coefs(*t) == ar.lin_coefs(r) } else { of.payload == nd.payload };
            of.op == nd.op && of.k == nd.k && ar.args(r) == a && said()
        }
        _ => false,
    }
}

fn told(ar: &Arena, made: &[(Made, T)], claims: &[Claim], unfolded: &[Unfolded], mut open: Vec<T>) -> Vec<bool> {
    let mut told = vec![false; ar.len()];
    made.iter().for_each(|(how, r)| open.extend(parts(how, *r)));
    for c in claims {
        match c {
            Claim::Clause(_, c) => open.extend(c),
            Claim::Instance(f, args, got) => open.extend(args.iter().chain([f, got])),
        }
    }
    unfolded.iter().for_each(|u| open.extend(u.unless.iter().chain([&u.app, &u.is])));
    while let Some(t) = open.pop() {
        if !std::mem::replace(&mut told[t.0 as usize], true) {
            open.extend(ar.args(t));
        }
    }
    told
}

fn longer_than_tried(m: &mut Model, sorted: T) -> bool {
    if m.ar.op(sorted) != Op::Sorted {
        return false;
    }
    let tried: FxHashSet<i128> = m.tuples(&[K::MATH]).filter_map(|t| t[0].int()).collect();
    let steps = m.value(m.ar.arg(sorted, 0)).and_then(|s| Some(s.seq()?.len() - 1));
    steps.is_some_and(|n| (0..n).any(|i| !tried.contains(&i)))
}

fn returns(ar: &Arena, app: T, fact: T) -> Option<Unfolded> {
    let parts = if ar.op(fact) == Op::And { ar.args(fact) } else { return None };
    let call = |t: T| ar.op(t) == Op::App && t != app;
    parts.iter().find_map(|&t| match ar.args(t) {
        &[a, b] if ar.op(t) == Op::Iff => [(a, b), (b, a)].into_iter().find(|x| call(x.0)).map(|(app, is)| Unfolded { app, is, unless: vec![] }),
        _ => call(t).then_some(Unfolded { app: t, is: Arena::TRUE, unless: vec![] }),
    })
}
fn settled(ar: &Arena, app: T, fact: T) -> Option<Unfolded> {
    let parts = if ar.op(fact) == Op::And { ar.args(fact) } else { &[fact] };
    let is = if parts.contains(&app) {
        Arena::TRUE
    } else if parts.iter().any(|t| ar.op(*t) == Op::Not && ar.arg(*t, 0) == app) {
        Arena::FALSE
    } else {
        return None;
    };
    Some(Unfolded { app, is, unless: vec![] })
}
fn result_of(ar: &mut Arena, app: T, fact: T, unless: &[T]) -> Option<Unfolded> {
    let a = ar.args(fact).to_vec();
    let is = match ar.op(fact) {
        Op::And => return a.iter().find_map(|t| result_of(ar, app, *t, unless)),
        Op::Or => return (0..a.len()).find_map(|i| result_of(ar, app, a[i], &[unless, &a[..i], &a[i + 1..]].concat())),
        Op::Eq | Op::Iff if a.contains(&app) => a[(a[0] == app) as usize],
        Op::Eq if ar.sort(app) == Sort::Int => {
            let rest = ar.lin(a[0]).add_scaled(-1, &ar.lin(a[1]))?;
            let by = rest.v.iter().find(|x| x.0 == app).filter(|x| x.1.abs() == 1)?.1;
            let rest = Lin::konst(0).add_scaled(-by, &rest)?.add_scaled(1, &ar.lin(app))?;
            ar.mk_lin(&rest)
        }
        _ => return None,
    };
    Some(Unfolded { app, is, unless: unless.to_vec() })
}

fn match_terms(claims: &[Claim], name: &str) -> Vec<T> {
    claims.iter().find_map(|c| if let Claim::Clause(n, c) = c { (n == name).then(|| c.clone()) } else { None }).unwrap_or_default()
}

fn parts(how: &Made, r: T) -> Vec<T> {
    let mut out = match how {
        Made::Of(.., a) => a.clone(),
        Made::Lin(l) | Made::Below(l) => l.v.iter().map(|x| x.0).collect(),
        Made::Sum(a, _, b) | Made::Le(a, b) | Made::SelValid(a, b) => vec![*a, *b],
        Made::LenValid(s) => vec![*s],
        Made::ForAll(v, b) => [&v[..], &[*b]].concat(),
        Made::Again(t, a) | Made::Instance(t, a) => [&a[..], &[*t]].concat(),
        Made::Swap(t, map) => map.iter().flat_map(|m| [m.0, m.1]).chain([*t]).collect(),
    };
    out.push(r);
    out
}

fn named(ar: &Arena, how: &Made) -> String {
    let show = |v: &[T]| v.iter().map(|t| raw(ar, *t)).collect::<Vec<_>>().join(", ");
    let what = match how {
        Made::Of(op, _, payload, a) => return format!("{op:?}:{payload:x}({})", show(a)),
        Made::Lin(l) => return format!("{l:?}"),
        Made::Below(l) => return format!("{l:?} <= 0"),
        Made::Sum(a, c, b) => return format!("{} + {c}*{}", raw(ar, *a), raw(ar, *b)),
        Made::Le(..) => "<=",
        Made::LenValid(_) => "length",
        Made::SelValid(..) => "element",
        Made::ForAll(..) => "forall",
        Made::Again(t, a) => return format!("{} with {}", raw(ar, *t), show(a)),
        Made::Instance(t, a) => return format!("{} for {}", raw(ar, *t), show(a)),
        Made::Swap(t, map) => {
            let map: Vec<String> = map.iter().map(|m| format!("{} := {}", raw(ar, m.0), raw(ar, m.1))).collect();
            return format!("{} where {}", raw(ar, *t), map.join(", "));
        }
    };
    format!("{what}({})", show(&parts(how, Arena::TRUE)))
}

fn shown(m: &Model, ts: &[T]) -> String {
    let ar = m.ar;
    let (mut stack, mut seen, mut out) = (ts.to_vec(), FxHashSet::default(), String::new());
    while let Some(t) = stack.pop() {
        if seen.len() < 60 && seen.insert(t) {
            stack.extend(ar.args(t));
            if ar.as_int(t).is_none() {
                out += &format!("\n    {} = {:?}", raw(ar, t), m.value(t));
            }
        }
    }
    out
}

fn accepts(m: &mut Model, how: &Made, r: T, local: bool) -> Option<bool> {
    let int = |m: &Model, t: T| m.value(t)?.int();
    let want = match how {
        Made::Of(op, k, payload, a) => {
            let k = if *op == Op::Upd { m.ar.node(r).k } else { *k };
            m.values(a, |vals| m.apply(*op, k, *payload, vals))
        }
        Made::Lin(l) | Made::Below(l) => {
            let (terms, coefs): (Vec<T>, Vec<i128>) = l.v.iter().copied().unzip();
            let sum = m.values(&terms, |vals| m.sum(l.k, &coefs, vals))?;
            Some(if matches!(how, Made::Lin(_)) { sum } else { V::Bool(sum.int()? <= 0) })
        }
        Made::Sum(a, c, b) => Some(V::Int(int(m, *a)?.checked_add(c.checked_mul(int(m, *b)?)?)?)),
        Made::Le(a, b) => Some(V::Bool(int(m, *a)? <= int(m, *b)?)),
        Made::LenValid(s) => {
            if !sound(m, *s)? {
                return None;
            }
            m.apply(Op::Len, K::LEN, 0, &[m.value(*s)])
        }
        Made::SelValid(s, i) => {
            let at = int(m, *i)?;
            if !sound(m, *s)? || at < 0 || at >= m.value(*s)?.seq()?.len() {
                return None;
            }
            m.apply(Op::Sel, m.ar.elem_kind(*s), 0, &[m.value(*s), m.value(*i)])
        }
        Made::Again(t, a) => {
            if *t == r {
                return None;
            }
            let nd = m.ar.node(*t);
            match nd.op {
                Op::Lin => m.values(a, |vals| m.sum(m.ar.lin_const(*t), m.ar.lin_coefs(*t), vals)),
                Op::Forall | Op::Choice | Op::Wit => return None,
                _ => m.values(a, |vals| m.apply(nd.op, nd.k, nd.payload, vals)),
            }
        }
        Made::Instance(f, a) => {
            let vals: Vec<V> = a.iter().map(|t| m.value(*t).cloned()).collect::<Option<_>>()?;
            local.then(|| m.afresh(m.ar.arg(*f, 0), &mut Local::bound(m.ar.forall_shape(*f).0, vals)))?
        }
        Made::Swap(t, map) => {
            if !local || *t == r {
                return None;
            }
            let given: Option<Vec<(T, V)>> = map.iter().map(|(from, to)| Some((*from, m.value(*to)?.clone()))).collect();
            let given = given?;
            if map.iter().any(|(from, _)| !matches!(m.ar.op(*from), Op::Sym | Op::BVar)) {
                for (from, v) in &given {
                    if m.value(*from)?.same(v) != Some(true) {
                        return None;
                    }
                }
                m.value(*t).cloned()
            } else {
                let mut given = m.given(given);
                m.afresh(*t, &mut given)
            }
        }
        Made::ForAll(vars, body) => {
            if !local || vars.len() > 3 {
                return None;
            }
            let kinds: Vec<K> = vars.iter().map(|v| m.ar.node(*v).k).collect();
            let mut truth = true;
            for t in m.tuples(&kinds) {
                let fits = |(v, x): (&T, &V)| m.ar.sort(*v) != Sort::Int || (m.ar.range(*v).0..=m.ar.range(*v).1).contains(&x.int().unwrap());
                if vars.iter().zip(&t).all(fits) {
                    let mut given = m.given(vars.iter().copied().zip(t));
                    truth &= m.afresh(*body, &mut given)?.truth()?;
                }
            }
            Some(V::Bool(truth))
        }
    };
    want?.same(m.value(r)?)
}

fn sound(m: &Model, s: T) -> Option<bool> {
    let ar = m.ar;
    let int = |i: usize| m.value(ar.arg(s, i))?.int();
    Some(match ar.op(s) {
        Op::Sub => {
            let (lo, hi) = (int(1)?, int(2)?);
            sound(m, ar.arg(s, 0))? && 0 <= lo && lo <= hi && hi <= m.value(ar.arg(s, 0))?.seq()?.len()
        }
        Op::Rep => (0..=value::longest()).contains(&int(1)?),
        Op::Store => sound(m, ar.arg(s, 0))? && (0..m.value(ar.arg(s, 0))?.seq()?.len()).contains(&int(1)?),
        Op::Cat => sound(m, ar.arg(s, 0))? && sound(m, ar.arg(s, 1))?,
        _ => true,
    })
}
