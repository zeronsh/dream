use super::fuzz::Rand;
use super::program::load;
use crate::{Options, prove_all};
use dream_thir::DefKind;
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
enum V {
    Int(i128),
    Bool(bool),
    Seq(Vec<i128>),
}

#[derive(Clone, Debug)]
enum E {
    Int(i128),
    Var(usize),
    Bound,
    Len(Box<E>),
    At(Box<E>, Box<E>),
    Cut(Box<E>, Box<E>, Box<E>),
    Math(&'static str, Box<E>, Box<E>),
    Test(&'static str, Box<E>, Box<E>),
    If(Box<E>, Box<E>, Box<E>),
    Each(&'static str, Box<E>, Box<E>, Box<E>),
    Call(usize, Vec<E>),
}

struct Function {
    seqs: usize,
    ints: usize,
    body: E,
}

struct Machine<'a> {
    ty: &'static str,
    range: (i128, i128),
    functions: &'a [Function],
    fuel: u32,
}

const LARGE: i128 = 1 << 90;

impl Machine<'_> {
    fn int(&mut self, e: &E, env: &[V], bound: i128) -> Option<i128> {
        let V::Int(n) = self.eval(e, env, bound)? else { panic!() };
        (n.abs() < LARGE).then_some(n)
    }
    fn holds(&mut self, e: &E, env: &[V], bound: i128) -> Option<bool> {
        let V::Bool(b) = self.eval(e, env, bound)? else { panic!() };
        Some(b)
    }
    fn seq(&mut self, e: &E, env: &[V], bound: i128) -> Option<Vec<i128>> {
        let V::Seq(s) = self.eval(e, env, bound)? else { panic!() };
        Some(s)
    }
    fn eval(&mut self, e: &E, env: &[V], bound: i128) -> Option<V> {
        self.fuel = self.fuel.checked_sub(1)?;
        Some(match e {
            E::Int(n) => V::Int(*n),
            E::Var(i) => env[*i].clone(),
            E::Bound => V::Int(bound),
            E::Len(s) => V::Int(self.seq(s, env, bound)?.len() as i128),
            E::At(s, i) => {
                let (s, i) = (self.seq(s, env, bound)?, self.int(i, env, bound)?);
                V::Int(*s.get(usize::try_from(i).ok()?)?)
            }
            E::Cut(s, lo, hi) => {
                let (s, lo, hi) = (self.seq(s, env, bound)?, self.int(lo, env, bound)?, self.int(hi, env, bound)?);
                V::Seq(s.get(usize::try_from(lo).ok()?..usize::try_from(hi).ok()?)?.to_vec())
            }
            E::Math(op, a, b) => {
                let (a, b) = (self.int(a, env, bound)?, self.int(b, env, bound)?);
                V::Int(match *op {
                    "+" => a + b,
                    "-" => a - b,
                    _ => a.checked_mul(b)?,
                })
            }
            E::Test("implies", a, b) => V::Bool(!self.holds(a, env, bound)? || self.holds(b, env, bound)?),
            E::Test("&&", a, b) => V::Bool(self.holds(a, env, bound)? && self.holds(b, env, bound)?),
            E::Test("||", a, b) => V::Bool(self.holds(a, env, bound)? || self.holds(b, env, bound)?),
            E::Test(op, a, b) => {
                let (a, b) = (self.int(a, env, bound)?, self.int(b, env, bound)?);
                V::Bool(match *op {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    _ => a <= b,
                })
            }
            E::If(c, a, b) => {
                let c = self.holds(c, env, bound)?;
                self.eval(if c { a } else { b }, env, bound)?
            }
            E::Each(kind, lo, hi, p) => {
                let (lo, hi) = (self.int(lo, env, bound)?, self.int(hi, env, bound)?);
                let all = *kind == "forall";
                let mut result = all;
                for i in lo..hi {
                    if self.holds(p, env, i)? != all {
                        result = !all;
                    }
                }
                V::Bool(result)
            }
            E::Call(f, args) => {
                let mut given = vec![];
                for a in args {
                    let v = self.eval(a, env, bound)?;
                    if let V::Int(n) = v
                        && !(self.range.0..=self.range.1).contains(&n)
                    {
                        return None;
                    }
                    given.push(v);
                }
                let functions = self.functions;
                self.eval(&functions[*f].body, &given, 0)?
            }
        })
    }
}

struct Gen {
    r: Rand,
    functions: Vec<Function>,
}

fn bx(e: E) -> Box<E> {
    Box::new(e)
}

struct Names {
    seqs: usize,
    ints: usize,
    bound: bool,
}

impl Gen {
    fn one_of<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.r.below(v.len() as u64) as usize]
    }
    fn seq(&mut self, n: &Names) -> E {
        let s = E::Var(self.r.below(n.seqs as u64) as usize);
        let len = || E::Len(bx(s.clone()));
        let less = |k: i128| E::Math("-", bx(len()), bx(E::Int(k)));
        match self.r.below(5) {
            0 => E::Cut(bx(s.clone()), bx(E::Int(0)), bx(less(1))),
            1 => E::Cut(bx(s.clone()), bx(E::Int(1)), bx(len())),
            _ => s,
        }
    }
    fn int(&mut self, n: &Names, depth: u32, calls: bool) -> E {
        if depth > 0 {
            match self.r.below(if calls { 9 } else { 4 }) {
                0 | 1 => {
                    let op = self.one_of(&["+", "-", "+", "*"]);
                    return E::Math(op, bx(self.int(n, depth - 1, calls)), bx(self.int(n, depth - 1, calls)));
                }
                2 if n.seqs > 0 => {
                    let s = self.seq(n);
                    return if self.r.below(2) == 0 { E::Len(bx(s)) } else { E::At(bx(s), bx(self.int(n, 0, false))) };
                }
                4.. => {
                    let f = self.r.below(self.functions.len() as u64) as usize;
                    let (seqs, ints) = (self.functions[f].seqs, self.functions[f].ints);
                    if seqs == 0 || n.seqs > 0 {
                        let mut args: Vec<E> = (0..seqs).map(|_| self.seq(n)).collect();
                        args.extend((0..ints).map(|_| self.int(n, depth - 1, false)));
                        return E::Call(f, args);
                    }
                }
                _ => {}
            }
        }
        let k = self.r.below((n.ints + n.bound as usize + 1) as u64) as usize;
        match k {
            0 => E::Int(self.r.below(4) as i128),
            k if k <= n.ints => E::Var(n.seqs + k - 1),
            _ => E::Bound,
        }
    }
    fn test(&mut self, n: &Names, depth: u32, calls: bool) -> E {
        let op = self.one_of(&["==", "==", "<", "<=", "!="]);
        E::Test(op, bx(self.int(n, depth, calls)), bx(self.int(n, depth, calls)))
    }
    fn function(&mut self, seqs: bool) -> Function {
        let me = self.functions.len();
        if seqs && self.r.below(2) == 0 {
            let xs = || bx(E::Var(0));
            let len = || bx(E::Len(xs()));
            let last = || bx(E::Math("-", len(), bx(E::Int(1))));
            let (rest, at) = if self.r.below(2) == 0 { (E::Cut(xs(), bx(E::Int(0)), last()), E::At(xs(), last())) } else { (E::Cut(xs(), bx(E::Int(1)), len()), E::At(xs(), bx(E::Int(0)))) };
            let empty = E::Int(self.r.below(3) as i128);
            let again = E::Call(me, vec![rest, E::Var(1)]);
            let some = match self.r.below(4) {
                0 => E::Math("+", bx(again), bx(at)),
                1 => E::Math("+", bx(again), bx(E::If(bx(E::Test("==", bx(at), bx(E::Var(1)))), bx(E::Int(1)), bx(E::Int(0))))),
                2 => E::Math("+", bx(again), bx(E::Var(1))),
                _ => E::If(bx(E::Test("==", bx(at), bx(E::Var(1)))), len(), bx(again)),
            };
            return Function { seqs: 1, ints: 1, body: E::If(bx(E::Test("==", len(), bx(E::Int(0)))), bx(empty), bx(some)) };
        }
        let n = Names { seqs: 0, ints: 2, bound: false };
        let step = 1 + self.r.below(2) as i128;
        let first = self.r.below(3) as i128 + step - 1;
        let base = self.int(&n, 1, false);
        let other = if self.r.below(3) == 0 { self.int(&n, 1, false) } else { E::Var(0) };
        let again = E::Call(me, vec![other, E::Math("-", bx(E::Var(1)), bx(E::Int(step)))]);
        let with = self.int(&n, 1, false);
        let op = self.one_of(&["+", "+", "*", "-"]);
        let next = if self.r.below(4) == 0 { again } else { E::Math(op, bx(with), bx(again)) };
        Function { seqs: 0, ints: 2, body: E::If(bx(E::Test("<=", bx(E::Var(1)), bx(E::Int(first)))), bx(base), bx(next)) }
    }
    fn law(&mut self, n: &Names) -> E {
        let mut p = self.test(n, 2, true);
        if n.seqs > 0 && self.r.below(3) == 0 {
            let inner = Names { bound: true, ..*n };
            let calls = self.r.below(2) == 0;
            let hi = if self.r.below(2) == 0 { E::Len(bx(self.seq(n))) } else { self.int(n, 0, false) };
            let lo = self.int(n, 0, false);
            let kind = self.one_of(&["forall", "forall", "exists"]);
            let q = E::Each(kind, bx(lo), bx(hi), bx(self.test(&inner, 1, calls)));
            p = if self.r.below(2) == 0 { q } else { E::Test("implies", bx(q), bx(p)) };
        }
        for _ in 0..self.r.below(3) {
            let v = E::Var(n.seqs + self.r.below(n.ints as u64) as usize);
            let limit = self.int(n, 0, false);
            let (a, b) = if self.r.below(4) == 0 { (limit, v) } else { (v, limit) };
            let op = self.one_of(&["<=", "<=", "==", "<"]);
            p = E::Test("implies", bx(E::Test(op, bx(a), bx(b))), bx(p));
        }
        p
    }
}

fn show(e: &E, m: &Machine, names: &[&str]) -> String {
    let s = |e: &E| show(e, m, names);
    match e {
        E::Int(n) => format!("{n}{}", m.ty),
        E::Var(i) => names[*i].into(),
        E::Bound => "i".into(),
        E::Len(a) => format!("{}.len", s(a)),
        E::At(a, i) => format!("{}[{}]", s(a), s(i)),
        E::Cut(a, lo, hi) => format!("{}[{}..{}]", s(a), s(lo), s(hi)),
        E::Math(op, a, b) | E::Test(op, a, b) => format!("({} {op} {})", s(a), s(b)),
        E::If(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", s(c), s(a), s(b)),
        E::Each(kind, lo, hi, p) => format!("({kind} i in {}..{}: {})", s(lo), s(hi), s(p)),
        E::Call(f, args) => format!("f{f}({})", args.iter().map(s).collect::<Vec<_>>().join(", ")),
    }
}

fn round(seed: u64, count: usize) -> (usize, usize) {
    let mut g = Gen { r: Rand(seed), functions: vec![] };
    let (ty, range) = g.one_of(&[("u8", (0, 255)), ("u32", (0, u32::MAX as i128)), ("i32", (i32::MIN as i128, i32::MAX as i128)), ("usize", (0, u64::MAX as i128)), ("usize", (0, u64::MAX as i128))]);
    let seqs = ty == "usize";
    for _ in 0..3 {
        let f = g.function(seqs);
        g.functions.push(f);
    }
    let n = Names { seqs: seqs as usize, ints: 2, bound: false };
    let laws: Vec<E> = (0..count).map(|_| g.law(&n)).collect();
    let mut m = Machine { ty, range, functions: &g.functions, fuel: 0 };
    let mut text = String::new();
    for (i, f) in g.functions.iter().enumerate() {
        let (params, names): (_, &[&str]) = if f.seqs > 0 { (format!("s: [{ty}], a: {ty}"), &["s", "a"]) } else { (format!("a: {ty}, n: {ty}"), &["a", "n"]) };
        let _ = writeln!(text, "ghost fn f{i}({params}) -> {ty} {{ {} }}", show(&f.body, &m, names));
    }
    let names: &[&str] = if seqs { &["s", "a", "n"] } else { &["a", "n"] };
    let params = if seqs { format!("s: [{ty}], a: {ty}, n: {ty}") } else { format!("a: {ty}, n: {ty}") };
    for (i, l) in laws.iter().enumerate() {
        let _ = writeln!(text, "law l{i} {{\n    any {params}\n    {}\n}}", show(l, &m, names));
    }
    text += "fn main() {}\n";
    let (mut p, sm, diags) = load("laws", &text, false);
    assert!(diags.is_empty(), "seed {seed}: {}\n{text}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    prove_all(&mut p, Options::default(), None);
    let mut points = vec![];
    let ints = |least: i128| [0, 1, 2, 3, 5, 7, -1, -2, -5, range.0, range.1].into_iter().filter(move |x| *x >= least && *x <= range.1);
    let lists: Vec<Vec<i128>> = vec![vec![], vec![0], vec![1], vec![2], vec![0, 0], vec![1, 0], vec![0, 1], vec![2, 1, 0], vec![1, 1, 1], vec![0, 3, 0, 1]];
    for a in ints(range.0) {
        for n in ints(range.0) {
            if seqs {
                points.extend(lists.iter().map(|s| vec![V::Seq(s.clone()), V::Int(a), V::Int(n)]));
            } else {
                points.push(vec![V::Int(a), V::Int(n)]);
            }
        }
    }
    let (mut proven, mut wrong) = (0, 0);
    for (i, l) in laws.iter().enumerate() {
        let name = format!("l{i}");
        let def = p.defs.iter_enumerated().find(|(_, d)| d.kind == DefKind::Law && d.name.as_str() == name).unwrap().0;
        let holds = p.laws.get(&def).is_some_and(|l| l.proven);
        proven += holds as usize;
        let against = points.iter().find(|at| {
            m.fuel = 4000;
            m.holds(l, at, 0) == Some(false)
        });
        wrong += against.is_some() as usize;
        assert!(!holds || against.is_none(), "seed {seed}: `{}` is taken for proven and is false at {:?}\n{text}", show(l, &m, names), against.unwrap());
    }
    (proven, wrong)
}

#[test]
fn no_false_law_is_proven() {
    let number = |name: &str, or: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(or);
    let (rounds, start) = (number("PROVE_FUZZ", 320) / 16, number("PROVE_SEED", 0));
    let r = dream_base::par::par_map(rounds as usize, 1, |i| round(start + i as u64, 16));
    let (proven, wrong) = r.iter().fold((0, 0), |n, x| (n.0 + x.0, n.1 + x.1));
    eprintln!("{} laws: {proven} proven, {wrong} false", rounds * 16);
    assert!(proven as u64 > rounds);
}
