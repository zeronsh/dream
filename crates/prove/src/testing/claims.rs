use super::fuzz::Rand;
use super::program::{load, prove_only_the_program};
use crate::Options;
use crate::term::int_bounds;
use dream_thir::IntTy::{self, *};
use dream_thir::{ExprKind, Program, StmtKind, TyKind, fact};
use std::collections::{BTreeMap, HashMap};

const INTS: [IntTy; 10] = [I8, I16, I32, I64, Isize, U8, U16, U32, U64, Usize];
const TURNS: usize = 300;
type Kind = Option<IntTy>;
type Env = Vec<i128>;

#[derive(Clone)]
enum E {
    Num(i128, IntTy),
    Var(usize),
    Op(&'static str, IntTy, Vec<E>),
    Cast(Box<E>, IntTy),
    At(Vec<i128>, IntTy, Box<E>),
    Call(usize, Vec<E>),
}
enum S {
    Let(usize, bool, E),
    Set(usize, E),
    If(E, Vec<S>, Vec<S>),
    Match(usize, Vec<(String, i128, i128, Vec<S>)>, Vec<S>),
    Loop(usize, Option<(i128, bool)>, E, usize, Vec<S>),
    Claim(usize),
    Leave(E),
}
#[derive(Default)]
struct Function {
    kinds: Vec<Kind>,
    params: usize,
    asks: Vec<E>,
    gives: Vec<E>,
    claims: BTreeMap<usize, E>,
    body: Vec<S>,
    result: Kind,
}
enum Stop {
    Quiet,
    Breaks(u8),
    Left(i128),
}

fn wrap(t: IntTy, v: i128) -> i128 {
    let v = v & ((1 << t.bits()) - 1);
    if v > int_bounds(t).1 { v - (1 << t.bits()) } else { v }
}
fn is_in(t: IntTy, v: i128) -> bool {
    (int_bounds(t).0..=int_bounds(t).1).contains(&v)
}
fn key(e: &E) -> usize {
    e as *const E as usize
}
fn op<const N: usize>(op: &'static str, t: IntTy, args: [E; N]) -> E {
    E::Op(op, t, args.into())
}
fn cast(e: E, t: IntTy) -> E {
    E::Cast(Box::new(e), t)
}

fn chosen(bits: i128, mask: i128) -> impl Iterator<Item = i128> {
    (0..bits).filter(move |at| mask >> at & 1 == 1)
}
fn apply(op: &str, t: IntTy, args: &[i128], whole: bool) -> Result<i128, Stop> {
    let (a, b, (lo, hi), bits) = (args[0], args.get(1).copied().unwrap_or(0), int_bounds(t), t.bits() as i128);
    let exact = |v: Option<i128>| match v {
        Some(v) if is_in(t, v) || whole && v.abs() < 1 << 124 => Ok(v),
        _ => Err(Stop::Breaks(fact::NO_OVERFLOW)),
    };
    let set = a as u128 & ((1 << bits) - 1);
    Ok(match op {
        "+" => exact(a.checked_add(b))?,
        "-" => exact(a.checked_sub(b))?,
        "*" => exact(a.checked_mul(b))?,
        "neg" => exact(Some(-a))?,
        "+%" => wrap(t, a.wrapping_add(b)),
        "-%" => wrap(t, a.wrapping_sub(b)),
        "*%" => wrap(t, a.wrapping_mul(b)),
        "+|" => (a + b).clamp(lo, hi),
        "-|" => (a - b).clamp(lo, hi),
        "/" | "%" if b == 0 => return Err(Stop::Breaks(fact::NONZERO)),
        "/" | "%" if !whole && b == -1 && a == lo => return Err(Stop::Breaks(fact::NO_OVERFLOW)),
        "/" => a / b,
        "%" => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "overflowing_add.0" => wrap(t, a.wrapping_add(b)),
        "overflowing_sub.1" => !is_in(t, a - b) as i128,
        "overflowing_mul.0" => wrap(t, a.wrapping_mul(b)),
        "overflowing_mul.1" => !a.checked_mul(b).is_some_and(|v| is_in(t, v)) as i128,
        "carrying_add.0" => wrap(t, a.wrapping_add(b + 1)),
        "carrying_add.1" => !is_in(t, a + b + 1) as i128,
        "borrowing_sub.1" => !is_in(t, a - b - 1) as i128,
        "~" => if t.signed() { -1 - a } else { hi - a },
        "<<" | ">>" if !(0..bits).contains(&b) => return Err(Stop::Breaks(fact::SHIFT_OK)),
        "<<" | "<<%" => wrap(t, (a & u64::MAX as i128) << (b & (bits - 1))),
        ">>" | ">>%" => a >> (b & (bits - 1)),
        "<" => (a < b) as i128,
        "<=" => (a <= b) as i128,
        ">" => (a > b) as i128,
        ">=" => (a >= b) as i128,
        "==" => (a == b) as i128,
        "!=" => (a != b) as i128,
        "!" => 1 - a,
        _ if !is_in(t, a) || !is_in(t, b) => return Err(Stop::Quiet),
        "min" => a.min(b),
        "max" => a.max(b),
        "signum" => a.signum(),
        "count_ones" => set.count_ones() as i128,
        "leading_zeros" => set.leading_zeros() as i128 - 128 + bits,
        "trailing_zeros" => set.trailing_zeros().min(t.bits()) as i128,
        "extract_bits" => wrap(t, chosen(bits, b).enumerate().map(|(to, from)| (a >> from & 1) << to).sum()),
        "deposit_bits" => wrap(t, chosen(bits, b).enumerate().map(|(from, to)| (a >> from & 1) << to).sum()),
        "magnitude" => a.abs(),
        "abs_diff" => (a - b).abs(),
        "saturating_mul" => a.checked_mul(b).unwrap_or(hi).clamp(lo, hi),
        "abs" if a > lo || !t.signed() => a.abs(),
        "rem_euclid" if b != 0 && (b != -1 || a != lo) => a.rem_euclid(b),
        "div_euclid" if b != 0 && (b != -1 || a != lo) => a.div_euclid(b),
        _ => return Err(Stop::Quiet),
    })
}

struct Run<'a> {
    all: &'a [Function],
    broken: &'a mut HashMap<usize, u8>,
    seen: Option<&'a mut BTreeMap<usize, Vec<Env>>>,
    fuel: usize,
    whole: bool,
}
impl Run<'_> {
    fn note(&mut self, e: &E, bits: u8) {
        if !self.whole {
            *self.broken.entry(key(e)).or_default() |= bits;
        }
    }
    fn e(&mut self, e: &E, env: &mut Env) -> Result<i128, Stop> {
        let done = match e {
            E::Num(v, _) => return Ok(*v),
            E::Var(v) => return Ok(env[*v]),
            E::Op(op @ ("&&" | "||" | "implies" | "if"), _, a) => {
                let c = self.e(&a[0], env)? != 0;
                return match *op {
                    "if" => self.e(&a[2 - c as usize], env),
                    "||" if c => Ok(1),
                    "&&" | "implies" if !c => Ok((*op == "implies") as i128),
                    _ => self.e(&a[1], env),
                };
            }
            E::Op(op, t, a) => {
                let a: Env = a.iter().map(|x| self.e(x, env)).collect::<Result<_, _>>()?;
                apply(op, *t, &a, self.whole)
            }
            E::Cast(a, t) => {
                let v = self.e(a, env)?;
                self.note(e, if is_in(*t, v) { 0 } else { fact::CAST_EXACT });
                Ok(wrap(*t, v))
            }
            E::At(xs, _, i) => {
                let i = self.e(i, env)?;
                usize::try_from(i).ok().and_then(|i| xs.get(i).copied()).ok_or(Stop::Breaks(fact::IN_BOUNDS))
            }
            E::Call(g, args) => {
                let mut inner = vec![0; self.all[*g].kinds.len()];
                for (slot, a) in inner.iter_mut().zip(args) {
                    *slot = self.e(a, env)?;
                }
                match self.asked(*g, &mut inner) {
                    true => self.function(*g, inner),
                    false => Err(Stop::Breaks(fact::REQUIREMENTS_MET)),
                }
            }
        };
        self.note(e, fact::UNREACHABLE);
        done.map_err(|stop| {
            if let Stop::Breaks(bit) = stop {
                self.note(e, bit);
            }
            Stop::Quiet
        })
    }
    fn holds(&mut self, e: &E, env: &mut Env) -> Result<(), Stop> {
        self.note(e, fact::UNREACHABLE);
        let was = std::mem::replace(&mut self.whole, true);
        let r = self.e(e, env);
        self.whole = was;
        if r? == 0 {
            self.note(e, fact::HOLDS);
            return Err(Stop::Quiet);
        }
        Ok(())
    }
    fn asked(&mut self, f: usize, env: &mut Env) -> bool {
        let was = std::mem::replace(&mut self.whole, true);
        let ok = self.all[f].asks.iter().all(|a| self.e(a, env).is_ok_and(|v| v != 0));
        self.whole = was;
        ok
    }
    fn claim(&mut self, f: usize, i: usize, env: &mut Env) -> Result<(), Stop> {
        if let Some(seen) = &mut self.seen
            && f + 1 == self.all.len()
        {
            let seen = seen.entry(i).or_default();
            if seen.len() < 60 {
                seen.push(env.clone());
            }
        }
        self.all[f].claims.get(&i).map_or(Ok(()), |e| self.holds(e, env))
    }
    fn block(&mut self, f: usize, body: &[S], env: &mut Env) -> Result<(), Stop> {
        for s in body {
            match s {
                S::Let(v, _, e) | S::Set(v, e) => env[*v] = self.e(e, env)?,
                S::If(c, a, b) => {
                    let c = self.e(c, env)? != 0;
                    self.block(f, if c { a } else { b }, env)?;
                }
                S::Match(v, arms, rest) => self.block(f, arms.iter().find(|a| (a.1..=a.2).contains(&env[*v])).map_or(rest, |a| &a.3), env)?,
                S::Loop(v, None, c, claim, body) => loop {
                    self.claim(f, *claim, env)?;
                    if self.e(c, env)? == 0 {
                        break;
                    }
                    env[*v] += 1;
                    self.turn(f, body, env)?;
                },
                S::Loop(v, Some((lo, closed)), hi, claim, body) => {
                    let hi = self.e(hi, env)? + *closed as i128;
                    for i in *lo..hi {
                        env[*v] = i;
                        self.claim(f, *claim, env)?;
                        self.turn(f, body, env)?;
                    }
                    env[*v] = hi.max(*lo);
                    let was = std::mem::replace(&mut self.whole, true);
                    let after = self.claim(f, *claim, env);
                    self.whole = was;
                    after?;
                }
                S::Claim(i) => self.claim(f, *i, env)?,
                S::Leave(e) => return Err(Stop::Left(self.e(e, env)?)),
            }
        }
        Ok(())
    }
    fn turn(&mut self, f: usize, body: &[S], env: &mut Env) -> Result<(), Stop> {
        self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Quiet)?;
        self.block(f, body, env)
    }
    fn function(&mut self, f: usize, mut env: Env) -> Result<i128, Stop> {
        let x = &self.all[f];
        let Err(Stop::Left(value)) = self.block(f, &x.body, &mut env) else { return Err(Stop::Quiet) };
        *env.last_mut().unwrap() = value;
        self.claim(f, usize::MAX, &mut env)?;
        x.gives.iter().try_for_each(|g| self.holds(g, &mut env))?;
        Ok(value)
    }
}

fn name_of(k: Kind) -> String {
    k.map_or("bool".into(), |t| format!("{t:?}").to_lowercase())
}
fn number(v: i128, t: IntTy) -> String {
    let name = name_of(Some(t));
    if v < 0 && v == int_bounds(t).0 { format!("{name}.MIN") } else if v < 0 { format!("(-{}{name})", -v) } else { format!("{v}{name}") }
}

#[derive(Default)]
struct Text {
    out: String,
    line: usize,
    marks: BTreeMap<usize, (usize, u8)>,
    last: usize,
}
impl Text {
    fn put(&mut self, s: &str) {
        self.line += s.matches('\n').count();
        self.out += s;
    }
    fn all(&mut self, args: &[E], flat: bool) {
        for (i, a) in args.iter().enumerate() {
            self.put(if i > 0 { ", " } else { "" });
            self.e(a, flat);
        }
    }
    fn e(&mut self, e: &E, flat: bool) {
        match e {
            E::Num(v, t) => return self.put(&number(*v, *t)),
            E::Var(v) if flat && *v == self.last => return self.put("result"),
            E::Var(v) => return self.put(&format!("v{v}")),
            _ => self.put("("),
        }
        match e {
            E::Op("if", _, a) => {
                for (before, x) in ["if ", " { ", " } else { "].iter().zip(a) {
                    self.put(before);
                    self.e(x, flat);
                }
                self.put(" }");
            }
            E::Op(name @ ("neg" | "~" | "!"), _, a) => {
                self.put(if *name == "neg" { "-" } else { name });
                self.e(&a[0], flat);
            }
            E::Op(name, _, a) if *name != "implies" && name.as_bytes()[0].is_ascii_lowercase() => {
                let after = matches!(*name, "min" | "max") as usize;
                if after == 0 {
                    self.put("(");
                    self.e(&a[0], flat);
                    self.put(").");
                }
                let (name, part) = name.split_at(name.find('.').unwrap_or(name.len()));
                self.put(&format!("{name}("));
                self.all(&a[1 - after..], flat);
                self.put(if name.starts_with("carr") || name.starts_with("borr") { ", true)" } else { ")" });
                self.put(part);
            }
            E::Op(name, _, a) => {
                self.e(&a[0], flat);
                self.put(&format!(" {name} "));
                self.e(&a[1], flat);
            }
            E::Cast(a, t) => {
                self.e(a, flat);
                self.put(&format!(" as {}", name_of(Some(*t))));
            }
            E::At(xs, t, i) => {
                self.put(&format!("[{}][", xs.iter().map(|x| number(*x, *t)).collect::<Vec<_>>().join(", ")));
                self.e(i, flat);
                self.put("]");
            }
            E::Call(g, args) => {
                self.put(&format!("f{g}("));
                self.all(args, flat);
                self.put(")");
            }
            E::Num(..) | E::Var(_) => {}
        }
        if !flat {
            self.marks.insert(self.line, (key(e), if matches!(e, E::Call(..)) { fact::REQUIREMENTS_MET } else { 0 }));
        }
        self.put(if flat { ")" } else { "\n)" });
    }
    fn clause(&mut self, word: &str, e: Option<&E>, promised: u8) {
        if let Some(e) = e {
            self.put(word);
            self.e(e, true);
            self.marks.insert(self.line, (key(e), promised));
            self.put("\n");
        }
    }
    fn with(&mut self, before: &str, e: &E, after: &str) {
        self.put(before);
        self.e(e, false);
        self.put(after);
    }
    fn block(&mut self, f: &Function, body: &[S]) {
        for s in body {
            match s {
                S::Let(v, m, e) => self.with(&format!("{} v{v}: {} = ", if *m { "var" } else { "let" }, name_of(f.kinds[*v])), e, "\n"),
                S::Set(v, e) => {
                    let E::Op(name, _, a) = e else { unreachable!() };
                    self.with(&format!("v{v} {name}= "), &a[1], "");
                    self.marks.insert(self.line, (key(e), 0));
                    self.put("\n");
                }
                S::If(c, a, b) => {
                    self.with("if ", c, " {\n");
                    self.block(f, a);
                    self.put("} else {\n");
                    self.block(f, b);
                    self.put("}\n");
                }
                S::Match(v, arms, rest) => {
                    self.put(&format!("match v{v} {{\n"));
                    for (pattern, body) in arms.iter().map(|a| (a.0.as_str(), &a.3)).chain([("_", rest)]) {
                        self.put(&format!("{pattern} => {{\n"));
                        self.block(f, body);
                        self.put("}\n");
                    }
                    self.put("}\n");
                }
                S::Loop(v, how, e, claim, body) => {
                    match how {
                        None => self.with("while ", e, "\n"),
                        Some((lo, closed)) => self.with(&format!("for v{v} in {}..{}", number(*lo, f.kinds[*v].unwrap()), if *closed { "=" } else { "" }), e, "\n"),
                    }
                    self.clause("invariant ", f.claims.get(claim), fact::HOLDS);
                    self.put(&if how.is_none() { format!("{{ v{v} += 1\n") } else { "{\n".into() });
                    self.block(f, body);
                    self.put("}\n");
                }
                S::Claim(i) => self.clause("assert ", f.claims.get(i), 0),
                S::Leave(e) => self.with("return ", e, "\n"),
            }
        }
    }
    fn program(all: &[Function], in_hardware: bool) -> Text {
        let mut text = Text { line: 1, ..Text::default() };
        text.put(if in_hardware { "use std.intrinsics.{before_avx, on_x64}\n" } else { "" });
        for (i, f) in all.iter().enumerate() {
            text.last = f.kinds.len() - 1;
            let params: Vec<String> = (0..f.params).map(|v| format!("v{v}: {}", name_of(f.kinds[v]))).collect();
            text.put(&format!("fn f{i}({}) -> {}\n", params.join(", "), name_of(f.result)));
            text.put(if in_hardware { "requires on_x64() && !before_avx()\n" } else { "" });
            f.asks.iter().for_each(|a| text.clause("requires ", Some(a), 0));
            f.gives.iter().for_each(|a| text.clause("ensures ", Some(a), fact::HOLDS));
            text.put("{\n");
            text.block(f, &f.body);
            text.put("}\n");
        }
        text
    }
}

struct Gen<'a> {
    r: &'a mut Rand,
    kinds: Vec<Kind>,
    seen: Vec<usize>,
    vars: Vec<usize>,
    claims: Vec<(Vec<usize>, bool)>,
    before: &'a [Function],
    narrow: bool,
}
impl Gen<'_> {
    fn of<X: Clone>(&mut self, all: &[X]) -> X {
        all[self.r.below(all.len() as u64) as usize].clone()
    }
    fn chance(&mut self, of: u64) -> bool {
        self.r.below(of) == 0
    }
    fn ty(&mut self) -> IntTy {
        match self.r.below(5) {
            0 | 1 => U8,
            2 => I8,
            _ if self.narrow => self.of(&[I8, U8, I16, U16]),
            _ => self.of(&INTS),
        }
    }
    fn num(&mut self, t: IntTy) -> i128 {
        let ((lo, hi), power) = (int_bounds(t), 1 << self.r.below(t.bits() as u64));
        let near = self.r.below(3) as i128;
        let v = self.of(&[near, near, near + 3, near + 6, -near, power, power - 1, -power, hi - near, lo + near]);
        v.clamp(lo, hi)
    }
    fn new(&mut self, k: Kind) -> usize {
        self.kinds.push(k);
        self.seen.push(self.kinds.len() - 1);
        self.kinds.len() - 1
    }
    fn var(&mut self, wanted: impl Fn(Kind) -> bool) -> Option<usize> {
        let all: Vec<usize> = self.seen.iter().copied().filter(|v| wanted(self.kinds[*v])).collect();
        (!all.is_empty()).then(|| self.of(&all))
    }
    fn some_int(&mut self) -> Option<(IntTy, E)> {
        self.var(|k| k.is_some()).map(|v| (self.kinds[v].unwrap(), E::Var(v)))
    }
    fn leaf(&mut self, t: IntTy) -> E {
        match self.var(|k| k == Some(t)) {
            Some(v) if self.chance(6) => op("%", t, [E::Var(v), E::Num(self.r.below(14) as i128 + 2, t)]),
            Some(v) if !self.chance(5) => E::Var(v),
            _ => E::Num(self.num(t), t),
        }
    }
    fn beside(&mut self, a: &E, t: IntTy) -> E {
        match (a, self.leaf(t)) {
            (E::Var(x), E::Var(y)) if *x == y && !self.chance(6) => E::Num(self.num(t), t),
            (E::Num(..), E::Num(..)) => match self.some_int() {
                Some((from, v)) if from == t => v,
                Some((_, v)) => cast(v, t),
                None => E::Num(1, t),
            },
            (_, b) => b,
        }
    }
    fn count(&mut self, t: IntTy, d: usize) -> E {
        let edge = E::Num(t.bits() as i128 - self.r.below(2) as i128, U32);
        match (self.r.below(6), self.var(|k| k == Some(U32))) {
            (0, None) => edge,
            (0, Some(n)) => op("min", U32, [E::Var(n), edge]),
            (1..4, _) if d > 0 => self.int(U32, d - 1),
            _ => E::Num(self.r.below(8) as i128, U32),
        }
    }
    fn int(&mut self, t: IntTy, d: usize) -> E {
        if d == 0 {
            return self.leaf(t);
        }
        let a = self.int(t, d - 1);
        match self.r.below(18) {
            0..5 => {
                let name = self.of(&["+", "+", "-", "-", "*", "+%", "-%", "*%", "+|", "-|"]);
                let b = if self.chance(2) { self.beside(&a, t) } else { self.int(t, d - 1) };
                op(name, t, [a, b])
            }
            5 => {
                let k = E::Num(self.r.below(9) as i128 + 2, t);
                let sum = op("+", t, [op("*", t, [k.clone(), self.leaf(t)]), self.leaf(t)]);
                op(self.of(&["/", "%"]), t, [sum, k])
            }
            6 => {
                let b = self.beside(&a, t);
                op(self.of(&["/", "%"]), t, [a, b])
            }
            7 | 8 => {
                let b = self.int(t, d - 1);
                op(self.of(&["&", "|", "^"]), t, [a, b])
            }
            9 | 10 => {
                let n = self.count(t, d - 1);
                op(self.of(&["<<", ">>", "<<%", ">>%"]), t, [a, n])
            }
            11 => op(if t.signed() { "neg" } else { "~" }, t, [a]),
            12 | 13 => match self.some_int() {
                Some((from, _)) if from != t => cast(self.int(from, d - 1), t),
                _ => a,
            },
            14 => match (self.r.below(3), self.var(|k| k.is_none())) {
                (0, Some(b)) => cast(E::Var(b), t),
                (1, _) => E::At(vec![self.num(t); 1].into_iter().chain((0..3).map(|_| self.num(t))).collect(), t, Box::new(self.int(Usize, d - 1))),
                _ => op("if", t, [self.test(d - 1), a, self.leaf(t)]),
            },
            15 if !self.before.is_empty() => {
                let g = self.r.below(self.before.len() as u64) as usize;
                let f = &self.before[g];
                let args = f.kinds[..f.params].iter().map(|k| if let Some(t) = k { self.leaf(*t) } else { self.test(0) }).collect();
                if f.result == Some(t) { E::Call(g, args) } else { cast(E::Call(g, args), t) }
            }
            _ => match self.some_int() {
                Some((from, v)) if t == U32 && self.chance(2) => op(self.of(&["count_ones", "leading_zeros", "trailing_zeros"]), from, [v]),
                Some((from, v)) if t == U64 && self.chance(2) => op("abs_diff", from, [v, self.leaf(from)]),
                Some((from, v)) if t == U64 => op("magnitude", from, [v]),
                _ if t.signed() && self.chance(3) => op(self.of(&["abs", "signum"]), t, [a]),
                _ => {
                    let b = self.beside(&a, t);
                    op(self.of(&["min", "max", "min", "max", "rem_euclid", "div_euclid", "saturating_mul", "overflowing_add.0", "overflowing_mul.0", "carrying_add.0", "extract_bits", "deposit_bits"]), t, [a, b])
                }
            },
        }
    }
    fn compare(&mut self, d: usize) -> E {
        let Some((t, v)) = self.some_int() else { return op("==", U8, [E::Num(1, U8), E::Num(1, U8)]) };
        let a = if d == 0 { v } else { self.int(t, d) };
        let b = self.beside(&a, t);
        op(self.of(&["<", "<=", ">", ">=", "==", "!="]), t, [a, b])
    }
    fn test(&mut self, d: usize) -> E {
        match (self.r.below(8), self.var(|k| k.is_none())) {
            (0, _) if d > 0 => op(self.of(&["&&", "||"]), U8, [self.test(d - 1), self.test(d - 1)]),
            (1, _) if d > 0 => op("!", U8, [self.test(d - 1)]),
            (2, Some(b)) => E::Var(b),
            (3, _) if let Some((t, v)) = self.some_int() => op(self.of(&["overflowing_sub.1", "overflowing_mul.1", "carrying_add.1", "borrowing_sub.1"]), t, [v, self.leaf(t)]),
            _ => self.compare(d.min(1)),
        }
    }
    fn claim(&mut self, must: bool) -> usize {
        self.claims.push((self.seen.clone(), must));
        self.claims.len() - 1
    }
    fn inner(&mut self, depth: usize, result: IntTy, of: u64) -> Vec<S> {
        let kept = (self.seen.len(), self.vars.len());
        let out = self.block(depth, result, of);
        self.seen.truncate(kept.0);
        self.vars.truncate(kept.1);
        out
    }
    fn block(&mut self, depth: usize, result: IntTy, of: u64) -> Vec<S> {
        let mut out = vec![];
        for _ in 0..self.r.below(of) + 1 {
            let t = self.ty();
            match self.r.below(18) {
                0..6 => {
                    let (m, d) = (self.chance(3), 2 - self.r.below(3).min(1) as usize);
                    let e = self.int(t, d);
                    let v = self.new(Some(t));
                    self.vars.extend(m.then_some(v));
                    out.push(S::Let(v, m, e));
                }
                6 => {
                    let e = self.test(1);
                    out.push(S::Let(self.new(None), false, e));
                }
                7 | 8 if !self.vars.is_empty() => {
                    let v = self.of(&self.vars.clone());
                    let t = self.kinds[v].unwrap();
                    let name = self.of(&["+", "-", "*", "+%", "-%", "*%", "+|", "&", "|", "^", "/", "%", "<<", ">>"]);
                    let by = if matches!(name, "<<" | ">>") { self.count(t, 0) } else { self.leaf(t) };
                    out.push(S::Set(v, op(name, t, [E::Var(v), by])));
                }
                9 | 10 if depth > 0 => out.push(S::If(self.test(1), self.inner(depth - 1, result, 3), self.inner(depth - 1, result, 2))),
                11 if depth > 0 => {
                    let Some((t, E::Var(v))) = self.some_int() else { continue };
                    let (a, b) = (self.num(t).max(0), self.num(t).max(1));
                    let mut arms = vec![(format!("{a}"), a, a, self.inner(depth - 1, result, 2))];
                    if a < b {
                        arms.push((format!("{a}..{b}"), a, b - 1, self.inner(depth - 1, result, 2)));
                        arms.push((format!("{a}..={b}"), a, b, self.inner(depth - 1, result, 2)));
                    }
                    out.push(S::Match(v, arms, self.inner(depth - 1, result, 2)));
                }
                12 | 13 if depth > 0 => {
                    let (lo, hi) = (self.num(t).min(int_bounds(t).1 - 4), self.leaf(t));
                    let (v, claim, closed) = (self.new(Some(t)), self.claim(true), self.chance(3));
                    out.push(S::Loop(v, Some((lo, closed)), hi, claim, self.inner(depth - 1, result, 3)));
                    self.seen.pop();
                }
                14 if depth > 0 => {
                    let most = self.leaf(t);
                    let v = self.new(Some(t));
                    let c = op("<", t, [E::Var(v), most]);
                    let c = if self.chance(2) { c } else { op("&&", U8, [c, self.compare(0)]) };
                    out.push(S::Let(v, true, E::Num(0, t)));
                    let claim = self.claim(true);
                    out.push(S::Loop(v, None, c, claim, self.inner(depth - 1, result, 3)));
                }
                16 if depth < 2 => {
                    out.push(S::Leave(self.int(result, 1)));
                    break;
                }
                _ => {}
            }
            out.push(S::Claim(self.claim(false)));
        }
        out
    }
    fn about(&mut self, seen: &mut [Env]) -> Option<E> {
        let (t, _) = self.some_int()?;
        let d = self.r.below(3) as usize;
        let (a, b, c) = (self.int(t, d), self.int(t, 1), self.test(1));
        let (left, right, which) = (values(&a, seen)?, values(&b, seen)?, values(&c, seen)?);
        let (all, some) = (left.iter().copied(), left.iter().zip(&which).filter(|x| *x.1 != 0).map(|x| *x.0));
        let ends = |x: &mut dyn Iterator<Item = i128>| x.fold(None, |s: Option<(i128, i128)>, v| Some(s.map_or((v, v), |s| (s.0.min(v), s.1.max(v)))));
        let (whole, part) = (ends(&mut all.into_iter())?, ends(&mut some.into_iter()));
        let bound = |s: &mut Self, a: E, (lo, hi): (i128, i128)| {
            let (name, v) = s.of(&[("<=", hi), ("<=", hi), ("<", hi + 1), (">=", lo), (">=", lo), (">", lo - 1), ("<", hi), ("<=", hi - 1), (">=", lo + 1), (">", lo), ("!=", hi), ("!=", lo), ("==", lo)]);
            is_in(t, v).then(|| op(name, t, [a, E::Num(v, t)]))
        };
        match self.r.below(9) {
            8 => {
                let name = self.of(&["extract_bits", "extract_bits", "deposit_bits"]);
                let (mask, less) = (self.leaf(t), self.r.below(8) as i128 / 7);
                let (few, all) = (op("count_ones", t, [mask.clone()]), E::Num(t.bits() as i128 - less, U32));
                let part = op(name, t, [a, mask.clone()]);
                let next = op("+", t, [part.clone(), E::Num(1, t)]);
                Some(match self.r.below(6) {
                    0 | 2 => op(self.of(&["<=", "<=", "<"]), t, [part, mask]),
                    3 => op("||", U8, [op("==", U32, [few.clone(), all]), op("<", t, [next, op("<<", t, [E::Num(1, t), few])])]),
                    1 => op("==", t, [op("&", t, [part.clone(), mask]), part]),
                    _ => op("||", U8, [op("==", U32, [few.clone(), all]), op("<", t, [part, op("<<", t, [E::Num(1, t), few])])]),
                })
            }
            0..3 => bound(self, a, whole),
            3 => Some(op("implies", U8, [c, bound(self, a, part?)?])),
            4 => {
                let k = self.of(&[2, 3, 4, 8, 16]);
                is_in(t, left[0] % k).then(|| op("==", t, [op("%", t, [a, E::Num(k, t)]), E::Num(left[0] % k, t)]))
            }
            5 => {
                let (_, most) = ends(&mut left.iter().zip(&right).map(|(a, b)| a - b))?;
                let k = most - self.chance(3) as i128;
                let (a, b) = (cast(a, I64), cast(b, I64));
                (t.bits() < 64 && is_in(I64, k)).then(|| op("<=", I64, [a, op("+", I64, [b, E::Num(k, I64)])]))
            }
            6 => {
                let (to, k, name) = (self.ty(), 1 << self.r.below(4), self.of(&["%", "/", "&", "+%", "*%", "|"]));
                Some(op("==", to, [cast(op(name, t, [a.clone(), E::Num(k, t)]), to), op(name, to, [cast(a, to), E::Num(k, to)])]))
            }
            _ => {
                let name = ["==", "<", "<=", ">", ">=", "!="].into_iter().find(|name| left.iter().zip(&right).all(|(a, b)| matches!(apply(name, t, &[*a, *b], true), Ok(1))))?;
                Some(op(name, t, [a, b]))
            }
        }
    }
    fn stated(&mut self, seen: &mut [Env], must: bool) -> Option<E> {
        for _ in 0..30 {
            let Some(e) = self.about(seen) else { continue };
            let Some(vals) = values(&e, seen) else { continue };
            let most = if must { 0 } else if self.chance(4) { vals.len() - 1 } else { vals.len() / 12 };
            if vals.iter().filter(|v| **v == 0).count() <= most {
                return Some(e);
            }
        }
        None
    }
}
fn values(e: &E, seen: &mut [Env]) -> Option<Env> {
    let mut run = Run { all: &[], broken: &mut HashMap::new(), seen: None, fuel: 0, whole: true };
    seen.iter_mut().map(|env| run.e(e, env).ok()).collect()
}
fn points(f: &Function, r: &mut Rand, most: usize) -> Vec<Env> {
    let corners = |t: IntTy| {
        let (lo, hi) = int_bounds(t);
        let powers = (0..t.bits()).flat_map(|b| (-1..2).flat_map(move |i| [(1i128 << b) + i, i - (1 << b)]));
        let mut v: Env = if t.bits() == 8 { (lo..=hi).collect() } else { powers.chain(-20..20).chain((0..3).flat_map(|i| [lo + i, hi - i])).filter(|v| is_in(t, *v)).collect() };
        v.sort_unstable();
        v.dedup();
        v
    };
    let each: Vec<Env> = f.kinds[..f.params].iter().map(|k| k.map_or(vec![0, 1], corners)).collect();
    let all: usize = each.iter().map(Vec::len).product();
    let mut at = |mut i: usize| {
        let mut env = vec![0; f.kinds.len()];
        for (slot, vals) in env.iter_mut().zip(&each) {
            *slot = vals[i % vals.len()];
            i /= vals.len();
        }
        env
    };
    if all <= most { (0..all).map(&mut at).collect() } else { (0..most).map(|_| at(r.next() as usize % all)).collect() }
}
fn function(r: &mut Rand, all: &mut Vec<Function>) {
    let narrow = r.below(2) == 0;
    let mut g = Gen { r, kinds: vec![], seen: vec![], vars: vec![], claims: vec![], before: all, narrow };
    let params = g.r.below(3) as usize + 1;
    for _ in 0..params {
        let k = if g.chance(8) { None } else { Some(g.ty()) };
        g.new(k);
    }
    let result = g.ty();
    let asks = (0..g.r.below(3)).map(|_| g.compare(0)).collect();
    let mut body = g.block(2, result, 9);
    body.push(S::Leave(g.int(result, 1)));
    let last = g.new(Some(result));
    let found = g.claims;
    let f = Function { kinds: g.kinds, params, asks, body, result: Some(result), ..Function::default() };
    let (tried, kinds) = (points(&f, r, 150), f.kinds.clone());
    all.push(f);
    let mut seen = BTreeMap::new();
    for mut env in tried {
        let mut run = Run { all, broken: &mut HashMap::new(), seen: Some(&mut seen), fuel: TURNS, whole: false };
        if run.asked(all.len() - 1, &mut env) {
            let _ = run.function(all.len() - 1, env);
        }
    }
    let mut g = Gen { r, kinds, seen: vec![], vars: vec![], claims: vec![], before: &[], narrow };
    let (mut claims, mut gives) = (BTreeMap::new(), vec![]);
    for (claim, (scope, must)) in found.into_iter().enumerate() {
        g.seen = scope;
        let must = must && !g.chance(4);
        claims.extend(match seen.get_mut(&claim) {
            Some(envs) => g.stated(envs, must).map(|e| (claim, e)),
            None => Some((claim, g.compare(1))),
        });
    }
    if let Some(envs) = seen.get_mut(&usize::MAX) {
        g.seen = (0..params).chain([last]).collect();
        gives.extend((0..g.r.below(3)).filter_map(|_| g.stated(envs, true)));
    }
    let f = all.last_mut().unwrap();
    (f.claims, f.gives) = (claims, gives);
}

fn proven(name: &str, text: &str) -> (Program, dream_base::SourceMap, Vec<dream_base::Diag>) {
    let (mut p, sm, diags) = load(name, &format!("{text}fn main() {{}}\n"), false);
    assert!(diags.is_empty(), "{text}\n{}", diags.iter().take(5).map(|d| d.render(&sm, false)).collect::<String>());
    let (diags, _) = prove_only_the_program(&mut p, Options { optimize: true, ..Options::default() }, None);
    (p, sm, diags)
}

fn round(seed: u64, functions: usize, counts: &mut [usize; 4]) -> Vec<String> {
    let mut r = Rand(seed);
    let mut all = vec![];
    (0..functions).for_each(|_| function(&mut r, &mut all));
    let text = Text::program(&all, seed % 2 == 1);
    if std::env::var_os("PROVE_SHOW").is_some() {
        println!("{}", text.out);
    }
    let (p, sm, diags) = proven("claims", &text.out);
    let line = |at: u32| sm.loc(at).map_or(0, |l| l.line as usize);
    let refused: Vec<usize> = diags.iter().filter(|d| d.is_error()).flat_map(|d| [line(d.span.lo), line(d.span.hi)]).collect();
    let mut asked: HashMap<usize, (u8, u8, usize)> = text.marks.iter().map(|(l, (key, bits))| (*key, (*bits, if refused.contains(l) { 0 } else { *bits }, *l))).collect();
    for b in p.bodies.iter_enumerated().filter_map(|(d, b)| b.as_ref().filter(|_| !p.is_std(d))) {
        let conds: Vec<_> = b.stmts.raw.iter().filter_map(|s| if let StmtKind::Assert { cond, .. } = s.kind { Some(cond) } else { None }).collect();
        let mut widest: BTreeMap<usize, (u32, u32, u8, u8)> = BTreeMap::new();
        for (e, x) in b.exprs.iter_enumerated() {
            let int = |x| matches!(b.ty(x).kind(), TyKind::Int(_));
            let bits = match x.kind {
                _ if conds.contains(&e) => fact::HOLDS,
                ExprKind::Cast(a) if int(a) && int(e) => fact::CAST_EXACT,
                _ => crate::audit::checks(b, x),
            };
            if bits != 0 {
                let found = (x.span.hi, u32::MAX - x.span.lo, bits, b.facts.get(e.0 as usize).copied().unwrap_or(0) & (bits | fact::UNREACHABLE));
                let w = widest.entry(line(x.span.hi)).or_insert(found);
                *w = found.max(*w);
            }
        }
        for (l, (.., bits, have)) in widest {
            if let Some(a) = text.marks.get(&l).and_then(|m| asked.get_mut(&m.0)) {
                *a = (a.0 | bits, a.1 | have, l);
            }
        }
    }
    let mut broken = HashMap::new();
    let mut from: HashMap<usize, (usize, Env)> = HashMap::new();
    for (i, f) in all.iter().enumerate() {
        for start in points(f, &mut r, given("PROVE_POINTS", 800) as usize) {
            let mut here = HashMap::new();
            let mut run = Run { all: &all, broken: &mut here, seen: None, fuel: TURNS, whole: false };
            if run.asked(i, &mut start.clone()) {
                let _ = run.function(i, start.clone());
            }
            for (key, bits) in here {
                *broken.entry(key).or_insert(0) |= bits;
                if asked.get(&key).is_some_and(|a| a.1 & bits != 0) {
                    from.entry(key).or_insert_with(|| (i, start[..f.params].to_vec()));
                }
            }
        }
    }
    counts[0] += functions;
    for (key, (bits, have, _)) in &asked {
        let count = |bits: u8| (bits & !fact::UNREACHABLE).count_ones() as usize;
        counts[1] += count(*bits);
        counts[2] += count(bits & broken.get(key).copied().unwrap_or(0));
        counts[3] += count(*have);
    }
    let part = |l: usize| text.out.lines().enumerate().skip(l.saturating_sub(30)).take(40).map(|(i, t)| format!("{:>5} {t}\n", i + 1)).collect::<String>();
    from.iter().map(|(key, (f, start))| format!("seed {seed}: line {} has {:#x}, false is {:#x}, in f{f} for {start:?}\n{}", asked[key].2, asked[key].1, broken[key], part(asked[key].2))).collect()
}

fn given(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(or)
}
#[test]
fn what_is_proven_of_numbers_is_true_for_all_of_them() {
    dream_base::word::set_bits(given("PROVE_WORD", 64) as u32);
    let (start, seconds, began) = (given("PROVE_SEED", 0), given("PROVE_SECONDS", u64::MAX), std::time::Instant::now());
    let mut counts = [0; 4];
    for seed in start..start + given("PROVE_FUZZ", 2) {
        let wrong = round(seed, 40, &mut counts);
        assert!(wrong.is_empty(), "{} false:\n{}", wrong.len(), wrong.join("\n"));
        if began.elapsed().as_secs() >= seconds {
            break;
        }
    }
    println!("{} functions, {} claims, {} known false, {} proven", counts[0], counts[1], counts[2], counts[3]);
    assert!(counts[3] > counts[0]);
}
#[test]
fn what_is_proven_of_numbers_is_true_where_words_have_32_bits() {
    let of = std::process::Command::new(std::env::current_exe().unwrap()).args(["what_is_proven_of_numbers_is_true_for_all_of_them"]).env("PROVE_WORD", "32").output().unwrap();
    assert!(of.status.success(), "{}", String::from_utf8_lossy(&of.stdout));
}

const FALSE: &str = "x % (y | 1) <= 253; ((x % 10) ^ (y % 10)) <= 9; ((x | 16) as i64 * 8 + z as i64) / 8 == (x | 16) as i64 + z as i64 / 8; (x as i8) % 4 == (x % 4) as i8; a == a; !(a != a); \
    a < b || a >= b; !(a < b) implies a >= b; a == b implies a.to_bits() == b.to_bits(); a == b implies 1.0 / a == 1.0 / b; [a] == [a]; (a, z) == (a, z); Some(a) == Some(a); \
    a as f64 as f32 == a; c as f32 as f64 == c; a * 0.0 == 0.0; a + b - b == a; min(a, b) == min(b, a); min(a, b) <= a; max(a, b) >= a; a.min(b) <= b; a.max(b) >= b; \
    a.clamp(0.0, 1.0) >= 0.0; a.clamp(0.0, 1.0) <= 1.0; a.round() == a; a.round() - a <= 0.4; a.round_even() == a.round(); a.floor() <= a; a.abs() >= 0.0; a.sqrt() >= 0.0; \
    a.copysign(1.0) >= 0.0; a.is_nan() || a - a == 0.0; a as i32 as f32 == a; a as i32 < 2147483647; a as i32 > i32.MIN; a as u8 < 255; a as u8 > 0; a < 0.0 || a as u8 > 0; \
    a >= 1.0 implies (a as u8) as f32 <= a - 1.0; c as i64 != i64.MIN; c as i64 as f64 <= c; (n as f64) as i64 == n; (n as f32) as i64 == n; \
    n < 9223372036854775807 implies (n as f64) < 9223372036854775807.0; c != c implies c as i64 != 0; v.min(w).lane(0) == v.lane(0); v.min(w).lane(1) >= v.lane(1); \
    v.max(w).lane(1) <= v.lane(1); v.max(w).lane(3) == v.min(w).lane(3); (v + w).lane(0) >= v.lane(0); v.sum() >= v.lane(0); v.abs().lane(0) >= 0; \
    s.min(t).lane(0) == t.min(s).lane(0); s.lane(0) == s.lane(0); x % 4 != 3; forall i in 0..4: i != 3; exists i in 0..3: i > 2; xs == xs; forall i in 0..xs.len: xs[i] == xs[i]";

#[test]
fn claims_that_fail_at_few_numbers_are_not_proven() {
    let all: Vec<&str> = FALSE.split("; ").collect();
    let text: String = all.iter().enumerate().map(|(i, c)| format!("fn f{i}(x: u8, y: u8, z: i8, a: f32, b: f32, c: f64, n: i64, v: Simd<i32, 4>, w: Simd<i32, 4>, s: Simd<f32, 4>, t: Simd<f32, 4>, xs: [f64]) {{ assert {c} }}\n")).collect();
    let (p, sm, _) = proven("few", &text);
    let mut open = 0;
    for b in p.bodies.iter_enumerated().filter_map(|(d, b)| b.as_ref().filter(|_| !p.is_std(d))) {
        for s in &b.stmts.raw {
            let StmtKind::Assert { cond, .. } = s.kind else { continue };
            assert!(!b.has_fact(cond, fact::HOLDS), "proven: {}", all[sm.loc(b.exprs[cond].span.lo).unwrap().line as usize - 1]);
            open += 1;
        }
    }
    assert_eq!(open, all.len());
}

fn claims_behind_arms(r: &mut Rand, arms: usize) -> (String, Vec<(usize, bool, bool)>) {
    let mut out = String::from("fn under(xs: [u32], most: u32) -> bool\n    ensures result implies forall i in 0..xs.len: xs[i] < most\n{\n    for i in 0..xs.len\n        invariant forall j in 0..i: xs[j] < most\n    {\n        if xs[i] >= most { return false }\n    }\n    true\n}\nfn behind(xs: [u32], what: usize, n: u32, k: u32) {\n    match what {\n");
    let no_limit = u64::MAX;
    let mut said = vec![];
    for arm in 0..arms {
        out += &format!("        {} | {} => {{\n", 2 * arm, 2 * arm + 1);
        let (mut of_all, mut of_n) = (no_limit, no_limit);
        if r.below(3) != 0 {
            of_all = r.below(50) + 1;
            out += &format!("            if !under(xs, {of_all}) {{ return }}\n");
        }
        if r.below(3) != 0 {
            of_n = r.below(50) + 1;
            out += &format!("            if n >= {of_n} {{ return }}\n");
        }
        for _ in 0..r.below(3) {
            out += &format!("            if k == {} {{ return }}\n", r.below(1000));
        }
        out += "        }\n";
        said.extend([[of_all, of_n]; 2]);
    }
    let is_left = r.below(2) == 0;
    out += if is_left { "        _ => {}\n    }\n" } else { "        _ => return\n    }\n" };
    if is_left {
        said.push([no_limit; 2]);
    }
    let mut possible: Vec<usize> = (0..said.len()).collect();
    let mut asked = vec![];
    for _ in 0..12 {
        let one = r.below(2 * arms as u64) as usize;
        let other = r.below(2 * arms as u64) as usize;
        let (guard, of, is_exact): (String, Vec<usize>, bool) = match r.below(6) {
            0 => (format!("what != {one}"), possible.iter().copied().filter(|w| *w != one).collect(), false),
            1 | 2 => (format!("what == {one} || what == {other}"), possible.iter().copied().filter(|w| [one, other].contains(w)).collect(), true),
            _ => (format!("what == {one}"), possible.iter().copied().filter(|w| *w == one).collect(), true),
        };
        let which = r.below(2) as usize;
        let Some(holds) = of.iter().map(|w| said[*w][which]).max() else { continue };
        let limit = if holds == no_limit { r.below(60) + 1 } else { (holds + r.below(4)).saturating_sub(1).max(1) };
        let claim = if which == 0 { format!("forall i in 0..xs.len: xs[i] < {limit}") } else { format!("forall j in 0..9: n < {limit}") };
        out += &format!("    if {guard} {{\n        assert {claim}\n        return\n    }}\n");
        asked.push((out.lines().count() - 2, holds <= limit, is_exact));
        possible.retain(|w| !of.contains(w));
    }
    (out + "}\n", asked)
}

#[test]
fn behind_a_match_of_many_arms_is_known_what_the_arm_said_and_nothing_else() {
    let (mut held, mut refused) = (0, 0);
    for seed in given("PROVE_SEED", 0)..given("PROVE_SEED", 0) + given("PROVE_FUZZ", 24) {
        let mut r = Rand(seed);
        let arms = [4, 20, 45, 80][seed as usize % 4];
        let (text, asked) = claims_behind_arms(&mut r, arms);
        let (_, sm, diags) = proven("arms", &text);
        let told: Vec<usize> = diags.iter().filter(|d| d.is_error()).map(|d| sm.loc(d.span.lo).unwrap().line as usize).collect();
        for (line, is_true, is_exact) in asked {
            let is_refused = told.contains(&line);
            let claim = text.lines().nth(line - 1).unwrap();
            assert!(is_true || is_refused, "seed {seed}, line {line}: `{claim}` is false and was proven\n{text}");
            assert!(!is_true || !is_exact || !is_refused, "seed {seed}, line {line}: `{claim}` is true and was refused\n{text}");
            (held, refused) = (held + !is_refused as usize, refused + is_refused as usize);
        }
    }
    println!("{held} proven, {refused} refused");
    assert!(held > 40 && refused > 40, "{held} proven, {refused} refused: the table says little");
}
