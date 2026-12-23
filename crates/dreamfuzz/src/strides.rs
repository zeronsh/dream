use crate::dice::Dice;
use crate::helpers::Helper;
use crate::model::tree::{IntTy, Mode, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;

const LENGTH: usize = 24;
const TURNS: usize = 40;
const INT: [IntTy; 8] = [IntTy::Usize, IntTy::Usize, IntTy::I64, IntTy::I64, IntTy::I32, IntTy::U32, IntTy::U64, IntTy::U8];

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Add,
    Sub,
    Mul,
    WrapAdd,
    WrapSub,
    WrapMul,
    Div,
    Rem,
    And,
    Shr,
}

const OPS: [(Op, &str); 10] = [(Op::Add, "+"), (Op::Sub, "-"), (Op::Mul, "*"), (Op::WrapAdd, "+%"), (Op::WrapSub, "-%"), (Op::WrapMul, "*%"), (Op::Div, "/"), (Op::Rem, "%"), (Op::And, "&"), (Op::Shr, ">>")];

#[derive(Clone)]
enum Term {
    Name(usize),
    Number(IntTy, i128),
    Two(IntTy, Op, Box<Term>, Box<Term>),
    As(IntTy, Box<Term>),
    At(Box<Term>),
}

#[derive(Clone)]
enum Step {
    Sum(Term),
    Put(Term, Term),
    Add(Term, Term),
    Keep(Term),
    When((Term, &'static str, Term), Vec<Step>),
    Leave((Term, &'static str, Term)),
}

enum Turns {
    Up(Term, Term, bool),
    Down(Term, Term),
    While(i128, Term, i128),
    Falling(i128, i128, i128),
}

struct Loop {
    index: IntTy,
    item: IntTy,
    names: Vec<(&'static str, IntTy)>,
    turns: Turns,
    steps: Vec<Step>,
}

struct Run<'a> {
    names: Vec<i128>,
    xs: &'a mut [i128],
    item: IntTy,
    sum: u64,
}

const COUNT: usize = 0;
const FACTOR: usize = 1;
const EXTRA: usize = 2;
const INDEX: usize = 3;
const KEPT: usize = 4;

fn number(d: &mut Dice, ty: IntTy) -> i128 {
    let near = d.between(0, 3) as i128;
    let x = match d.below(12) {
        0..=5 => d.between(0, 9) as i128,
        6 => ty.max() - near,
        7 => ty.min() + near,
        8 if ty.signed() => -(d.between(1, 9) as i128),
        8 => ty.max() / 2 + near,
        9 => (ty.max() + 1) / [2, 3, 4, 8, 5][d.below(5)] + near - 1,
        10 => 1 << d.below(ty.bits() as usize - 1),
        _ => d.between(10, 100) as i128,
    };
    if ty.holds(x) { x } else { 1 }
}

fn small(d: &mut Dice, ty: IntTy) -> i128 {
    if d.chance(70) { d.between(1, 4) as i128 } else { number(d, ty) }
}

impl Term {
    fn drawn(d: &mut Dice, l: &Loop, ty: IntTy, depth: usize) -> Term {
        if depth == 0 || d.chance(12) {
            let kept = l.names.len();
            let k = if d.chance(65) { if kept > KEPT && d.chance(40) { KEPT } else { INDEX } } else { d.below(3) };
            let of = l.names[k].1;
            return if of == ty { Term::Name(k) } else { Term::As(ty, Box::new(Term::Name(k))) };
        }
        if d.chance(12) {
            let other = d.pick(&INT);
            if other != ty {
                return Term::As(ty, Box::new(Term::drawn(d, l, other, depth - 1)));
            }
        }
        if d.chance(6) {
            let at = Term::drawn(d, l, IntTy::Usize, depth - 1);
            let item = Term::At(Box::new(at));
            return if l.item == ty { item } else { Term::As(ty, Box::new(item)) };
        }
        let op = d.pick(&[Op::Add, Op::Add, Op::Add, Op::Sub, Op::Sub, Op::Mul, Op::Mul, Op::Mul, Op::WrapAdd, Op::WrapSub, Op::WrapMul, Op::Div, Op::Rem, Op::And, Op::Shr]);
        let a = Term::drawn(d, l, ty, depth - 1);
        let b = match op {
            Op::Div | Op::Rem => Term::Number(ty, d.between(2, 17) as i128),
            Op::Shr => Term::Number(ty, d.between(0, ty.bits() as usize - 1) as i128),
            Op::And => Term::Number(ty, (1 << d.between(1, 5)) - 1),
            _ if d.chance(75) => Term::Number(ty, small(d, ty)),
            _ => Term::drawn(d, l, ty, depth - 1),
        };
        let turned = matches!(op, Op::Add | Op::Sub | Op::Mul | Op::WrapSub) && d.chance(20);
        let (a, b) = if turned { (b, a) } else { (a, b) };
        Term::Two(ty, op, Box::new(a), Box::new(b))
    }
    fn text(&self, l: &Loop) -> String {
        match self {
            Term::Name(k) => l.names[*k].0.into(),
            Term::Number(ty, x) if *x < 0 => format!("({x}{})", ty.name()),
            Term::Number(ty, x) => format!("{x}{}", ty.name()),
            Term::Two(_, op, a, b) => format!("({} {} {})", a.text(l), OPS[*op as usize].1, b.text(l)),
            Term::As(ty, a) => format!("({} as {})", a.text(l), ty.name()),
            Term::At(a) => format!("xs[{}]", a.text(l)),
        }
    }
    fn value(&self, r: &Run) -> Result<i128, TrapCode> {
        Ok(match self {
            Term::Name(k) => r.names[*k],
            Term::Number(_, x) => *x,
            Term::As(ty, a) => ty.wrap(a.value(r)?),
            Term::At(a) => r.at(a.value(r)?)?,
            Term::Two(ty, op, a, b) => {
                let (a, b) = (a.value(r)?, b.value(r)?);
                let exact = |x: i128| if ty.holds(x) { Ok(x) } else { Err(TrapCode::Overflow) };
                match op {
                    Op::Add => exact(a + b)?,
                    Op::Sub => exact(a - b)?,
                    Op::Mul => exact(a.saturating_mul(b))?,
                    Op::WrapAdd => ty.wrap(a + b),
                    Op::WrapSub => ty.wrap(a - b),
                    Op::WrapMul => ty.wrap(a.wrapping_mul(b)),
                    Op::Div => a / b,
                    Op::Rem => a % b,
                    Op::And => a & b,
                    Op::Shr => a >> b,
                }
            }
        })
    }
}

impl Run<'_> {
    fn at(&self, i: i128) -> Result<i128, TrapCode> {
        usize::try_from(i).ok().and_then(|i| self.xs.get(i).copied()).ok_or(TrapCode::Bounds)
    }
    fn put(&mut self, i: i128, x: i128) -> Result<(), TrapCode> {
        self.at(i)?;
        self.xs[i as usize] = x;
        Ok(())
    }
    fn holds(&self, (a, cc, b): &(Term, &str, Term)) -> Result<bool, TrapCode> {
        let (a, b) = (a.value(self)?, b.value(self)?);
        Ok(match *cc {
            "<" => a < b,
            "<=" => a <= b,
            ">" => a > b,
            _ => a != b,
        })
    }
    fn steps(&mut self, steps: &[Step]) -> Result<bool, TrapCode> {
        for step in steps {
            match step {
                Step::Sum(t) => {
                    let x = t.value(self)?;
                    self.sum = self.sum.wrapping_mul(31).wrapping_add(x as u64);
                }
                Step::Put(at, t) => {
                    let x = t.value(self)?;
                    let at = at.value(self)?;
                    self.put(at, x)?;
                }
                Step::Add(at, t) => {
                    let old = self.at(at.value(self)?)?;
                    let x = self.item.wrap(old + t.value(self)?);
                    let at = at.value(self)?;
                    self.put(at, x)?;
                }
                Step::Keep(t) => {
                    let x = t.value(self)?;
                    self.names.truncate(KEPT);
                    self.names.push(x);
                }
                Step::When(c, inner) => {
                    if self.holds(c)? && !self.steps(inner)? {
                        return Ok(false);
                    }
                }
                Step::Leave(c) => {
                    if self.holds(c)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }
}

impl Loop {
    fn drawn(d: &mut Dice) -> Loop {
        let index = d.pick(&INT);
        let names = vec![("n", IntTy::Usize), ("k", d.pick(&INT)), ("m", d.pick(&INT)), ("i", index)];
        let mut l = Loop { index, item: d.pick(&[IntTy::U8, IntTy::I16, IntTy::I32, IntTy::U32, IntTy::I64, IntTy::U64]), names, turns: Turns::Falling(0, 0, 1), steps: vec![] };
        let count = d.between(0, TURNS) as i128;
        let from = |d: &mut Dice, reach: i128| match d.below(4) {
            0 | 1 => d.between(0, 3) as i128,
            2 => number(d, index).min(index.max() - reach),
            _ => index.max() - reach,
        };
        let whole = |x: i128| Term::Number(index, x);
        let given = if index == IntTy::Usize { Term::Name(COUNT) } else { Term::As(index, Box::new(Term::Name(COUNT))) };
        l.turns = match d.below(8) {
            0 | 1 => Turns::Up(whole(0), given, d.chance(25)),
            2 | 3 => {
                let low = from(d, count);
                Turns::Up(whole(low), whole(low + count), d.chance(30))
            }
            4 => {
                let low = from(d, count);
                Turns::Down(whole(low), whole(low + count))
            }
            5 => Turns::While(0, given, d.between(1, 5) as i128),
            6 => {
                let low = from(d, count);
                Turns::While(low, whole(low + count), d.between(1, 9) as i128)
            }
            _ => {
                let low = from(d, count);
                Turns::Falling(low + count, low, d.between(1, 5) as i128)
            }
        };
        if d.chance(35) {
            let ty = d.pick(&INT);
            let t = Term::drawn(d, &l, ty, 2);
            l.steps.push(Step::Keep(t));
            l.names.push(("j", ty));
        }
        for _ in 0..d.between(1, 3) {
            let step = Step::drawn(d, &l, 1);
            l.steps.push(step);
        }
        l
    }
    fn body(&self, steps: &[Step], indent: usize) -> String {
        let pad = "    ".repeat(indent);
        let test = |(a, cc, b): &(Term, &str, Term)| format!("{} {cc} {}", a.text(self), b.text(self));
        let one = |step: &Step| match step {
            Step::Sum(t) => format!("{pad}s = s *% 31 +% ({} as u64)\n", t.text(self)),
            Step::Put(at, t) => format!("{pad}xs[{}] = {}\n", at.text(self), t.text(self)),
            Step::Add(at, t) => format!("{pad}xs[{0}] = xs[{0}] +% {1}\n", at.text(self), t.text(self)),
            Step::Keep(t) => format!("{pad}let j = {}\n", t.text(self)),
            Step::When(c, inner) => format!("{pad}if {} {{\n{}{pad}}}\n", test(c), self.body(inner, indent + 1)),
            Step::Leave(c) => format!("{pad}if {} {{ break }}\n", test(c)),
        };
        steps.iter().map(one).collect()
    }
    fn text(&self) -> String {
        let ty = self.index.name();
        let body = |more: usize| self.body(&self.steps, 2 + more);
        match &self.turns {
            Turns::Up(a, b, closed) => format!("    for i in {}..{}{} {{\n{}    }}\n", a.text(self), if *closed { "=" } else { "" }, b.text(self), body(0)),
            Turns::Down(a, b) => format!("    for i in ({}..{}).rev() {{\n{}    }}\n", a.text(self), b.text(self), body(0)),
            Turns::While(a, b, by) => format!("    var i = {}\n    while i < {} {{\n{}        i += {by}\n    }}\n", Term::Number(self.index, *a).text(self), b.text(self), body(0)),
            Turns::Falling(a, b, by) => format!("    var i = {}\n    while i > {b}{ty} {{\n        i -= {by}\n{}    }}\n", Term::Number(self.index, *a).text(self), body(0)),
        }
    }
    fn run(&self, r: &mut Run) -> Result<(), TrapCode> {
        let bound = |t: &Term, r: &Run| t.value(r);
        let mut each = |i: i128, r: &mut Run| {
            r.names[INDEX] = i;
            r.steps(&self.steps)
        };
        let exact = |i: i128| if self.index.holds(i) { Ok(i) } else { Err(TrapCode::Overflow) };
        match &self.turns {
            Turns::Up(a, b, closed) => {
                let (a, b) = (bound(a, r)?, bound(b, r)?);
                for i in a..b + *closed as i128 {
                    if !each(i, r)? {
                        break;
                    }
                }
            }
            Turns::Down(a, b) => {
                let (a, b) = (bound(a, r)?, bound(b, r)?);
                for i in (a..b).rev() {
                    if !each(i, r)? {
                        break;
                    }
                }
            }
            Turns::While(a, b, by) => {
                let (mut i, end) = (*a, bound(b, r)?);
                while i < end && each(i, r)? {
                    i = exact(i + by)?;
                }
            }
            Turns::Falling(a, b, by) => {
                let mut i = *a;
                while i > *b {
                    i = exact(i - by)?;
                    if !each(i, r)? {
                        break;
                    }
                }
            }
        }
        Ok(())
    }
}

impl Step {
    fn test(d: &mut Dice, l: &Loop) -> (Term, &'static str, Term) {
        let ty = d.pick(&INT);
        let b = if d.chance(60) { Term::Number(ty, number(d, ty)) } else { Term::drawn(d, l, ty, 1) };
        (Term::drawn(d, l, ty, 1), d.pick(&["<", "<=", ">", "!="]), b)
    }
    fn drawn(d: &mut Dice, l: &Loop, depth: usize) -> Step {
        let place = |d: &mut Dice| {
            let depth = d.between(1, 2);
            let t = if d.chance(25) {
                let by = Term::Number(l.index, number(d, l.index));
                let t = Term::Two(l.index, d.pick(&[Op::Mul, Op::Mul, Op::Add, Op::Sub]), Box::new(Term::Name(INDEX)), Box::new(by));
                if l.index == IntTy::Usize { t } else { Term::As(IntTy::Usize, Box::new(t)) }
            } else {
                Term::drawn(d, l, IntTy::Usize, depth)
            };
            if d.chance(35) { Term::Two(IntTy::Usize, Op::Rem, Box::new(t), Box::new(Term::Number(IntTy::Usize, 13))) } else { t }
        };
        match d.below(10) {
            0..=2 => Step::Sum(Term::At(Box::new(place(d)))),
            3 => {
                let ty = d.pick(&INT);
                Step::Sum(Term::drawn(d, l, ty, 2))
            }
            4 | 5 => Step::Put(place(d), Term::drawn(d, l, l.item, 1)),
            6 | 7 => Step::Add(place(d), Term::drawn(d, l, l.item, 1)),
            8 => Step::Leave(Step::test(d, l)),
            _ if depth > 0 => {
                let c = Step::test(d, l);
                Step::When(c, (0..d.between(1, 2)).map(|_| Step::drawn(d, l, depth - 1)).collect())
            }
            _ => Step::Sum(Term::Name(INDEX)),
        }
    }
}

pub fn helper(seed: u64) -> Helper {
    let mut d = Dice::new(seed ^ 0x3b1f_9d07);
    let may_stop = d.chance(8);
    let (l, k, m, length) = loop {
        let l = Loop::drawn(&mut d);
        let (k, m) = (small(&mut d, l.names[FACTOR].1), small(&mut d, l.names[EXTRA].1));
        let length = d.pick(&[LENGTH, LENGTH - 5, LENGTH - 5, 13]);
        let ends = |n: i128, start: i128| l.run(&mut Run { names: vec![n, k, m, 0], xs: &mut (0..length as i128).map(|x| x * start % 101).collect::<Vec<i128>>(), item: l.item, sum: 0 }).is_ok();
        if may_stop || d.chance(1) || ends(0, 1) && ends(7, 37) && ends(31, 77) {
            break (l, k, m, length);
        }
    };
    let name = format!("strides_{seed}");
    let apart = if d.chance(65) { "@noinline\n" } else { "" };
    let (item, kt, mt) = (l.item.name(), l.names[FACTOR].1.name(), l.names[EXTRA].1.name());
    let text = format!(
        "{apart}fn on_{name}(mut xs: [{item}], n: usize, k: {kt}, m: {mt}) -> u64 {{\n    var s = 0u64\n{}    s\n}}\n\n\
         fn {name}(given: [u64], count: u64, start: u64) -> [u64; 2]\n    needs Alloc\n{{\n    \
         var all: Vec<{item}> = (0..32usize).iter().map(|i| (if i < given.len {{ given[i] }} else {{ (start +% i as u64) *% 0x9e3779b97f4a7c15 >> 9 }}) as {item}).collect()\n    \
         let s = on_{name}(mut all[4..{}], (count & 31) as usize, {k}{kt}, {m}{mt})\n    \
         [s, all.iter().fold(0u64, |h, x| h *% 31 +% x as u64)]\n}}",
        l.text(),
        4 + length
    );
    Helper {
        text,
        name,
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U64))), (Mode::Read, Ty::U64), (Mode::Read, Ty::U64)],
        ret: || Ty::Array(Box::new(Ty::U64), 2),
        allocates: true,
        run: Box::new(move |v| {
            let given: Vec<u64> = v[0].items().iter().map(|x| x.int() as u64).collect();
            let start = v[2].int() as u64;
            let mut all: Vec<i128> = (0..32).map(|i| l.item.wrap(given.get(i).copied().unwrap_or((start.wrapping_add(i as u64)).wrapping_mul(crate::grids::SPREAD) >> 9) as i128)).collect();
            let mut r = Run { names: vec![v[1].int() & 31, k, m, 0], xs: &mut all[4..4 + length], item: l.item, sum: 0 };
            l.run(&mut r)?;
            let sum = r.sum;
            let digest = all.iter().fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add(*x as u64));
            Ok(Value::List(vec![Value::Int(sum as i128), Value::Int(digest as i128)]))
        }),
    }
}
