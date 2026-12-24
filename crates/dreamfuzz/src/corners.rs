use crate::dice::Dice;
use crate::helpers::Helper;
use crate::model::eval::arithmetic;
use crate::model::tree::{BinOp, IntTy, Mode, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;

const GIVEN: usize = 3;
const LISTS: usize = 3;
const LENGTH: usize = 10;
const CASES: usize = 12;
const TRIES: usize = 60;
const COMPARISONS: [BinOp; 6] = [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge];

enum Term {
    Name(usize),
    Number(IntTy, i128),
    Two(IntTy, BinOp, Box<Term>, Box<Term>),
    Less(Box<Term>, Box<Term>),
    More(Box<Term>, Box<Term>),
    As(IntTy, Box<Term>),
    Pick(Box<Test>, Box<Term>, Box<Term>),
    Item(Box<Term>),
}

enum Test {
    Is(BinOp, Term, Term),
    Both(Box<Test>, Box<Test>),
    Either(Box<Test>, Box<Test>),
    Not(Box<Test>),
}

struct Slot {
    ty: IntTy,
    len: usize,
    list: usize,
    at: usize,
    before: Option<Test>,
    put: Term,
    seen: Option<Term>,
    by: usize,
    after: Test,
}

enum Step {
    Let(usize, Term),
    Set(usize, Term),
    Mix(Term),
    Tag(u64),
    Stop(Test),
    When(Test, Vec<Step>, Vec<Step>),
    Match(Term, Vec<(i128, i128, Vec<Step>)>, Vec<Step>),
    Turns(usize, usize, Vec<Step>),
    Fill(Box<Slot>),
}

struct Draw {
    d: Dice,
    types: Vec<IntTy>,
    changes: Vec<bool>,
    visible: Vec<usize>,
    numbers: Vec<i128>,
    sources: Vec<Vec<usize>>,
    focus: Vec<usize>,
}

struct Run<'a> {
    names: Vec<i128>,
    xs: &'a [i128],
    sum: u64,
}

impl Term {
    fn names(&self, found: &mut Vec<usize>) {
        match self {
            Term::Name(k) => found.push(*k),
            Term::Number(..) => {}
            Term::Two(_, _, a, b) | Term::Less(a, b) | Term::More(a, b) | Term::Pick(_, a, b) => {
                a.names(found);
                b.names(found);
            }
            Term::As(_, a) | Term::Item(a) => a.names(found),
        }
    }
    fn text(&self) -> String {
        match self {
            Term::Name(k) => format!("v{k}"),
            Term::Number(ty, x) if *x < 0 => format!("({x}{})", ty.name()),
            Term::Number(ty, x) => format!("{x}{}", ty.name()),
            Term::Two(_, op, a, b) => format!("({} {} {})", a.text(), op.text(), b.text()),
            Term::Less(a, b) => format!("{}.min({})", a.text(), b.text()),
            Term::More(a, b) => format!("{}.max({})", a.text(), b.text()),
            Term::As(ty, a) => format!("({} as {})", a.text(), ty.name()),
            Term::Pick(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", c.text(), a.text(), b.text()),
            Term::Item(at) => format!("xs[{}]", at.text()),
        }
    }
    fn value(&self, r: &Run) -> Result<i128, TrapCode> {
        Ok(match self {
            Term::Name(k) => r.names[*k],
            Term::Number(_, x) => *x,
            Term::Two(ty, op, a, b) => {
                let a = a.value(r)?;
                arithmetic(*op, *ty, a, b.value(r)?)?
            }
            Term::Less(a, b) => a.value(r)?.min(b.value(r)?),
            Term::More(a, b) => a.value(r)?.max(b.value(r)?),
            Term::As(ty, a) => ty.wrap(a.value(r)?),
            Term::Pick(c, a, b) => if c.holds(r)? { a } else { b }.value(r)?,
            Term::Item(at) => *r.xs.get(at.value(r)? as usize).ok_or(TrapCode::Bounds)?,
        })
    }
}

impl Test {
    fn text(&self) -> String {
        match self {
            Test::Is(op, a, b) => format!("{} {} {}", a.text(), op.text(), b.text()),
            Test::Both(a, b) => format!("({}) && ({})", a.text(), b.text()),
            Test::Either(a, b) => format!("({}) || ({})", a.text(), b.text()),
            Test::Not(a) => format!("!({})", a.text()),
        }
    }
    fn holds(&self, r: &Run) -> Result<bool, TrapCode> {
        Ok(match self {
            Test::Is(op, a, b) => {
                let (a, b) = (a.value(r)?, b.value(r)?);
                match op {
                    BinOp::Eq => a == b,
                    BinOp::Ne => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    _ => a >= b,
                }
            }
            Test::Both(a, b) => a.holds(r)? && b.holds(r)?,
            Test::Either(a, b) => a.holds(r)? || b.holds(r)?,
            Test::Not(a) => !a.holds(r)?,
        })
    }
}

fn texts(steps: &[Step], types: &[IntTy], indent: usize) -> String {
    let pad = "    ".repeat(indent);
    let inner = |s: &[Step]| texts(s, types, indent + 1);
    let one = |step: &Step| match step {
        Step::Let(k, t) => format!("{pad}var v{k}: {} = {}\n", types[*k].name(), t.text()),
        Step::Set(k, t) => format!("{pad}v{k} = {}\n", t.text()),
        Step::Mix(t) => format!("{pad}s = s *% 31 +% ({} as u64)\n", t.text()),
        Step::Tag(n) => format!("{pad}s = s *% 31 +% {n}\n"),
        Step::Stop(c) => format!("{pad}if {} {{ return s }}\n", c.text()),
        Step::When(c, a, b) if b.is_empty() => format!("{pad}if {} {{\n{}{pad}}}\n", c.text(), inner(a)),
        Step::When(c, a, b) => format!("{pad}if {} {{\n{}{pad}}} else {{\n{}{pad}}}\n", c.text(), inner(a), inner(b)),
        Step::Match(t, arms, rest) => {
            let arm = |(low, high, steps): &(i128, i128, Vec<Step>)| {
                let of = if low == high { low.to_string() } else { format!("{low}..={high}") };
                format!("{pad}    {of} => {{\n{}{pad}    }}\n", texts(steps, types, indent + 2))
            };
            format!("{pad}match {} {{\n{}{pad}    _ => {{\n{}{pad}    }}\n{pad}}}\n", t.text(), arms.iter().map(arm).collect::<String>(), texts(rest, types, indent + 2))
        }
        Step::Turns(k, n, steps) => format!("{pad}for v{k} in 0..{n}usize {{\n{}{pad}}}\n", inner(steps)),
        Step::Fill(f) => {
            let (l, at, ty) = (f.list, f.at, f.ty.name());
            let before = f.before.as_ref().map_or(String::new(), |c| format!("{pad}    if {} {{ break }}\n", c.text()));
            let seen = f.seen.as_ref().map_or(String::new(), |t| format!("{pad}    s = s *% 31 +% (kept{l}[{}] as u64)\n", t.text()));
            format!(
                "{pad}var kept{l} = [0{ty}; {}]\n{pad}var v{at} = 0usize\n{pad}loop {{\n{before}{pad}    kept{l}[v{at}] = {}\n{seen}{pad}    v{at} += {}\n{pad}    if {} {{ break }}\n{pad}}}\n{pad}for x in kept{l} {{ s = s *% 31 +% (x as u64) }}\n",
                f.len,
                f.put.text(),
                f.by,
                f.after.text()
            )
        }
    };
    steps.iter().map(one).collect()
}

impl Run<'_> {
    fn mix(&mut self, x: i128) {
        self.sum = self.sum.wrapping_mul(31).wrapping_add(x as u64);
    }
    fn go(&mut self, steps: &[Step]) -> Result<bool, TrapCode> {
        for step in steps {
            let goes_on = match step {
                Step::Let(k, t) | Step::Set(k, t) => {
                    self.names[*k] = t.value(self)?;
                    true
                }
                Step::Mix(t) => {
                    let x = t.value(self)?;
                    self.mix(x);
                    true
                }
                Step::Tag(n) => {
                    self.mix(*n as i128);
                    true
                }
                Step::Stop(c) => !c.holds(self)?,
                Step::When(c, a, b) => {
                    let steps = if c.holds(self)? { a } else { b };
                    self.go(steps)?
                }
                Step::Match(t, arms, rest) => {
                    let x = t.value(self)?;
                    self.go(arms.iter().find(|a| (a.0..=a.1).contains(&x)).map_or(rest, |a| &a.2))?
                }
                Step::Turns(k, n, steps) => {
                    for i in 0..*n {
                        self.names[*k] = i as i128;
                        if !self.go(steps)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                Step::Fill(f) => {
                    let mut kept = vec![0; f.len];
                    self.names[f.at] = 0;
                    loop {
                        if let Some(c) = &f.before
                            && c.holds(self)?
                        {
                            break;
                        }
                        let x = f.put.value(self)?;
                        *kept.get_mut(self.names[f.at] as usize).ok_or(TrapCode::Bounds)? = x;
                        if let Some(t) = &f.seen {
                            let at = t.value(self)?;
                            self.mix(*kept.get(at as usize).ok_or(TrapCode::Bounds)?);
                        }
                        self.names[f.at] += f.by as i128;
                        if f.after.holds(self)? {
                            break;
                        }
                    }
                    kept.into_iter().for_each(|x| self.mix(x));
                    true
                }
            };
            if !goes_on {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn corner(d: &mut Dice, ty: IntTy) -> i128 {
    let near = d.between(0, 2) as i128;
    let x = match d.below(9) {
        0 | 1 => near,
        2 | 3 => ty.max() - near,
        4 => ty.min() + near,
        5 => (ty.max() + 1) / 2 + near - 1,
        6 => (1 << d.below(ty.bits() as usize)) + near - 1,
        7 => -1 - near,
        _ => d.between(3, 200) as i128,
    };
    ty.wrap(x)
}

impl Draw {
    fn ty(&mut self) -> IntTy {
        IntTy::ALL[self.d.weighted(&[14, 16, 14, 16, 8, 12, 8, 6, 8, 2])]
    }
    fn number(&mut self, ty: IntTy) -> i128 {
        let x = if !self.numbers.is_empty() && self.d.chance(30) {
            let near = self.d.between(0, 2) as i128 - 1;
            ty.wrap(self.d.pick(&self.numbers) + near)
        } else {
            corner(&mut self.d, ty)
        };
        self.numbers.push(x);
        x
    }
    fn declare(&mut self, ty: IntTy, changes: bool) -> usize {
        self.types.push(ty);
        self.changes.push(changes);
        self.sources.push(vec![]);
        self.types.len() - 1
    }
    fn name(&mut self) -> usize {
        let known: Vec<usize> = self.focus.iter().copied().filter(|k| self.visible.contains(k)).collect();
        if !known.is_empty() && self.d.chance(45) {
            return self.d.pick(&known);
        }
        let n = self.visible.len();
        let k = if self.d.chance(45) { n - 1 - self.d.below(n.min(3)) } else { self.d.below(n) };
        self.visible[k]
    }
    fn some_name(&mut self, ty: IntTy) -> Term {
        let alike: Vec<usize> = self.visible.iter().copied().filter(|k| self.types[*k] == ty).collect();
        if !alike.is_empty() && self.d.chance(80) {
            return Term::Name(self.d.pick(&alike));
        }
        let k = self.name();
        if self.types[k] == ty { Term::Name(k) } else { Term::As(ty, Box::new(Term::Name(k))) }
    }
    fn term(&mut self, ty: IntTy, depth: usize) -> Term {
        if depth == 0 || self.d.chance(20) {
            return self.some_name(ty);
        }
        match self.d.below(100) {
            0..=6 => {
                let c = self.test(0);
                let a = self.term(ty, depth - 1);
                let b = if self.d.chance(50) { Term::Number(ty, self.number(ty)) } else { self.term(ty, depth - 1) };
                return Term::Pick(Box::new(c), Box::new(a), Box::new(b));
            }
            7..=16 => {
                let other = self.ty();
                if other != ty {
                    return Term::As(ty, Box::new(self.term(other, depth - 1)));
                }
            }
            17..=24 => {
                let a = Box::new(self.term(ty, depth - 1));
                let b = Box::new(if self.d.chance(60) { Term::Number(ty, self.number(ty)) } else { self.term(ty, depth - 1) });
                return if self.d.chance(50) { Term::Less(a, b) } else { Term::More(a, b) };
            }
            _ => {}
        }
        use BinOp::*;
        let op = self.d.pick(&[Add, Add, Sub, Sub, Sub, Sub, Mul, WrapAdd, WrapAdd, WrapSub, WrapSub, WrapMul, SatAdd, SatSub, Div, Rem, And, And, Or, Xor, Shl, Shr, MaskShl, MaskShr]);
        let a = self.term(ty, depth - 1);
        let b = match op {
            Shl | Shr => Term::Number(ty, self.d.below(ty.bits() as usize) as i128),
            Div | Rem => {
                let x = self.number(ty);
                Term::Number(ty, if x == 0 { 3 } else { x })
            }
            _ if self.d.chance(55) => Term::Number(ty, self.number(ty)),
            _ => self.term(ty, depth - 1),
        };
        let turned = matches!(op, Add | Sub | Mul | WrapSub | SatSub) && self.d.chance(20);
        let (a, b) = if turned { (b, a) } else { (a, b) };
        Term::Two(ty, op, Box::new(a), Box::new(b))
    }
    fn test(&mut self, depth: usize) -> Test {
        if depth > 0 && self.d.chance(25) {
            let a = Box::new(self.test(depth - 1));
            let b = Box::new(self.test(depth - 1));
            return match self.d.below(5) {
                0 | 1 => Test::Both(a, b),
                2 | 3 => Test::Either(a, b),
                _ => Test::Not(a),
            };
        }
        let k = self.name();
        self.focus = self.sources[k].iter().copied().chain([k]).collect();
        let ty = self.types[k];
        let a = if self.d.chance(65) { Term::Name(k) } else { self.term(ty, 1) };
        let b = if self.d.chance(70) { Term::Number(ty, self.number(ty)) } else { self.some_name(ty) };
        Test::Is(self.d.pick(&COMPARISONS), a, b)
    }
    fn steps(&mut self, count: usize, depth: usize) -> Vec<Step> {
        let known = self.visible.len();
        let mut steps: Vec<Step> = (0..count).map(|_| self.step(depth)).collect();
        if self.d.chance(40) {
            steps.push(Step::Tag(self.d.between(1, 999) as u64));
        }
        self.visible.truncate(known);
        steps
    }
    fn few(&mut self, depth: usize) -> Vec<Step> {
        let count = self.d.between(1, 3);
        self.steps(count, depth - 1)
    }
    fn step(&mut self, depth: usize) -> Step {
        let changing: Vec<usize> = self.visible.iter().copied().filter(|k| self.changes[*k]).collect();
        match self.d.weighted(&[26, 12, 12, 8, 4, 26, 6, 5, 8]) {
            1 if !changing.is_empty() => {
                let k = self.d.pick(&changing);
                Step::Set(k, self.term(self.types[k], 2))
            }
            2 => {
                let ty = self.ty();
                Step::Mix(self.term(ty, 2))
            }
            3 => Step::Tag(self.d.between(1, 999) as u64),
            4 => Step::Stop(self.test(1)),
            5 if depth > 0 => {
                let c = self.test(1);
                let a = self.few(depth);
                let b = if self.d.chance(50) { self.few(depth) } else { vec![] };
                Step::When(c, a, b)
            }
            6 if depth > 0 => {
                let ty = self.ty();
                let t = self.term(ty, 1);
                let arms = (0..self.d.between(1, 4)).map(|_| {
                    let (a, b) = (self.number(ty), self.number(ty));
                    let (a, b) = if self.d.chance(40) { (a, a) } else { (a.min(b), a.max(b)) };
                    (a, b, self.few(depth))
                });
                let arms = arms.collect();
                Step::Match(t, arms, self.few(depth))
            }
            7 if depth > 0 => {
                let k = self.declare(IntTy::Usize, false);
                self.visible.push(k);
                let n = self.d.between(1, 6);
                let steps = self.few(depth);
                self.visible.pop();
                Step::Turns(k, n, steps)
            }
            8 if depth > 0 => self.fill(),
            _ => {
                let ty = if self.d.chance(60) { self.types[self.visible[self.visible.len() - 1]] } else { self.ty() };
                let t = self.term(ty, 2);
                let k = self.declare(ty, true);
                self.visible.push(k);
                t.names(&mut self.sources[k]);
                self.focus = vec![k];
                Step::Let(k, t)
            }
        }
    }
    fn fill(&mut self) -> Step {
        let ty = self.ty();
        let at = self.declare(IntTy::Usize, false);
        let len = self.d.between(1, 8);
        self.visible.push(at);
        let leaves = |g: &mut Draw| {
            if g.d.chance(65) {
                let item = Term::Item(Box::new(Term::Name(at)));
                let b = Term::Number(IntTy::U8, g.d.below(3) as i128);
                Test::Is(g.d.pick(&COMPARISONS), item, b)
            } else {
                let b = Term::Number(IntTy::Usize, g.d.between(0, len + 1) as i128);
                Test::Is(g.d.pick(&[BinOp::Ge, BinOp::Gt, BinOp::Eq]), Term::Name(at), b)
            }
        };
        let before = if self.d.chance(30) { Some(leaves(self)) } else { None };
        let after = leaves(self);
        let put = if self.d.chance(30) { Term::Two(ty, BinOp::WrapAdd, Box::new(Term::As(ty, Box::new(Term::Item(Box::new(Term::Name(at)))))), Box::new(self.some_name(ty))) } else { self.term(ty, 1) };
        let seen = self.d.chance(20).then(|| if self.d.chance(50) { Term::Name(at) } else { Term::Number(IntTy::Usize, self.d.below(len) as i128) });
        self.visible.pop();
        Step::Fill(Box::new(Slot { ty, len, list: at, at, before, put, seen, by: if self.d.chance(85) { 1 } else { 2 }, after }))
    }
}

struct Case {
    given: [i128; GIVEN],
    list: usize,
}

struct Function {
    types: Vec<IntTy>,
    steps: Vec<Step>,
    lists: Vec<Vec<i128>>,
    cases: Vec<Case>,
}

impl Function {
    fn run(&self, given: &[i128], list: usize) -> Result<u64, TrapCode> {
        let mut r = Run { names: vec![0; self.types.len()], xs: &self.lists[list], sum: 0 };
        r.names[..GIVEN].copy_from_slice(given);
        r.go(&self.steps)?;
        Ok(r.sum)
    }
    fn drawn(seed: u64) -> Function {
        let mut g = Draw { d: Dice::new(seed ^ 0x51c6_e03d), types: vec![], changes: vec![], visible: vec![], numbers: vec![], sources: vec![], focus: vec![] };
        let may_stop = g.d.chance(15);
        loop {
            (g.types, g.changes, g.visible, g.numbers) = (vec![], vec![], vec![], vec![]);
            (g.sources, g.focus) = (vec![], vec![]);
            let first = g.ty();
            for k in 0..GIVEN {
                let ty = if k > 0 && g.d.chance(50) { first } else { g.ty() };
                let k = g.declare(ty, false);
                g.visible.push(k);
            }
            let count = g.d.between(3, 8);
            let mut steps: Vec<Step> = (0..count).map(|_| g.step(3)).collect();
            steps.extend(g.visible[GIVEN..].iter().map(|k| Step::Mix(Term::Name(*k))));
            let lists = (0..LISTS).map(|_| (0..LENGTH).map(|_| g.d.weighted(&[20, 60, 20]) as i128).collect()).collect();
            let mut f = Function { types: g.types.clone(), steps, lists, cases: vec![] };
            let mut stopping = None;
            for _ in 0..TRIES {
                let mut given = [0; GIVEN];
                for (k, x) in given.iter_mut().enumerate() {
                    *x = g.number(f.types[k]);
                }
                let case = Case { given, list: g.d.below(LISTS) };
                if f.run(&case.given, case.list).is_err() {
                    stopping = Some(case);
                } else if f.cases.len() < CASES {
                    f.cases.push(case);
                }
            }
            if f.cases.len() >= 3 {
                if may_stop {
                    f.cases.extend(stopping);
                }
                return f;
            }
        }
    }
}

pub fn helper(seed: u64) -> Helper {
    let f = Function::drawn(seed);
    let name = format!("corners_{seed}");
    let apart = if seed % 5 > 0 { "@noinline\n" } else { "" };
    let given: String = (0..GIVEN).map(|k| format!("v{k}: {}, ", f.types[k].name())).collect();
    let lists: Vec<String> = f.lists.iter().map(|l| format!("[{}]", l.iter().map(|x| format!("{x}u8")).collect::<Vec<_>>().join(", "))).collect();
    let cases: Vec<String> = f.cases.iter().map(|c| format!("({}{})", c.given.iter().zip(&f.types).map(|(x, ty)| format!("{x}{}, ", ty.name())).collect::<String>(), c.list)).collect();
    let last: String = (0..GIVEN).map(|k| format!("(start >> {}) as {}, ", 8 * k, f.types[k].name())).collect();
    let text = format!(
        "{apart}fn on_{name}({given}xs: [u8]) -> u64 {{\n    var s = 0u64\n{}    s\n}}\n\n\
         fn {name}(start: u64) -> u64 {{\n    let lists = [{}]\n    var s = 0u64\n    \
         for (a, b, c, k) in [{}] {{ s = s *% 31 +% on_{name}(a, b, c, lists[k]) }}\n    \
         s *% 31 +% on_{name}({last}lists[(start % {LISTS}) as usize])\n}}",
        texts(&f.steps, &f.types, 1),
        lists.join(", "),
        cases.join(", ")
    );
    Helper {
        text,
        name,
        params: || vec![(Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: false,
        run: Box::new(move |v| {
            let start = v[0].int() as u64;
            let mut sum = 0u64;
            let mut mix = |x: u64| sum = sum.wrapping_mul(31).wrapping_add(x);
            for case in &f.cases {
                mix(f.run(&case.given, case.list)?);
            }
            let last: Vec<i128> = (0..GIVEN).map(|k| f.types[k].wrap((start >> (8 * k)) as i128)).collect();
            mix(f.run(&last, (start % LISTS as u64) as usize)?);
            Ok(Value::Int(sum as i128))
        }),
    }
}
