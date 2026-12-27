use super::{Binding, Grow};
use super::scope::{Bind, State};
use crate::helpers::helper;
use crate::model::tree::*;
use crate::model::walk::{Uses, never};
use std::rc::Rc;

const LARGE: i128 = 4500;

pub fn node(ty: &Ty, kind: Kind) -> Expr {
    Expr { ty: ty.clone(), kind }
}
fn tail(e: Expr) -> Block {
    Block { stmts: vec![], tail: Some(Box::new(e)) }
}
pub fn read(e: Expr) -> Arg {
    Arg::Read(if let Kind::Moved(l) = e.kind { node(&e.ty, Kind::Local(l)) } else { e })
}
pub fn std(f: Std, ty: &Ty, args: Vec<Arg>) -> Expr {
    node(ty, Kind::Std(f, args))
}

const TEXTS: [&str; 14] = ["", "a", "dream", "x y", "\"quoted\"", "tab\there", "héllo", "{braces}", "line\nbreak", "ABC", "42", "-7", "ünï¢öde ☃ 𝄞", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"];
const CHARS: [char; 10] = ['a', 'Z', '0', ' ', '\n', '\'', '\\', 'é', '☃', '𝄞'];

impl Grow {
    pub fn literal(&mut self, t: IntTy) -> i128 {
        let near = |d: &mut crate::dice::Dice, x: i128, by: usize| (x + d.below(2 * by + 1) as i128 - by as i128).clamp(t.min(), t.max());
        match self.d.weighted(&[50, 14, 6, 6, 10, 6]) {
            0 => (self.d.below(12) as i128).min(t.max()),
            1 => near(&mut self.d, 0, 40),
            2 => near(&mut self.d, t.max(), 2),
            3 => near(&mut self.d, t.min(), 2),
            4 => {
                let k = self.d.below(t.bits() as usize);
                near(&mut self.d, 1 << k, 1)
            }
            _ => t.wrap(self.d.any() as i128),
        }
    }
    pub fn text(&mut self) -> String {
        self.d.pick(&TEXTS).to_owned()
    }

    fn annotated(&mut self, ty: &Ty, init: Expr) -> Expr {
        let init = if self.p.views(ty) && Uses::has_temporaries(&init) { self.simplest(ty, true) } else { init };
        let l = self.declare(ty, Bind::Let, vec![]);
        self.f.visible.pop();
        let kind = if self.p.copies(ty) { Kind::Local(l) } else { Kind::Moved(l) };
        let stmts = vec![Stmt::Let { pat: Pat::Bind(l), ty: Some(ty.clone()), init, mutable: false, otherwise: None }];
        node(ty, Kind::Block(Block { stmts, tail: Some(Box::new(node(ty, kind))) }))
    }

    pub fn seen(&mut self, e: Expr) -> Expr {
        let as_view = matches!(e.ty, Ty::Array(..) | Ty::Vec(_) | Ty::Slice(_) | Ty::Text);
        let place = matches!(e.kind, Kind::Local(_) | Kind::Moved(_) | Kind::Const(_) | Kind::Field(..) | Kind::Index(..) | Kind::List(_));
        let ty = e.ty.clone();
        if as_view && !place { self.annotated(&ty, e) } else { e }
    }

    pub fn simplest(&mut self, ty: &Ty, demand: bool) -> Expr {
        let undecided = match ty {
            Ty::Option(_) | Ty::Result(..) | Ty::Vec(_) | Ty::Map(..) | Ty::Slice(_) => true,
            Ty::Named(_, args) => !args.is_empty(),
            _ => false,
        };
        if undecided && !demand {
            let init = self.simplest(ty, true);
            return self.annotated(ty, init);
        }
        node(
            ty,
            match ty {
                Ty::Int(_) => Kind::Int(0, !demand),
                Ty::Bool => Kind::Bool(false),
                Ty::Char => Kind::Char('a' as u32),
                Ty::Float | Ty::Single => Kind::Float(0),
                Ty::Str => Kind::Str(String::new()),
                Ty::Text => Kind::Std(Std::ToText, vec![read(node(&Ty::Str, Kind::Str("t".into())))]),
                Ty::Unit => Kind::Unit,
                Ty::Tuple(ts) => Kind::Tuple(ts.iter().map(|t| self.simplest(t, demand)).collect()),
                Ty::Array(t, n) => {
                    if self.p.copies(t) {
                        Kind::Repeated(Box::new(self.simplest(t, demand)), *n)
                    } else {
                        Kind::List((0..*n).map(|_| self.simplest(t, demand)).collect())
                    }
                }
                Ty::Vec(_) | Ty::Slice(_) => Kind::List(vec![]),
                Ty::Option(_) => Kind::None,
                Ty::Result(t, _) => Kind::Ok(Box::new(self.simplest(t, true))),
                Ty::Map(..) => Kind::EmptyMap,
                Ty::Named(id, args) => {
                    let fields: Vec<(Ty, bool)> = match &self.p.types[*id].body {
                        Body::Struct(fields) => fields.iter().map(|f| (f.ty.clone(), args.is_empty())).collect(),
                        Body::Enum(variants) => variants[0].fields.iter().map(|t| (t.clone(), true)).collect(),
                    };
                    let es: Vec<Expr> = fields.iter().map(|(t, d)| self.simplest(&t.substitute(args), *d || demand)).collect();
                    if let Body::Struct(_) = self.p.types[*id].body { Kind::Struct(es.into_iter().enumerate().collect(), None) } else { Kind::Variant(0, es) }
                }
                Ty::Param(i) => {
                    let places = self.paths(false, &|t| *t == Ty::Param(*i));
                    return self.place(places.first().expect("a parameter of every generic type stays readable"));
                }
                Ty::Callback(..) | Ty::This => panic!("closures and `Self` are not values here"),
            },
        )
    }

    pub fn read(&mut self, ty: &Ty, demand: bool, d: usize) -> Expr {
        if self.d.chance(if d == 0 { 90 } else { 65 }) {
            let mut places = self.paths(false, &|t| t == ty);
            if matches!(ty, Ty::Slice(_)) {
                return self.slice(ty, d);
            }
            if places.len() > 6 && self.d.chance(50) {
                places.retain(|p| !p.steps.is_empty());
            }
            if let Some(p) = self.d.maybe(&places) {
                return self.place(&p);
            }
        }
        if let Ty::Slice(_) = ty {
            return self.slice(ty, d);
        }
        if !self.heapless(ty) {
            let places = self.paths(false, &|t| t == ty);
            if let Some(p) = self.d.maybe(&places) {
                return self.place(&p);
            }
        }
        self.own(ty, demand, d)
    }

    pub fn slice(&mut self, ty: &Ty, d: usize) -> Expr {
        let Ty::Slice(item) = ty else { panic!("only slices are sliced") };
        let places = self.paths(false, &|t| matches!(t, Ty::Vec(x) | Ty::Slice(x) | Ty::Array(x, _) if x == item));
        let Some(p) = self.d.maybe(&places) else {
            let n = if self.heapless(item) { self.d.between(1, 4) } else { 0 };
            let es: Vec<Expr> = self.made_parts(&vec![(**item).clone(); n], true, d.saturating_sub(1));
            return if es.is_empty() { self.simplest(ty, true) } else { node(ty, Kind::List(es)) };
        };
        let base = self.place(&p);
        let base = if self.d.chance(65) { base } else { self.part_of(base, ty) };
        Expr { ty: if let Kind::Slice(..) = base.kind { ty.clone() } else { base.ty.clone() }, kind: base.kind }
    }

    pub fn part_of(&mut self, base: Expr, ty: &Ty) -> Expr {
        let most = if let Ty::Array(_, n) = base.ty { n } else { 2 };
        let from = self.d.below(most + 1);
        let to = self.d.between(from, most);
        let bound = |n: usize| Some(Box::new(node(&Ty::USIZE, Kind::Int(n as i128, false))));
        let (a, b, inclusive) = match self.d.below(4) {
            0 => (bound(from), None, false),
            1 => (None, bound(to), false),
            2 if to > from => (bound(from), bound(to - 1), true),
            _ => (bound(from), bound(to), false),
        };
        node(ty, Kind::Slice(Box::new(base), a, b, inclusive))
    }

    pub fn heapless(&self, ty: &Ty) -> bool {
        self.f.effects.alloc || self.p.copies(ty)
    }

    fn undecided(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Option(_) | Ty::Result(..) | Ty::Vec(_) | Ty::Map(..) | Ty::Slice(_) => true,
            Ty::Named(_, args) => !args.is_empty(),
            Ty::Tuple(ts) => ts.iter().any(|t| self.undecided(t)),
            Ty::Array(t, _) => self.undecided(t),
            _ => false,
        }
    }

    pub fn own(&mut self, ty: &Ty, demand: bool, d: usize) -> Expr {
        if demand || !self.undecided(ty) {
            return self.made(ty, demand, d);
        }
        let e = self.made(ty, true, d);
        if matches!(e.kind, Kind::Local(_) | Kind::Moved(_) | Kind::Const(_) | Kind::Field(..) | Kind::Index(..) | Kind::Clone(_) | Kind::Call(_, _, Handle::Plain | Handle::Question | Handle::Convert(_))) { e } else { self.annotated(ty, e) }
    }

    fn made(&mut self, ty: &Ty, demand: bool, d: usize) -> Expr {
        if let Ty::Slice(_) = ty {
            return self.slice(ty, d);
        }
        self.f.budget = self.f.budget.saturating_sub(1);
        if d == 0 || self.f.budget == 0 {
            return self.leaf(ty, demand);
        }
        for _ in 0..4 {
            let made = match self.d.weighted(&[22, 16, 8, 7, 4, 5, 44, 1, if self.f.effects.io { 7 } else { 0 }, 5, 3]) {
                0 => Some(self.leaf(ty, demand)),
                1 => self.call(ty, demand, d - 1),
                2 => Some(self.choose(ty, demand, d - 1)),
                3 => self.pick_arm(ty, demand, d - 1),
                4 if !self.p.views(ty) => Some(self.inner_block(ty, demand, d - 1)),
                5 => self.fallback(ty, demand, d - 1),
                7 => self.replaced(ty),
                8 => self.tasks(ty, demand, d - 1),
                9 => self.held(ty, demand, d - 1),
                10 => self.looping(ty, demand, d - 1),
                _ => self.special(ty, demand, d - 1),
            };
            if let Some(e) = made
                && !never(&e)
            {
                return e;
            }
        }
        self.leaf(ty, demand)
    }

    pub fn leaf(&mut self, ty: &Ty, demand: bool) -> Expr {
        let copy = self.p.copies(ty);
        if self.d.chance(if matches!(ty, Ty::Int(_)) { 65 } else { 55 }) {
            if copy {
                if let Some(p) = { let all = self.paths(false, &|t| t == ty); self.d.maybe(&all) } {
                    return self.place(&p);
                }
                let consts: Vec<usize> = (0..self.p.consts.len()).filter(|c| self.p.consts[*c].ty == *ty).collect();
                if let Some(c) = self.d.maybe(&consts) {
                    return node(ty, Kind::Const(c));
                }
            } else {
                let whole: Vec<usize> = self.f.visible.iter().copied().filter(|l| self.f.locals[*l].ty == *ty && self.movable(*l)).collect();
                if self.d.chance(40)
                    && let Some(l) = self.d.maybe(&whole)
                {
                    return self.taken(l);
                }
                if self.f.effects.alloc
                    && let Some(p) = { let all = self.paths(false, &|t| t == ty); self.d.maybe(&all) }
                {
                    let place = self.place(&p);
                    return node(ty, Kind::Clone(Box::new(place)));
                }
            }
        }
        match ty {
            Ty::Int(t) => {
                let x = self.literal(*t);
                node(ty, Kind::Int(x, !demand || self.d.chance(10)))
            }
            Ty::Bool => node(ty, Kind::Bool(self.d.chance(50))),
            Ty::Char => node(ty, Kind::Char(self.d.pick(&CHARS) as u32)),
            Ty::Float => node(ty, Kind::Float(self.float().to_bits())),
            Ty::Single => {
                let x = Some(self.float() as f32).filter(|x| x.is_finite()).unwrap_or(f32::MAX);
                node(ty, Kind::Float((x as f64).to_bits()))
            }
            Ty::Str => node(ty, Kind::Str(self.text())),
            Ty::Text if self.d.chance(80) => {
                let s = self.text();
                std(Std::ToText, ty, vec![read(node(&Ty::Str, Kind::Str(s)))])
            }
            Ty::Tuple(ts) => node(ty, Kind::Tuple(self.leaves(ts.iter(), demand))),
            Ty::Option(t) if demand && self.d.chance(70) => node(ty, Kind::Some(Box::new(self.leaf(t, true)))),
            Ty::Vec(t) if demand => {
                let n = self.d.below(4);
                node(ty, Kind::List(self.leaves((0..n).map(|_| &**t), true)))
            }
            Ty::Array(t, n) if self.d.chance(60) => node(ty, Kind::List(self.leaves((0..*n).map(|_| &**t), demand))),
            Ty::Named(id, args) if args.is_empty() || demand => self.built(*id, args, ty, demand, 0),
            _ => self.simplest(ty, demand),
        }
    }

    fn leaves<'a>(&mut self, tys: impl Iterator<Item = &'a Ty>, demand: bool) -> Vec<Expr> {
        let mut all: Vec<Expr> = tys.map(|t| self.leaf(t, demand)).collect();
        self.in_order(&mut all, demand, true);
        all
    }

    pub fn float_ty(&mut self) -> Ty {
        if self.d.chance(40) { Ty::Single } else { Ty::Float }
    }
    fn float(&mut self) -> f64 {
        match self.d.below(6) {
            0 => self.d.below(20) as f64,
            1 => -(self.d.below(100) as f64) / 8.0,
            2 => 0.1 * self.d.below(50) as f64,
            3 => self.d.pick(&[1e300, 1e-300, 4294967296.5, 9.007199254740993e15, 1.7976931348623157e308, 5e-324]),
            _ => self.d.below(1000) as f64 / 16.0,
        }
    }

    pub fn built(&mut self, id: usize, args: &[Ty], ty: &Ty, demand: bool, d: usize) -> Expr {
        let given = args.is_empty() || demand;
        match &self.p.types[id].body {
            Body::Struct(fields) => {
                let tys: Vec<(Ty, bool)> = fields.iter().map(|f| (f.ty.substitute(args), f.default.is_some())).collect();
                let copies = self.p.copies(ty);
                let base = if copies && self.d.chance(15) { let all = self.paths(false, &|t| t == ty); self.d.maybe(&all) } else { None };
                let (mut given_fields, mut held) = (vec![], vec![]);
                let backwards = args.is_empty() && self.d.chance(20);
                let kept: Vec<usize> = base.iter().map(|p| p.root).collect();
                kept.iter().for_each(|l| self.f.locals[*l].frozen += 1);
                for k in 0..tys.len() {
                    let i = if backwards { tys.len() - 1 - k } else { k };
                    let (t, default) = &tys[i];
                    if (*default || base.is_some()) && self.d.chance(50) {
                        continue;
                    }
                    given_fields.push((i, self.own_beside(&mut held, t, given, d)));
                }
                self.thaw(held);
                kept.iter().for_each(|l| self.f.locals[*l].frozen -= 1);
                let (fields, mut values): (Vec<usize>, Vec<Expr>) = given_fields.into_iter().unzip();
                self.in_order(&mut values, true, false);
                let given_fields: Vec<(usize, Expr)> = fields.into_iter().zip(values).collect();
                let omitted = tys.iter().enumerate().any(|(i, t)| !t.1 && !given_fields.iter().any(|g| g.0 == i));
                let base = base.filter(|p| omitted || self.readable(p.root)).map(|p| Box::new(self.place(&p)));
                node(ty, Kind::Struct(given_fields, base))
            }
            Body::Enum(variants) => {
                let n = self.d.below(variants.len());
                let tys: Vec<Ty> = variants[n].fields.iter().map(|t| t.substitute(args)).collect();
                if !given {
                    return self.simplest(ty, false);
                }
                node(ty, Kind::Variant(n, self.made_parts(&tys, true, d)))
            }
        }
    }

    pub fn condition(&mut self, d: usize) -> Expr {
        self.own(&Ty::Bool, true, d)
    }

    pub fn value_block(&mut self, ty: &Ty, demand: bool, d: usize) -> Block {
        self.scoped(|g| {
            let e = g.own(ty, demand, d);
            g.leaving(e, ty, demand)
        })
    }
    pub fn leaving(&mut self, e: Expr, ty: &Ty, demand: bool) -> Block {
        tail(self.surviving(e, ty, demand))
    }
    pub fn surviving(&mut self, e: Expr, ty: &Ty, demand: bool) -> Expr {
        if self.p.views(ty) {
            let block = self.f.block;
            if Uses::has_temporaries(&e) || self.origins(&e).iter().any(|l| self.f.locals[*l].block >= block) {
                return self.simplest(ty, demand);
            }
        }
        e
    }

    fn choose(&mut self, ty: &Ty, demand: bool, d: usize) -> Expr {
        let c = self.condition(d.min(2));
        let left = self.d.below(16);
        let way = |g: &mut Self, leaves: bool| match if leaves { g.scoped(|g| g.departure()) } else { None } {
            Some(s) => Block { stmts: vec![s], tail: None },
            None => g.value_block(ty, demand, d),
        };
        let a = way(self, left == 0);
        let b = way(self, left == 1);
        node(ty, Kind::If(Box::new(c), a, Some(b)))
    }

    fn looping(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        if self.p.views(ty) || self.mentions_param(ty) || self.f.calm > 0 {
            return None;
        }
        let count = self.int_ty();
        let number = |x| Box::new(node(&count, Kind::Int(x, false)));
        let start = self.d.between(0, 5) as i128;
        let e = node(ty, Kind::Block(self.scoped(|g| {
            let l = g.declare(&count, Bind::Var, vec![]);
            let local = node(&count, Kind::Local(l));
            let init = node(&count, Kind::Int(start, true));
            g.f.locals[l].frozen += 1;
            let e = g.looped(Some(ty), |g, label| {
                let last = g.scoped(|g| g.own(ty, true, 1));
                let over = node(&Ty::Bool, Kind::Binary(BinOp::Eq, Box::new(local.clone()), number(0)));
                let give = Block { stmts: vec![Stmt::Give(if g.d.chance(30) { label } else { None }, last)], tail: None };
                let mut body = g.then(2, d);
                body.stmts.insert(0, Stmt::Assign { place: local, op: Some(BinOp::Sub), value: *number(1) });
                body.stmts.insert(0, Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(over), give, None))));
                node(ty, Kind::LoopValue(body, label))
            });
            g.f.locals[l].frozen -= 1;
            Block { stmts: vec![Stmt::Let { pat: Pat::Bind(l), ty: None, init, mutable: true, otherwise: None }], tail: Some(Box::new(e)) }
        })));
        Some(if demand { e } else { self.annotated(ty, e) })
    }

    fn inner_block(&mut self, ty: &Ty, demand: bool, d: usize) -> Expr {
        let n = self.d.between(1, 2);
        let b = self.scoped(|g| {
            let mut stmts = vec![];
            g.stmts(&mut stmts, n, d);
            let e = g.own(ty, demand, d);
            Block { stmts, tail: Some(Box::new(e)) }
        });
        node(ty, Kind::Block(b))
    }

    pub fn taken_or_seen(&mut self, d: usize) -> (Expr, Vec<usize>, Binding) {
        let whole = |l: &usize| {
            let x = &self.f.locals[*l];
            matches!(x.ty, Ty::Option(_) | Ty::Result(..) | Ty::Named(..) | Ty::Tuple(_) | Ty::Array(..)) && self.movable(*l) && !self.p.copies(&x.ty) && !self.p.views(&x.ty) && !x.part_of_array
        };
        let all: Vec<usize> = self.f.visible.iter().copied().filter(whole).collect();
        if self.d.chance(30)
            && let Some(l) = self.d.maybe(&all)
        {
            return (self.taken(l), vec![], Binding::Takes);
        }
        let (e, origins, _) = self.subject(d);
        (e, origins, Binding::Views)
    }
    pub fn subject(&mut self, d: usize) -> (Expr, Vec<usize>, bool) {
        let interesting = |t: &Ty| matches!(t, Ty::Option(_) | Ty::Result(..) | Ty::Named(..) | Ty::Tuple(_) | Ty::Int(_) | Ty::Str | Ty::Char | Ty::Array(..) | Ty::Slice(_) | Ty::Bool);
        let mut places = self.paths(false, &|t| interesting(t) && !matches!(t, Ty::Named(id, _) if *id >= super::scope::HANDLER_STATE));
        places.retain(|p| !p.steps.is_empty() || !self.f.locals.get(p.root).is_some_and(|l| l.part_of_array));
        if self.d.chance(75)
            && let Some(p) = {
                let rich: Vec<_> = places.iter().filter(|p| matches!(p.ty, Ty::Option(_) | Ty::Result(..) | Ty::Named(..))).cloned().collect();
                if !rich.is_empty() && self.d.chance(60) { self.d.maybe(&rich) } else { self.d.maybe(&places) }
            }
        {
            let e = self.place(&p);
            let origins = self.origins(&e);
            return (e, origins, true);
        }
        let ty = self.any_ty(1, false);
        let ty = if interesting(&ty) { ty } else { ty.option() };
        let e = self.own(&ty, false, d);
        let origins = if self.p.views(&ty) { self.origins(&e) } else { vec![] };
        (e, origins, false)
    }

    fn pick_arm(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        let (e, origins, binding) = self.taken_or_seen(d.min(1));
        let subject = e.ty.clone();
        let arms = self.arms_of(&subject, &origins, binding, &mut |g| {
            if g.d.chance(6)
                && let Some(s) = g.scoped(|g| g.departure())
            {
                return Block { stmts: vec![s], tail: None };
            }
            let e = g.own(ty, demand, d);
            g.leaving(e, ty, demand)
        });
        Some(node(ty, Kind::Match(Box::new(e), arms)))
    }

    pub fn arms(&mut self, subject: &Ty, origins: &[usize], body: &mut dyn FnMut(&mut Self) -> Block) -> Vec<Arm> {
        self.arms_of(subject, origins, Binding::Views, body)
    }
    pub fn arms_of(&mut self, subject: &Ty, origins: &[usize], binding: Binding, body: &mut dyn FnMut(&mut Self) -> Block) -> Vec<Arm> {
        let mut arms = vec![];
        let mut open = true;
        let mut arm = |g: &mut Self, make: &mut dyn FnMut(&mut Self) -> (Pat, bool)| -> bool {
            g.scoped(|g| {
                let before = std::mem::replace(&mut g.binding, binding);
                let (pat, full) = make(g);
                g.binding = before;
                let guard = if g.d.chance(12) { Some(g.calmly(|g| g.condition(1))) } else { None };
                let full = full && guard.is_none();
                let body = body(g);
                arms.push(Arm { pat, guard, body: g.outliving_the_arm(body) });
                full
            })
        };
        let choices = match subject {
            Ty::Named(id, _) => match &self.p.types[*id].body {
                Body::Enum(variants) => variants.len(),
                Body::Struct(_) => 0,
            },
            Ty::Option(_) | Ty::Result(..) | Ty::Bool => 2,
            _ => 0,
        };
        if choices > 0 {
            let mut left: Vec<usize> = (0..choices).collect();
            let keep = if self.d.chance(75) { choices } else { self.d.between(1, choices) };
            let mut covered = 0;
            let mut kept = 0;
            while kept < keep {
                let together = if self.d.chance(25) { self.d.between(1, 3).min(keep - kept) } else { 1 };
                let ns: Vec<usize> = (0..together).map(|_| left.swap_remove(self.d.below(left.len()))).collect();
                kept += together;
                let full = arm(self, &mut |g| if let [n] = ns[..] { g.variant_pattern(subject, n, origins) } else { (g.variants_together(subject, &ns, origins), true) });
                covered += if full { together } else { 0 };
            }
            open = covered < choices;
        } else if let Some(many) = if self.d.chance(18) { self.many_patterns(subject) } else { None } {
            for p in many {
                arm(self, &mut |_| (p.clone(), false));
            }
        } else {
            let n = self.d.between(1, 3);
            for _ in 0..n {
                if arm(self, &mut |g| g.pattern(subject, origins, true, 2)) {
                    open = false;
                    break;
                }
            }
        }
        if open {
            self.scoped(|g| {
                let before = std::mem::replace(&mut g.binding, binding);
                let pat = if g.d.chance(70) { Pat::Wild } else { g.bound(subject, origins) };
                g.binding = before;
                let body = body(g);
                arms.push(Arm { pat, guard: None, body: g.outliving_the_arm(body) });
            });
        }
        arms
    }

    fn many_patterns(&mut self, ty: &Ty) -> Option<Vec<Pat>> {
        const WORDS: [&str; 12] = ["", "a", "b", "ab", "ac", "abc", "abd", "none", "nine", "zebra stripes", "zebra strides", "a word longer than sixteen"];
        let n = self.d.between(4, 9);
        Some(match ty {
            Ty::Int(t) => {
                let t = *t;
                let step = self.d.pick(&[1, 1, 2, 7, 40]);
                let mut at = if self.d.chance(60) { 0 } else { self.literal(t) };
                let mut all = vec![];
                while all.len() < n && at + 3 * step <= t.max() {
                    all.push(match self.d.below(5) {
                        0 => Pat::Range(at, at + step),
                        1 => Pat::Or(vec![Pat::Int(at), Pat::Range(at + 1, at + step)]),
                        _ => Pat::Int(at),
                    });
                    at += step + 1 + self.d.below(3) as i128;
                }
                for _ in 0..self.d.below(4) {
                    let (i, j) = (self.d.below(all.len().max(1)), self.d.below(all.len().max(1)));
                    if !all.is_empty() {
                        all.swap(i, j);
                    }
                }
                all
            }
            Ty::Str => {
                let first = self.d.below(WORDS.len());
                (first..first + n).map(|i| Pat::Str(WORDS[i * 5 % WORDS.len()].into())).collect()
            }
            Ty::Char => {
                let first = self.d.pick(&['0', 'a', 'x', '\u{fc}']) as u32;
                (0..n as u32).map(|i| Pat::Char(first + 2 * i)).collect()
            }
            _ => return None,
        })
    }

    fn outliving_the_arm(&mut self, mut body: Block) -> Block {
        let block = self.f.block;
        let ends = |g: &Self, l: usize| g.f.locals.get(l).is_some_and(|l| l.block >= block && l.origins.is_empty() && !g.p.views(&l.ty));
        if let Some(tail) = &mut body.tail
            && self.p.views(&tail.ty)
            && self.origins(tail).into_iter().any(|l| ends(self, l))
        {
            **tail = self.simplest(&tail.ty.clone(), false);
        }
        body
    }

    fn variant_pattern(&mut self, ty: &Ty, n: usize, origins: &[usize]) -> (Pat, bool) {
        match ty {
            Ty::Bool => (Pat::Bool(n == 1), true),
            Ty::Option(_) if n == 0 => (Pat::None, true),
            Ty::Option(t) => {
                let (p, full) = self.pattern(t, origins, true, 1);
                (Pat::Some(Box::new(p)), full)
            }
            Ty::Result(t, e) => {
                let (p, full) = self.pattern(if n == 0 { t } else { e }, origins, true, 1);
                (if n == 0 { Pat::Ok(Box::new(p)) } else { Pat::Err(Box::new(p)) }, full)
            }
            Ty::Named(id, args) => {
                let Body::Enum(variants) = &self.p.types[*id].body else { panic!("only enums have variants") };
                let tys: Vec<Ty> = variants[n].fields.iter().map(|t| t.substitute(args)).collect();
                let (ps, full) = self.patterns(&tys, origins, true, 1);
                (Pat::Variant(*id, n, ps), full)
            }
            _ => panic!("only enums have variants"),
        }
    }
    fn patterns(&mut self, tys: &[Ty], origins: &[usize], refutable: bool, d: usize) -> (Vec<Pat>, bool) {
        let mut full = true;
        let ps = tys.iter().map(|t| {
            let (p, f) = self.pattern(t, origins, refutable, d);
            full &= f;
            p
        });
        (ps.collect(), full)
    }

    pub fn pattern(&mut self, ty: &Ty, origins: &[usize], refutable: bool, d: usize) -> (Pat, bool) {
        if d == 0 || self.d.chance(45) {
            return if self.d.chance(20) { (Pat::Wild, true) } else { (self.bound(ty, origins), true) };
        }
        if refutable && self.binding == Binding::Views && self.d.chance(5) && matches!(ty, Ty::Option(_) | Ty::Result(..)) && (self.p.copies(ty) || !origins.is_empty()) {
            let l = self.declare(ty, Bind::View, origins.to_vec());
            let n = self.d.below(2);
            return (Pat::At(l, Box::new(self.variant_pattern(ty, n, origins).0)), false);
        }
        if refutable
            && self.d.chance(12)
            && let Some(p) = self.alternatives(ty, origins)
        {
            return (p, false);
        }
        match ty {
            Ty::Tuple(ts) => {
                let (ps, full) = self.patterns(ts, origins, refutable, d - 1);
                (Pat::Tuple(ps), full)
            }
            Ty::Named(id, args) => {
                if let Body::Struct(fields) = &self.p.types[*id].body {
                    let tys: Vec<Ty> = fields.iter().map(|f| f.ty.substitute(args)).collect();
                    let mut full = true;
                    let mut ps = vec![];
                    for (i, t) in tys.iter().enumerate() {
                        if self.d.chance(70) {
                            let (p, f) = self.pattern(t, origins, refutable, d - 1);
                            full &= f;
                            ps.push((i, p));
                        }
                    }
                    return (Pat::Struct(*id, ps), full);
                }
                if !refutable {
                    return (Pat::Wild, true);
                }
                let Body::Enum(variants) = &self.p.types[*id].body else { unreachable!() };
                let n = self.d.below(variants.len());
                (self.variant_pattern(ty, n, origins).0, false)
            }
            _ if !refutable => (self.bound(ty, origins), true),
            Ty::Option(_) | Ty::Result(..) | Ty::Bool => {
                let n = self.d.below(2);
                (self.variant_pattern(ty, n, origins).0, false)
            }
            Ty::Int(t) => {
                let t = *t;
                let one = self.literal(t);
                let p = match self.d.below(4) {
                    0 => Pat::Range(one, (one + self.d.below(200) as i128).min(t.max())),
                    1 => Pat::Or(vec![Pat::Int(one), Pat::Int(self.literal(t))]),
                    2 => {
                        let range = Pat::Range((one - 5).max(t.min()), one);
                        Pat::At(self.declare(ty, Bind::View, vec![]), Box::new(range))
                    }
                    _ => Pat::Int(one),
                };
                (p, false)
            }
            Ty::Char => (Pat::Char(self.d.pick(&CHARS) as u32), false),
            Ty::Str => (Pat::Str(self.text()), false),
            Ty::Slice(t) | Ty::Array(t, _) => {
                let most = if let Ty::Array(_, n) = ty { *n } else { 4 };
                let head = self.d.below(most.min(2) + 1);
                let back = self.d.below((most - head).min(1) + 1);
                let rest = if head + back < most || matches!(ty, Ty::Slice(_)) && self.d.chance(70) { Some(self.d.chance(50)) } else { None };
                let front: Vec<Pat> = (0..head).map(|_| self.pattern(t, origins, refutable, d - 1).0).collect();
                let slice = Ty::Slice(t.clone());
                let exclusive = self.binding != Binding::Views || origins.iter().any(|l| self.f.locals[*l].writable || *l == 0 && self.f.state.is_some());
                let rest = rest.map(|named| {
                    (named && !exclusive).then(|| {
                        let l = self.declare(&slice, Bind::View, origins.to_vec());
                        self.f.locals[l].part_of_array = matches!(ty, Ty::Array(..));
                        l
                    })
                });
                let last: Vec<Pat> = (0..back).map(|_| self.pattern(t, origins, refutable, d - 1).0).collect();
                (Pat::Sequence(front, rest, last), false)
            }
            _ => (self.bound(ty, origins), true),
        }
    }

    fn replaced(&mut self, ty: &Ty) -> Option<Expr> {
        let all = if self.p.views(ty) { vec![] } else { self.paths(true, &|t| t == ty) };
        let p = self.d.maybe(&all)?;
        let e = self.place(&p);
        let new = self.without(&[p.root], |g| g.calmly(|g| g.own(ty, true, 1)));
        self.changed(p.root);
        Some(std(Std::Replace, ty, vec![Arg::Mut(e), Arg::Move(new)]))
    }

    fn fallback(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        let wrapped = if self.p.shown(ty) && !self.p.views(ty) && self.d.chance(30) { self.any_error().map(|e| Ty::Result(Box::new(ty.clone()), Box::new(Ty::Named(e, vec![])))) } else { None };
        let wrapped = wrapped.unwrap_or(ty.clone().option());
        let e = self.own(&wrapped, false, d);
        if let Kind::None | Kind::Some(_) | Kind::Ok(_) | Kind::Err(_) = e.kind {
            return None;
        }
        let gives_up = matches!(self.f.ret, Some(Ty::Option(_))) && self.f.lambdas == 0 && self.f.region == 0 && self.f.calm == 0 && self.f.yields.is_none();
        if gives_up && matches!(e.ty, Ty::Option(_)) && self.d.chance(50) {
            return Some(node(ty, Kind::Propagate(Box::new(e))));
        }
        let other = self.value_block(ty, demand, d);
        Some(node(ty, Kind::ElseValue(Box::new(e), other)))
    }

    fn beside(&mut self, params: &[(Ty, Mode, bool)], origins: &[usize], ret: &Ty, d: usize) -> Rc<Lambda> {
        let quiet = Effects { alloc: self.f.effects.alloc, io: true, ..Effects::default() };
        let effects = std::mem::replace(&mut self.f.effects, quiet);
        let provided = std::mem::take(&mut self.f.provided);
        let all: Vec<usize> = (0..self.f.locals.len()).collect();
        let l = self.frozen(&all, |g| g.lambda(params, origins, false, Some(ret), d));
        (self.f.effects, self.f.provided) = (effects, provided);
        l
    }
    fn held(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        if self.p.views(ty) || self.mentions_param(ty) || self.f.calm > 0 || !demand && self.undecided(ty) {
            return None;
        }
        let around = self.f.locals.len();
        let movable: Vec<bool> = (0..around).map(|l| self.movable(l)).collect();
        let loops = std::mem::take(&mut self.f.loops);
        self.f.lambdas += 1;
        let n = self.d.below(3);
        let mut pointed_into: Vec<usize> = self.f.locals.iter().filter(|l| l.state == State::Live).flat_map(|l| l.origins.iter().copied()).filter(|l| *l < around).collect();
        pointed_into.sort();
        pointed_into.dedup();
        let body = self.frozen(&pointed_into, |g| {
            g.scoped(|g| {
                let mut stmts = vec![];
                let given: Vec<usize> = (0..around).filter(|l| g.movable(*l) && g.f.visible.contains(l) && g.heapless(&g.f.locals[*l].ty)).collect();
                if g.d.chance(60) && let Some(l) = g.d.maybe(&given) {
                    g.take_and_change(&mut stmts, l);
                }
                g.stmts(&mut stmts, n, d.min(1));
                let e = g.own(ty, false, d);
                Block { stmts, tail: Some(Box::new(g.surviving(e, ty, false))) }
            })
        });
        self.f.lambdas -= 1;
        self.f.loops = loops;
        let held = Rc::new(Lambda { params: vec![], body, annotated: false });
        let uses = Uses::of(&node(ty, Kind::Called { moves: false, varies: false, held: held.clone(), takes: vec![] }));
        let mut taken: Vec<usize> = uses.named.iter().copied().filter(|l| *l < around).collect();
        taken.sort();
        taken.dedup();
        let goes_along = |g: &Self, l: usize| !uses.changed.contains(&l) && !g.f.locals[l].part_of_array && (movable[l] && !pointed_into.contains(&l) || g.f.state.is_none() && g.p.copies(&g.f.locals[l].ty));
        let moves = self.f.effects.alloc && taken.iter().all(|l| goes_along(self, *l)) && self.d.chance(70);
        let takes: Vec<usize> = taken.into_iter().filter(|l| moves && movable[*l]).collect();
        takes.iter().for_each(|l| _ = self.taken(*l));
        Some(node(ty, Kind::Called { moves, varies: self.d.chance(60), held, takes }))
    }
    pub fn tasks(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        if self.p.views(ty) || self.mentions_param(ty) || !demand && self.undecided(ty) {
            return None;
        }
        match ty {
            Ty::Tuple(ts) if ts.len() == 2 && self.d.chance(70) => {
                let a = self.beside(&[], &[], &ts[0], d);
                let b = self.beside(&[], &[], &ts[1], d);
                Some(node(ty, Kind::Both(a, b)))
            }
            Ty::Vec(item) if self.f.effects.alloc && self.d.chance(60) => {
                let sequences = self.paths(false, &|t| matches!(t, Ty::Vec(x) | Ty::Array(x, _) | Ty::Slice(x) if !matches!(**x, Ty::Callback(..))));
                let p = self.d.maybe(&sequences)?;
                let (Ty::Vec(from) | Ty::Array(from, _) | Ty::Slice(from)) = p.ty.clone() else { unreachable!() };
                let e = self.place(&p);
                let origins = self.origins(&e);
                let limit = self.d.between(1, 3);
                let l = self.frozen(&origins, |g| g.beside(&[(*from, Mode::Read, true)], &origins, item, d));
                Some(node(ty, Kind::MapTasks(Box::new(e), limit, l)))
            }
            _ => {
                let l = self.beside(&[], &[], ty, d);
                let held = self.origins(&node(&Ty::Unit, Kind::Both(l.clone(), l.clone())));
                let loops = std::mem::take(&mut self.f.loops);
                self.f.lambdas += 1;
                let n = self.d.below(3);
                let held: Vec<usize> = held.into_iter().filter(|l| *l < self.f.locals.len()).collect();
                let b = self.frozen(&held, |g| g.body(n, d.min(1)));
                self.f.lambdas -= 1;
                self.f.loops = loops;
                Some(node(ty, Kind::Spawned(l, b)))
            }
        }
    }

    pub fn lambda(&mut self, params: &[(Ty, Mode, bool)], origins: &[usize], annotated: bool, ret: Option<&Ty>, d: usize) -> Rc<Lambda> {
        let loops = std::mem::take(&mut self.f.loops);
        let l = self.turning(|g| {
            g.f.lambdas += 1;
            let l = g.scoped(|g| {
                let mut all = vec![];
                for (ty, mode, view) in params {
                    let l = g.declare(ty, if *mode == Mode::Mut { Bind::Var } else { Bind::View }, if *view { origins.to_vec() } else { vec![] });
                    all.push((*mode, l, ty.clone()));
                }
                let mut stmts = vec![];
                if g.f.calm == 0 && g.d.chance(if ret.is_none() { 100 } else { 25 }) {
                    g.stmts(&mut stmts, 1, d.min(1));
                }
                let last = ret.map(|ty| {
                    let e = g.own(ty, false, d);
                    Box::new(g.surviving(e, ty, false))
                });
                Lambda { params: all, body: Block { stmts, tail: last }, annotated }
            });
            g.f.lambdas -= 1;
            l
        });
        self.f.loops = loops;
        Rc::new(l)
    }

    pub fn in_order(&mut self, items: &mut [Expr], demand: bool, viewed: bool) {
        let uses: Vec<Uses> = items.iter().map(Uses::of).collect();
        let roots: Vec<Vec<usize>> = uses.iter().map(|u| if viewed { self.origins_of(u) } else { u.named.iter().copied().collect() }).collect();
        for j in 1..items.len() {
            let clash = (0..j).any(|i| !matches!(items[i].ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single | Ty::Unit) && roots[i].iter().any(|l| uses[j].takes(*l)));
            if clash {
                items[j] = self.simplest(&items[j].ty.clone(), demand);
            }
        }
    }
    fn own_beside(&mut self, held: &mut Vec<usize>, ty: &Ty, demand: bool, d: usize) -> Expr {
        let e = self.own(ty, demand, d);
        if self.p.views(ty) {
            self.freeze(self.origins(&e), held);
        }
        e
    }
    fn freeze(&mut self, origins: Vec<usize>, held: &mut Vec<usize>) {
        let kept: Vec<usize> = origins.into_iter().filter(|l| *l < self.f.locals.len()).collect();
        kept.iter().for_each(|l| self.f.locals[*l].frozen += 1);
        held.extend(kept);
    }
    fn thaw(&mut self, held: Vec<usize>) {
        held.into_iter().for_each(|l| self.f.locals[l].frozen -= 1);
    }

    fn made_parts(&mut self, tys: &[Ty], demand: bool, d: usize) -> Vec<Expr> {
        let mut held = vec![];
        let mut all: Vec<Expr> = tys.iter().map(|t| self.own_beside(&mut held, t, demand, d)).collect();
        self.thaw(held);
        self.in_order(&mut all, demand, false);
        all
    }

    fn roots_of(&self, a: &Arg, u: &Uses) -> Vec<usize> {
        match a {
            Arg::Read(e) if !matches!(e.ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single | Ty::Unit) => self.origins_of(u),
            _ => u.named.iter().copied().collect(),
        }
    }
    fn untangled(&mut self, args: &mut [Arg]) {
        let uses: Vec<Uses> = args.iter().map(Uses::of_arg).collect();
        for i in 0..args.len() {
            let clash = |l: &usize| (0..args.len()).any(|j| j != i && uses[j].takes(*l));
            if !self.roots_of(&args[i], &uses[i]).iter().any(clash) {
                continue;
            }
            match &args[i] {
                Arg::Read(e) | Arg::Move(e) if uses[i].changed.is_empty() && uses[i].moved.is_empty() => {
                    let ty = e.ty.clone();
                    let slice = matches!(args[i], Arg::Read(_)) && !self.heapless(&ty);
                    if !slice {
                        let new = self.unplaced(&ty);
                        args[i] = if let Arg::Read(_) = args[i] { Arg::Read(new) } else { Arg::Move(new) };
                    }
                }
                _ => {}
            }
        }
    }
    fn unplaced(&mut self, ty: &Ty) -> Expr {
        self.simplest(ty, false)
    }
    fn tangled(&self, args: &[Arg]) -> bool {
        let uses: Vec<Uses> = args.iter().map(Uses::of_arg).collect();
        (0..args.len()).any(|i| (0..args.len()).any(|j| i != j && self.roots_of(&args[i], &uses[i]).iter().any(|l| uses[j].takes(*l))))
    }

    pub fn args(&mut self, params: &[(Mode, Ty)], method: bool, d: usize) -> Option<Vec<Arg>> {
        let mut exclusive = vec![];
        let mut places: Vec<Option<Expr>> = vec![];
        for (mode, ty) in params {
            if *mode != Mode::Mut {
                places.push(None);
                continue;
            }
            let fits = |t: &Ty| match (ty, t) {
                (Ty::Slice(x), Ty::Vec(y) | Ty::Array(y, _) | Ty::Slice(y)) => x == y,
                (a, b) => a == b,
            };
            let all: Vec<_> = {
                let origins = |l: usize| self.f.locals.get(l).map_or(&[][..], |l| &l.origins);
                let apart = |p: &super::scope::Path| exclusive.iter().all(|l| *l != p.root && !origins(p.root).contains(l) && !origins(*l).contains(&p.root));
                self.paths(true, &fits).into_iter().filter(apart).collect()
            };
            let p = self.d.maybe(&all)?;
            exclusive.push(p.root);
            let place = self.calmly(|g| g.place(&p));
            places.push(Some(if matches!(ty, Ty::Slice(_)) && self.d.chance(30) { self.part_of(place, ty) } else { place }));
        }
        let mut args = self.without(&exclusive, |g| g.available(params).then(|| g.values(params, places, method, d)))?;
        self.untangled(&mut args);
        if self.tangled(&args) {
            return None;
        }
        exclusive.into_iter().for_each(|l| self.changed(l));
        Some(args)
    }

    fn values(&mut self, params: &[(Mode, Ty)], places: Vec<Option<Expr>>, method: bool, d: usize) -> Vec<Arg> {
        let mut args = vec![];
        let mut held = vec![];
        for (i, ((mode, ty), place)) in params.iter().zip(places).enumerate() {
            args.push(match (mode, ty) {
                (Mode::Mut, _) => Arg::Mut(place.expect("a place was chosen")),
                (_, Ty::Callback(ps, r)) => {
                    let ps: Vec<(Ty, Mode, bool)> = ps.iter().map(|t| (t.clone(), Mode::Read, false)).collect();
                    let annotated = self.d.chance(30);
                    Arg::Lambda(self.lambda(&ps, &[], annotated, (**r != Ty::Unit).then_some(&**r), d.min(2)))
                }
                (Mode::Move, t) => Arg::Move(self.handing_over(|g| g.own(t, true, d))),
                (_, t) if method && i == 0 => Arg::Read(self.read(t, false, d)),
                (_, t) => Arg::Read(self.read_or_text(t, d)),
            });
            if let Some(a) = args.last().filter(|a| matches!(a, Arg::Lambda(_)) || self.p.views(ty)) {
                self.freeze(self.origins_of(&Uses::of_arg(a)), &mut held);
            }
        }
        self.thaw(held);
        args
    }

    fn read_or_text(&mut self, ty: &Ty, d: usize) -> Expr {
        if *ty == Ty::Str {
            if self.d.chance(30)
                && let Some(p) = { let all = self.paths(false, &|t| *t == Ty::Text); self.d.maybe(&all) }
            {
                return self.place(&p);
            }
            if self.d.chance(25) && (self.f.yields.is_none() || self.f.effects.alloc) {
                return node(ty, Kind::Text(self.pieces(d.min(1))));
            }
        }
        if !self.heapless(ty) {
            let places = self.paths(false, &|t| t == ty);
            if let Some(p) = self.d.maybe(&places) {
                return self.place(&p);
            }
        }
        let e = self.read(ty, true, d);
        match e.kind {
            Kind::Text(_) if *ty == Ty::Text => self.annotated(ty, e),
            Kind::Moved(l) => node(ty, Kind::Local(l)),
            _ => e,
        }
    }

    pub fn available(&self, params: &[(Mode, Ty)]) -> bool {
        params.iter().all(|(mode, ty)| match (mode, ty) {
            (Mode::Mut, _) | (_, Ty::Callback(..)) => true,
            (Mode::Read, Ty::Slice(t)) => self.heapless(t) || !self.paths(false, &|x| x == ty).is_empty(),
            (Mode::Read, t) => self.heapless(t) || !self.paths(false, &|x| x == t).is_empty(),
            (Mode::Move, t) => self.heapless(t),
        })
    }

    pub fn call(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        let mut callees: Vec<(Callee, Vec<(Mode, Ty)>, Ty, Option<usize>)> = vec![];
        let fails_as = |ty: &Ty, ret: &Ty, fails: Option<usize>| match (ty, fails) {
            (Ty::Result(t, e), Some(f)) => **t == *ret && **e == Ty::Named(f, vec![]),
            _ => false,
        };
        for i in 0..self.f.functions {
            let f = &self.p.functions[i];
            if f.yields || !self.allowed(&f.effects) {
                continue;
            }
            let (ret, fails, params) = (f.ret.clone(), f.effects.fails, f.params.iter().map(|p| (p.mode, p.ty.clone())).collect::<Vec<_>>());
            if f.generics.is_empty() {
                if ret == *ty || fails_as(ty, &ret, fails) {
                    callees.push((Callee::Function(i, vec![]), params, ret, fails));
                }
                continue;
            }
            let mut args = vec![None; f.generics.len()];
            if !unify(&ret, ty, &mut args) {
                continue;
            }
            let bounds = f.generics.clone();
            if let Some(args) = self.instantiate(&bounds, args) {
                callees.push((Callee::Function(i, args.clone()), params.iter().map(|(m, t)| (*m, t.substitute(&args))).collect(), ty.clone(), fails));
            }
        }
        for (k, o) in self.p.operators.iter().enumerate().take(self.f.operators) {
            if (if o.assigns { Ty::Unit } else { o.left.clone() }) == *ty && (!o.assigns || self.f.calm == 0) {
                let mode = if o.assigns { Mode::Mut } else { Mode::Read };
                callees.push((Callee::Operator(k), vec![(mode, o.left.clone()), (Mode::Read, o.right.clone())], ty.clone(), None));
            }
        }
        for s in self.f.provided.iter().chain(&self.f.effects.services).filter(|_| self.f.calm == 0) {
            for (m, method) in self.p.services[*s].methods.iter().enumerate() {
                if method.alloc && !self.f.effects.alloc {
                    continue;
                }
                if method.ret == *ty || fails_as(ty, &method.ret, method.fails) {
                    callees.push((Callee::Service(*s, m), method.params.iter().map(|t| (Mode::Read, t.clone())).collect(), method.ret.clone(), method.fails));
                }
            }
        }
        for h in self.p.helpers.clone() {
            let helper = helper(h);
            if (helper.ret)() == *ty && (!helper.allocates || self.f.effects.alloc) && self.f.functions > 0 {
                callees.push((Callee::Helper(h), (helper.params)(), ty.clone(), None));
            }
        }
        for l in self.f.visible.clone() {
            if let Ty::Callback(ps, r) = &self.f.locals[l].ty
                && **r == *ty
                && self.readable(l)
                && self.f.lambdas == 0
            {
                callees.push((Callee::Local(l), ps.iter().map(|t| (Mode::Read, t.clone())).collect(), ty.clone(), None));
            }
        }
        self.methods(ty, &mut callees);
        let picked = self.d.maybe(&callees)?;
        self.invoke(picked, ty, demand, d)
    }

    pub fn invoke(&mut self, (callee, params, ret, fails): (Callee, Vec<(Mode, Ty)>, Ty, Option<usize>), ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        if !self.available(&params) {
            return None;
        }
        let args = self.args(&params, matches!(callee, Callee::Method(..)), d)?;
        let passing = |a: &Arg| matches!(a, Arg::Read(e) if !matches!(e.ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single | Ty::Unit | Ty::Str | Ty::Slice(_)) && !matches!(e.kind, Kind::Local(_) | Kind::Field(..) | Kind::Index(..)));
        if self.p.views(&ret) && args.iter().any(|a| Uses::ends_with_the_statement(a) || passing(a)) {
            return None;
        }
        let Some(error) = fails else { return Some(node(ty, Kind::Call(callee, args, Handle::Plain))) };
        if ret != *ty {
            return Some(node(ty, Kind::Call(callee, args, Handle::Try)));
        }
        let error_ty = Ty::Named(error, vec![]);
        let handle = match self.d.below(4) {
            _ if self.f.effects.fails == Some(error) && self.f.lambdas == 0 && self.f.yields.is_none() && self.d.chance(40) => Handle::Question,
            _ if self.f.lambdas == 0
                && self.f.yields.is_none()
                && let Some(f) = self.p.froms.iter().position(|f| f.from == error && Some(f.to) == self.f.effects.fails)
                && self.d.chance(70) =>
            {
                Handle::Convert(f)
            }
            0 => Handle::Else(self.handled(ty, demand, d)),
            1 => self.scoped(|g| {
                let l = g.declare(&error_ty, Bind::View, vec![]);
                Handle::CatchAll(l, g.handled_apart(l, ty, demand, d))
            }),
            _ => {
                let first = self.f.locals.len();
                Handle::Catch(self.arms(&error_ty, &[], &mut |g| g.handled_apart(first, ty, demand, d)))
            }
        };
        Some(node(ty, Kind::Call(callee, args, handle)))
    }
    fn handled_apart(&mut self, first: usize, ty: &Ty, demand: bool, d: usize) -> Block {
        let mut b = self.handled(ty, demand, d);
        if self.p.views(ty)
            && let Some(e) = &mut b.tail
            && self.origins(e).iter().any(|l| *l >= first)
        {
            **e = self.simplest(ty, demand);
        }
        b
    }
    fn handled(&mut self, ty: &Ty, demand: bool, d: usize) -> Block {
        if self.d.chance(12)
            && let Some(s) = self.departure()
        {
            return Block { stmts: vec![s], tail: None };
        }
        if *ty == Ty::Unit {
            return self.scoped(|g| {
                let mut stmts = vec![];
                g.stmts(&mut stmts, 1, d.min(1));
                Block { stmts, tail: None }
            });
        }
        self.value_block(ty, demand, d)
    }

    fn methods(&mut self, ty: &Ty, callees: &mut Vec<(Callee, Vec<(Mode, Ty)>, Ty, Option<usize>)>) {
        for t in 0..self.f.traits + (self.f.own_methods > 0) as usize {
            let wanted: Vec<usize> = (0..self.p.traits[t].methods.len()).filter(|m| self.p.traits[t].methods[*m].ret == *ty && (t < self.f.traits || *m < self.f.own_methods)).collect();
            let Some(m) = self.d.maybe(&wanted) else { continue };
            let implementors: Vec<Ty> = self.p.impls.iter().filter(|i| i.of == t).map(|i| i.ty.clone()).collect();
            let own = t == self.f.traits;
            let fits = |x: &Ty| match x {
                Ty::This => own,
                Ty::Param(i) => self.f.bounds.get(*i).is_some_and(|b| b.traits >> t & 1 != 0),
                x => !own && implementors.contains(x),
            };
            let receivers = self.paths(false, &fits);
            let Some(p) = self.d.maybe(&receivers) else { continue };
            let mut params = vec![(Mode::Read, p.ty)];
            params.extend(self.p.traits[t].methods[m].params.iter().map(|t| (Mode::Read, t.clone())));
            callees.push((Callee::Method(t, m), params, ty.clone(), None));
        }
    }

    pub fn allowed(&self, e: &Effects) -> bool {
        (!e.alloc || self.f.effects.alloc) && (!e.io || self.f.effects.io) && (!e.out || self.f.effects.out && self.f.calm == 0) && (self.f.calm == 0 || e.services.is_empty()) && e.services.iter().all(|s| self.f.provided.contains(s) || self.f.effects.services.contains(s))
    }

    pub fn instantiate(&mut self, bounds: &[Bounds], args: Vec<Option<Ty>>) -> Option<Vec<Ty>> {
        let mut out = vec![];
        for (b, a) in bounds.iter().zip(args) {
            let fits = |g: &Self, t: &Ty| match t {
                Ty::Param(i) => {
                    let have = g.f.bounds.get(*i).copied().unwrap_or_default();
                    have.traits & b.traits == b.traits && (have.ordered || !b.ordered)
                }
                t => !g.mentions_param(t) && g.p.copies(t) && !g.p.views(t) && g.p.shown(t) && (!b.ordered || g.p.ordered(t)) && (0..32).filter(|k| b.traits >> k & 1 != 0).all(|k| g.p.impls.iter().any(|i| i.of == k && i.ty == *t)),
            };
            if let Some(a) = a {
                if !fits(self, &a) {
                    return None;
                }
                out.push(a);
                continue;
            }
            let mut choices: Vec<Ty> = self.p.impls.iter().map(|i| i.ty.clone()).collect();
            choices.extend((0..self.f.bounds.len()).map(Ty::Param));
            choices.extend([Ty::I64, Ty::Int(IntTy::U8), Ty::Tuple(vec![Ty::I64, Ty::Bool]), Ty::Char, Ty::U32.option()]);
            choices.retain(|t| fits(self, t));
            out.push(self.d.maybe(&choices)?);
        }
        Some(out)
    }
    pub fn mentions_param(&self, t: &Ty) -> bool {
        match t {
            Ty::Param(_) => true,
            Ty::Tuple(ts) | Ty::Named(_, ts) => ts.iter().any(|t| self.mentions_param(t)),
            Ty::Array(t, _) | Ty::Vec(t) | Ty::Slice(t) | Ty::Option(t) => self.mentions_param(t),
            Ty::Result(t, e) | Ty::Map(t, e) => self.mentions_param(t) || self.mentions_param(e),
            _ => false,
        }
    }

    pub fn pieces(&mut self, d: usize) -> Vec<Piece> {
        let mut all = vec![];
        let mut held = vec![];
        for _ in 0..self.d.between(1, 3) {
            if self.d.chance(60) {
                all.push(Piece::Lit(self.text()));
            }
            let p = self.piece(d);
            if let Piece::Show(e, _) = &p
                && self.p.views(&e.ty)
            {
                self.freeze(self.origins(e), &mut held);
            }
            all.push(p);
        }
        self.thaw(held);
        let mut shown: Vec<Expr> = all.iter().filter_map(|p| if let Piece::Show(e, _) = p { Some(e.clone()) } else { None }).collect();
        self.in_order(&mut shown, false, true);
        let mut shown = shown.into_iter();
        for p in &mut all {
            if let Piece::Show(e, _) = p {
                *e = shown.next().expect("as many as before");
            }
        }
        all
    }
    fn piece(&mut self, d: usize) -> Piece {
        let ty = if self.d.chance(40) { self.int_ty() } else { self.shown_ty() };
        let e = self.read(&ty, false, d);
        let spec = match &ty {
            Ty::Int(_) => match self.d.below(8) {
                0 => Spec::Hex,
                1 => Spec::Width(self.d.between(1, 12) as u8, self.d.chance(50)),
                2 => Spec::ZeroWidth(self.d.between(1, 12) as u8),
                3 => Spec::Debug,
                _ => Spec::Plain,
            },
            Ty::Str | Ty::Text | Ty::Char | Ty::Bool if self.d.chance(60) => Spec::Plain,
            _ => Spec::Debug,
        };
        Piece::Show(e, spec)
    }

    fn special(&mut self, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        Some(match ty {
            Ty::Int(t) => return self.special_int(*t, ty, demand, d),
            Ty::Bool => return Some(self.special_bool(d)),
            Ty::Float | Ty::Single => match self.d.below(8) {
                0 => {
                    let other = if *ty == Ty::Single { Ty::Float } else { Ty::Single };
                    let from = if self.d.chance(30) { other } else { self.int_ty() };
                    let e = self.own(&from, false, d);
                    node(ty, Kind::Cast(Box::new(e)))
                }
                1 => {
                    let e = self.own(ty, true, d);
                    node(ty, Kind::Unary(UnOp::Neg, Box::new(e)))
                }
                2 => {
                    let e = self.own(ty, true, d);
                    std(Std::Sqrt, ty, vec![read(e)])
                }
                _ => {
                    let op = self.d.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div]);
                    let (a, b) = (self.own(ty, true, d), self.own(ty, true, d));
                    node(ty, Kind::Binary(op, Box::new(a), Box::new(b)))
                }
            },
            Ty::Char => {
                let e = self.own(&Ty::Int(IntTy::U8), false, d);
                node(ty, Kind::Cast(Box::new(e)))
            }
            Ty::Str => {
                let texts = self.paths(false, &|t| *t == Ty::Text);
                let e = match self.d.maybe(&texts) {
                    Some(p) => {
                        let e = self.place(&p);
                        std(Std::AsStr, ty, vec![read(e)])
                    }
                    None => self.leaf(ty, demand),
                };
                if self.d.chance(40) { std(Std::Trim, ty, vec![read(e)]) } else { e }
            }
            Ty::Text => match self.d.below(5) {
                0 => {
                    let s = self.read(&Ty::Str, true, d);
                    std(Std::Upper, ty, vec![read(s)])
                }
                1 => {
                    let s = self.leaf(&Ty::Str, true);
                    let n = self.d.below(4) as i128;
                    std(Std::Repeat, ty, vec![read(s), read(node(&Ty::USIZE, Kind::Int(n, false)))])
                }
                _ => {
                    let pieces = self.pieces(d);
                    let e = node(ty, Kind::Text(pieces));
                    if demand { e } else { self.annotated(ty, e) }
                }
            },
            Ty::Tuple(ts) => node(ty, Kind::Tuple(self.made_parts(ts, demand, d))),
            Ty::Array(t, n) => {
                if self.p.copies(t) && self.d.chance(30) {
                    node(ty, Kind::Repeated(Box::new(self.own(t, demand, d)), *n))
                } else {
                    node(ty, Kind::List(self.made_parts(&vec![(**t).clone(); *n], demand, d)))
                }
            }
            Ty::Vec(t) => {
                if self.f.effects.alloc && self.p.copies(t) && !self.p.views(t) && self.d.chance(12) {
                    let x = self.own(t, true, d);
                    let n = self.own(&Ty::USIZE, false, d);
                    let mut n = node(&Ty::USIZE, Kind::Binary(BinOp::And, Box::new(n), Box::new(node(&Ty::USIZE, Kind::Int(7, false)))));
                    if matches!(**t, Ty::Int(_)) && self.d.chance(20) {
                        n = node(&Ty::USIZE, Kind::Binary(BinOp::Add, Box::new(n), Box::new(node(&Ty::USIZE, Kind::Int(LARGE, false)))));
                    }
                    let e = node(ty, Kind::VecRepeated(Box::new(x), Box::new(n)));
                    return Some(if demand { e } else { self.annotated(ty, e) });
                }
                let roll = self.d.below(10);
                if roll < 5 && !self.p.views(t) {
                    return self.collected(ty, t, d);
                }
                if roll < 7 && self.p.copies(t) {
                    let s = self.slice(&Ty::Slice(t.clone()), d);
                    if let Kind::List(_) = s.kind {
                        return None;
                    }
                    return Some(std(Std::ToVec, ty, vec![read(s)]));
                }
                if !demand {
                    return None;
                }
                let n = self.d.below(5);
                node(ty, Kind::List(self.made_parts(&vec![(**t).clone(); n], true, d)))
            }
            Ty::Option(t) => return self.special_option(ty, t, demand, d),
            Ty::Result(t, e) => {
                if !demand {
                    return None;
                }
                if self.d.chance(60) { node(ty, Kind::Ok(Box::new(self.own(t, true, d)))) } else { node(ty, Kind::Err(Box::new(self.own(e, true, d)))) }
            }
            Ty::Named(id, args) => self.built(*id, args, ty, demand, d),
            _ => return None,
        })
    }

    fn special_int(&mut self, t: IntTy, ty: &Ty, demand: bool, d: usize) -> Option<Expr> {
        use BinOp::*;
        let both = |g: &mut Self, op: BinOp| {
            let a = g.own(ty, demand, d);
            let b = g.own(ty, true, d);
            node(ty, Kind::Binary(op, Box::new(a), Box::new(b)))
        };
        Some(match self.d.weighted(&[26, 12, 5, 8, 12, 10, 14, 4, 5, 4, 3]) {
            0 => {
                let op = self.d.pick(&[Add, Add, Sub, Mul, Div, Rem, SatAdd, SatSub]);
                both(self, op)
            }
            1 => {
                let op = self.d.pick(&[WrapAdd, WrapSub, WrapMul]);
                both(self, op)
            }
            2 => {
                let op = self.d.pick(&[Shl, Shr, MaskShl, MaskShr]);
                let a = self.own(ty, demand, d);
                let b = if self.d.chance(70) { node(ty, Kind::Int(self.d.below(t.bits() as usize) as i128, false)) } else { self.own(ty, false, d) };
                node(ty, Kind::Binary(op, Box::new(a), Box::new(b)))
            }
            3 => {
                let op = self.d.pick(&[And, Or, Xor]);
                both(self, op)
            }
            4 => {
                let from = match self.d.below(8) {
                    0 => Ty::Bool,
                    1 => Ty::Char,
                    2 => self.float_ty(),
                    _ => self.int_ty(),
                };
                let e = self.own(&from, false, d);
                node(ty, Kind::Cast(Box::new(e)))
            }
            5 if t == IntTy::Usize => {
                let seq = |t: &Ty| matches!(t, Ty::Vec(_) | Ty::Array(..) | Ty::Slice(_) | Ty::Str | Ty::Text | Ty::Map(..));
                let places = self.paths(false, &seq);
                let p = self.d.maybe(&places)?;
                let e = self.place(&p);
                let f = if matches!(e.ty, Ty::Str) && self.d.chance(40) { Std::CharCount } else { Std::Len };
                std(f, ty, vec![read(e)])
            }
            5 if t == IntTy::U64 => {
                let of = self.float_ty();
                let e = self.own(&of, true, d);
                super::bits(e)
            }
            5 if t == IntTy::I64 => {
                let other = self.ordered_ty();
                let args = vec![read(self.read(&other, false, d)), read(self.read(&other, false, d))];
                if self.tangled(&args) {
                    return None;
                }
                std(Std::Compare, ty, args)
            }
            5 if t == IntTy::U32 => {
                let from = self.int_ty();
                let e = self.own(&from, false, d);
                let f = self.d.pick(&[Std::CountOnes, Std::LeadingZeros, Std::TrailingZeros]);
                std(f, ty, vec![read(e)])
            }
            6 => return self.summed(ty, d),
            7 => {
                if t.signed() && self.d.chance(50) {
                    let e = self.own(ty, demand, d);
                    node(ty, Kind::Unary(UnOp::Neg, Box::new(e)))
                } else {
                    let e = self.own(ty, demand, d);
                    node(ty, Kind::Unary(UnOp::BitNot, Box::new(e)))
                }
            }
            8 => {
                let f = self.d.pick(&[Std::MinOf, Std::MaxOf]);
                let (a, b) = (self.own(ty, false, d), self.own(ty, true, d));
                std(f, ty, vec![read(a), read(b)])
            }
            9 => {
                let e = self.own(ty, false, d);
                match self.d.below(4) {
                    0 if t.signed() => std(Std::Abs, ty, vec![read(e)]),
                    1 if t.bits() > 8 => std(Std::SwapBytes, ty, vec![read(e)]),
                    2 => std(Std::Pow, ty, vec![read(e), read(node(&Ty::U32, Kind::Int(self.d.below(6) as i128, false)))]),
                    _ => std(Std::RotateBits, ty, vec![read(e), read(node(&Ty::U32, Kind::Int(self.d.below(t.bits() as usize) as i128, false)))]),
                }
            }
            _ => {
                let kept = self.own(&ty.clone().option(), false, d);
                if let Kind::None | Kind::Some(_) = kept.kind {
                    return None;
                }
                if self.d.chance(30) {
                    std(Std::Unwrap, ty, vec![read(kept)])
                } else {
                    let other = self.own(ty, true, d);
                    std(Std::Or, ty, vec![read(kept), read(other)])
                }
            }
        })
    }

    fn special_bool(&mut self, d: usize) -> Expr {
        let ty = &Ty::Bool;
        match self.d.weighted(&[40, 16, 8, 10, 10, 6]) {
            0 => {
                let of = match self.d.below(5) {
                    0 => self.ordered_ty(),
                    1 => self.float_ty(),
                    _ => self.int_ty(),
                };
                let op = self.d.pick(&[BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge]);
                let (left, right) = (self.read(&of, false, d), self.read(&of, false, d));
                let right = self.seen(right);
                let args = vec![read(left), read(right)];
                if self.tangled(&args) {
                    return node(ty, Kind::Bool(true));
                }
                let mut args = args.into_iter().map(|a| if let Arg::Read(e) = a { Box::new(e) } else { unreachable!() });
                node(ty, Kind::Binary(op, args.next().expect("a left side"), args.next().expect("a right side")))
            }
            1 => {
                let op = self.d.pick(&[BinOp::Both, BinOp::Either]);
                let (a, b) = (self.condition(d), self.condition(d));
                node(ty, Kind::Binary(op, Box::new(a), Box::new(b)))
            }
            2 => {
                let e = self.condition(d);
                node(ty, Kind::Unary(UnOp::Not, Box::new(e)))
            }
            3 => {
                let places = self.paths(false, &|t| matches!(t, Ty::Vec(_) | Ty::Slice(_) | Ty::Str | Ty::Text | Ty::Option(_) | Ty::Map(..)));
                let Some(p) = self.d.maybe(&places) else { return self.leaf(ty, true) };
                let e = self.place(&p);
                let f = match &e.ty {
                    Ty::Option(_) => self.d.pick(&[Std::IsSome, Std::IsNone]),
                    Ty::Vec(t) | Ty::Slice(t) if self.p.ordered(t) && self.p.copies(t) && self.d.chance(60) => {
                        let x = self.calmly(|g| g.own(t, true, d));
                        return std(Std::Contains, ty, vec![read(e), read(x)]);
                    }
                    Ty::Map(k, _) if self.d.chance(70) => {
                        let k = k.clone();
                        if !self.available(&[(Mode::Read, (*k).clone())]) {
                            return self.leaf(ty, true);
                        }
                        let key = self.calmly(|g| g.read(&k, true, d));
                        let key = self.seen(key);
                        return std(Std::MapContains, ty, vec![read(e), read(key)]);
                    }
                    Ty::Str if self.d.chance(60) => {
                        let f = self.d.pick(&[Std::StrContains, Std::StartsWith]);
                        let part = self.leaf(&Ty::Str, true);
                        return std(f, ty, vec![read(e), read(part)]);
                    }
                    _ => Std::IsEmpty,
                };
                std(f, ty, vec![read(e)])
            }
            4 => {
                let (e, origins, _) = self.subject(d.min(1));
                let subject = e.ty.clone();
                let (pat, extra) = self.scoped(|g| {
                    let (pat, _) = g.pattern(&subject, &origins, true, 2);
                    let extra = if g.d.chance(50) { Some(g.calmly(|g| g.condition(d))) } else { None };
                    (pat, extra)
                });
                let is = node(ty, Kind::Is(Box::new(e), pat));
                match extra {
                    Some(more) => node(ty, Kind::Binary(BinOp::Both, Box::new(is), Box::new(more))),
                    None => is,
                }
            }
            _ => self.tested(d),
        }
    }

    fn special_option(&mut self, ty: &Ty, t: &Ty, demand: bool, d: usize) -> Option<Expr> {
        Some(match self.d.below(9) {
            0 | 1 if demand => node(ty, Kind::Some(Box::new(self.own(t, true, d)))),
            2 | 3 if matches!(t, Ty::Int(_)) => {
                let f = self.d.pick(&[Std::CheckedAdd, Std::CheckedSub, Std::CheckedMul]);
                let (a, b) = (self.own(t, false, d), self.own(t, true, d));
                std(f, ty, vec![read(a), read(b)])
            }
            4 if matches!(t, Ty::Int(_)) => {
                let s = self.read(&Ty::Str, true, d.min(1));
                std(Std::ParseInt, ty, vec![read(s)])
            }
            6 | 7 if *t == Ty::USIZE => {
                let all = self.paths(false, &|x| *x == Ty::Str || *x == Ty::Text);
                let p = self.d.maybe(&all)?;
                let e = self.place(&p);
                let s = if e.ty == Ty::Text { std(Std::AsStr, &Ty::Str, vec![read(e)]) } else { e };
                let wanted = self.leaf(&Ty::Str, true);
                std(Std::StrFind, ty, vec![read(s), read(wanted)])
            }
            8 if *t == Ty::USIZE => {
                let all = self.paths(false, &|x| matches!(x, Ty::Vec(y) | Ty::Slice(y) if matches!(**y, Ty::Int(_) | Ty::Bool | Ty::Char)));
                let p = self.d.maybe(&all)?;
                let e = self.place(&p);
                let (Ty::Vec(of) | Ty::Slice(of)) = e.ty.clone() else { unreachable!() };
                let wanted = self.calmly(|g| g.own(&of, true, d));
                std(Std::Find, ty, vec![read(e), read(wanted)])
            }
            4 | 5 => {
                let changing = self.paths(true, &|x| matches!(x, Ty::Vec(y) if **y == *t) || x == ty);
                let p = self.d.maybe(&changing)?;
                let e = self.place(&p);
                self.changed(p.root);
                let f = if let Ty::Vec(_) = e.ty { Std::VecPop } else { Std::Take };
                std(f, ty, vec![Arg::Mut(e)])
            }
            6 if self.p.copies(t) => {
                let maps = self.paths(false, &|x| matches!(x, Ty::Map(_, v) if **v == *t));
                let p = self.d.maybe(&maps)?;
                let e = self.place(&p);
                let Ty::Map(k, _) = e.ty.clone() else { unreachable!() };
                if !self.available(&[(Mode::Read, (*k).clone())]) {
                    return None;
                }
                let key = self.calmly(|g| g.read(&k, true, d));
                let key = self.seen(key);
                std(Std::MapGet, ty, vec![read(e), read(key)])
            }
            7 if self.p.copies(t) => {
                let all = self.paths(false, &|x| matches!(x, Ty::Vec(y) | Ty::Slice(y) if **y == *t));
                let p = self.d.maybe(&all)?;
                let e = self.place(&p);
                let mut args = vec![read(e)];
                let f = self.d.pick(&[Std::First, Std::Last, Std::At]);
                if f == Std::At {
                    args.push(read(self.calmly(|g| g.own(&Ty::USIZE, true, d))));
                }
                std(f, ty, args)
            }
            _ => return self.found(ty, t, d),
        })
    }
}

pub fn unify(pattern: &Ty, ty: &Ty, args: &mut [Option<Ty>]) -> bool {
    let mut all = |ps: &[Ty], ts: &[Ty]| ps.len() == ts.len() && ps.iter().zip(ts).all(|(p, t)| unify(p, t, args));
    match (pattern, ty) {
        (Ty::Param(i), t) => match &args[*i] {
            Some(old) => old == t,
            None => {
                args[*i] = Some(t.clone());
                true
            }
        },
        (Ty::Tuple(ps), Ty::Tuple(ts)) => all(ps, ts),
        (Ty::Named(n, ps), Ty::Named(m, ts)) => n == m && all(ps, ts),
        (Ty::Array(p, n), Ty::Array(t, m)) => n == m && unify(p, t, args),
        (Ty::Vec(p), Ty::Vec(t)) | (Ty::Slice(p), Ty::Slice(t)) | (Ty::Option(p), Ty::Option(t)) => unify(p, t, args),
        (Ty::Result(p, q), Ty::Result(t, u)) | (Ty::Map(p, q), Ty::Map(t, u)) => unify(p, t, args) && unify(q, u, args),
        (p, t) => p == t,
    }
}
