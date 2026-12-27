use super::Grow;
use crate::model::tree::*;
use crate::model::walk::Uses;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    Live,
    Moved,
    Stale,
}

#[derive(Clone, Debug)]
pub struct Local {
    pub ty: Ty,
    pub writable: bool,
    pub owned: bool,
    pub state: State,
    pub frozen: usize,
    pub hidden: usize,
    pub origins: Vec<usize>,
    pub turn: usize,
    pub block: usize,
    pub region: usize,
    pub part_of_array: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bind {
    Let,
    Var,
    View,
}

#[derive(Default)]
pub struct Holds {
    pub frozen: Vec<usize>,
    pub hidden: Vec<usize>,
}

#[derive(Default)]
pub struct Frame {
    pub locals: Vec<Local>,
    pub visible: Vec<usize>,
    pub state: Option<(usize, Vec<(usize, Ty)>, bool)>,
    pub effects: Effects,
    pub provided: Vec<usize>,
    pub ret: Option<Ty>,
    pub yields: Option<Ty>,
    pub loops: Vec<(Option<usize>, Option<Ty>)>,
    pub operators: usize,
    pub holds: Holds,
    pub turn: usize,
    pub lambdas: usize,
    pub block: usize,
    pub region: usize,
    pub foreign: Option<usize>,
    pub calm: usize,
    pub handing_over: usize,
    pub bounds: Vec<Bounds>,
    pub functions: usize,
    pub traits: usize,
    pub own_methods: usize,
    pub budget: usize,
    pub caller_alloc: bool,
    pub promise: Option<i128>,
}

#[derive(Clone)]
pub enum Step {
    Field(usize),
    Element,
}
#[derive(Clone)]
pub struct Path {
    pub root: usize,
    pub steps: Vec<Step>,
    pub ty: Ty,
}

pub const HANDLER_STATE: usize = 1 << 20;

impl Grow {
    pub fn declare(&mut self, ty: &Ty, bind: Bind, origins: Vec<usize>) -> usize {
        let f = &mut self.f;
        let copy = bind == Bind::View && self.p.copies(ty);
        f.locals.push(Local { ty: ty.clone(), writable: bind == Bind::Var, owned: bind != Bind::View || copy, state: State::Live, frozen: 0, hidden: 0, origins, turn: f.turn, block: f.block, region: f.foreign.unwrap_or(f.region), part_of_array: false });
        f.visible.push(f.locals.len() - 1);
        f.locals.len() - 1
    }

    pub fn readable(&self, l: usize) -> bool {
        self.f.locals[l].state == State::Live && self.f.locals[l].hidden == 0
    }
    fn viewed_from_outside(&self, l: usize) -> bool {
        self.f.visible.iter().any(|v| {
            let v = &self.f.locals[*v];
            v.state == State::Live && v.turn < self.f.turn && v.origins.contains(&l)
        })
    }
    pub fn changeable(&self, l: usize) -> bool {
        let x = &self.f.locals[l];
        self.readable(l) && x.writable && x.frozen == 0 && self.f.calm == 0 && (x.region == self.f.region || self.p.copies(&x.ty) && !self.p.views(&x.ty)) && !self.viewed_from_outside(l)
    }
    pub fn movable(&self, l: usize) -> bool {
        let x = &self.f.locals[l];
        self.readable(l) && x.owned && x.frozen == 0 && self.f.calm == 0 && x.turn == self.f.turn && x.region <= self.f.region && (x.region == self.f.region || self.f.handing_over == 0) && !self.p.copies(&x.ty) && !self.viewed_from_outside(l)
    }
    pub fn changed(&mut self, l: usize) {
        for x in &mut self.f.locals {
            if x.state == State::Live && x.origins.contains(&l) {
                x.state = State::Stale;
            }
        }
    }
    pub fn taken(&mut self, l: usize) -> Expr {
        let ty = self.f.locals[l].ty.clone();
        self.changed(l);
        self.f.locals[l].state = State::Moved;
        let (from, here) = (self.f.locals[l].region, self.f.region);
        if from < here && !self.f.foreign.is_some_and(|r| r <= from) {
            self.f.foreign = Some(from);
            self.f.locals.iter_mut().filter(|x| x.region > from).for_each(|x| x.region = from);
        }
        Expr { ty, kind: Kind::Moved(l) }
    }

    pub fn origins(&self, e: &Expr) -> Vec<usize> {
        self.origins_of(&Uses::of(e))
    }
    pub fn origins_of(&self, u: &Uses) -> Vec<usize> {
        let mut all = u.named.clone();
        for l in &u.named {
            all.extend(self.f.locals.get(*l).iter().flat_map(|x| &x.origins));
        }
        all.sort();
        all.dedup();
        all
    }

    pub fn frozen<T>(&mut self, roots: &[usize], run: impl FnOnce(&mut Self) -> T) -> T {
        roots.iter().for_each(|l| self.f.locals[*l].frozen += 1);
        let r = run(self);
        roots.iter().for_each(|l| self.f.locals[*l].frozen -= 1);
        r
    }
    pub fn without<T>(&mut self, roots: &[usize], run: impl FnOnce(&mut Self) -> T) -> T {
        let hidden: Vec<usize> = (0..self.f.locals.len()).filter(|l| roots.contains(l) || self.f.locals[*l].origins.iter().any(|o| roots.contains(o))).collect();
        hidden.iter().for_each(|l| self.f.locals[*l].hidden += 1);
        let r = run(self);
        hidden.iter().for_each(|l| self.f.locals[*l].hidden -= 1);
        r
    }
    pub fn calmly<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.f.calm += 1;
        let r = run(self);
        self.f.calm -= 1;
        r
    }
    pub fn handing_over<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.f.handing_over += 1;
        let r = run(self);
        self.f.handing_over -= 1;
        r
    }
    pub fn turning<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.f.turn += 1;
        let r = run(self);
        self.f.turn -= 1;
        r
    }
    pub fn scoped<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.f.visible.len();
        let holds = std::mem::take(&mut self.f.holds);
        let provided = self.f.provided.len();
        let (region, foreign) = (self.f.region, self.f.foreign);
        self.f.block += 1;
        let r = run(self);
        self.f.block -= 1;
        if self.f.region != region {
            (self.f.region, self.f.foreign) = (region, foreign);
        }
        self.f.provided.truncate(provided);
        for l in std::mem::replace(&mut self.f.holds, holds).release() {
            match l {
                Hold::Frozen(l) => self.f.locals[l].frozen -= 1,
                Hold::Hidden(l) => self.f.locals[l].hidden -= 1,
            }
        }
        self.f.visible.truncate(mark);
        r
    }
    pub fn hold_frozen(&mut self, l: usize) {
        self.f.locals[l].frozen += 1;
        self.f.holds.frozen.push(l);
    }
    pub fn hold_hidden(&mut self, l: usize) {
        self.f.locals[l].hidden += 1;
        self.f.holds.hidden.push(l);
    }

    fn parts(&self, path: &Path, change: bool, wanted: &dyn Fn(&Ty) -> bool, out: &mut Vec<Path>, depth: usize) {
        let lent = change && matches!(path.ty, Ty::Slice(_)) && !path.steps.is_empty();
        if !lent && wanted(&path.ty) {
            out.push(path.clone());
        }
        if depth == 0 {
            return;
        }
        let mut go = |step: Step, ty: Ty| {
            let mut steps = path.steps.clone();
            steps.push(step);
            self.parts(&Path { root: path.root, steps, ty }, change, wanted, out, depth - 1);
        };
        match &path.ty {
            Ty::Tuple(ts) => ts.iter().enumerate().for_each(|(i, t)| go(Step::Field(i), t.clone())),
            Ty::Slice(_) if lent => {}
            Ty::Array(t, _) | Ty::Vec(t) | Ty::Slice(t) => go(Step::Element, (**t).clone()),
            Ty::Named(id, args) => {
                if let Some(Body::Struct(fields)) = self.p.types.get(*id).map(|t| &t.body) {
                    fields.iter().enumerate().for_each(|(i, f)| go(Step::Field(i), f.ty.substitute(args)));
                }
            }
            _ => {}
        }
    }

    pub fn paths(&self, change: bool, wanted: &dyn Fn(&Ty) -> bool) -> Vec<Path> {
        let mut out = vec![];
        for l in &self.f.visible {
            if if change { !self.changeable(*l) } else { !self.readable(*l) } {
                continue;
            }
            self.parts(&Path { root: *l, steps: vec![], ty: self.f.locals[*l].ty.clone() }, change, wanted, &mut out, 3);
        }
        if let Some((_, fields, writable)) = &self.f.state
            && (!change || *writable && self.f.calm == 0 && self.f.region == 0)
            && self.f.locals[0].hidden == 0
            && (!change || self.f.locals[0].frozen == 0 && !self.viewed_from_outside(0))
        {
            for (i, ty) in fields {
                self.parts(&Path { root: 0, steps: vec![Step::Field(*i)], ty: ty.clone() }, change, wanted, &mut out, 2);
            }
            if change && self.f.caller_alloc {
                out.retain(|p| p.root != 0 || self.p.copies(&p.ty));
            }
        }
        out
    }

    pub fn place(&mut self, path: &Path) -> Expr {
        let state = self.f.state.as_ref().map(|s| s.0);
        let ty = if path.root == 0 && state.is_some() { Ty::Named(HANDLER_STATE + state.unwrap_or(0), vec![]) } else { self.f.locals[path.root].ty.clone() };
        let mut e = Expr { ty, kind: Kind::Local(path.root) };
        for (k, s) in path.steps.iter().enumerate() {
            e = match s {
                Step::Field(i) => {
                    let ty = match &e.ty {
                        Ty::Tuple(ts) => ts[*i].clone(),
                        Ty::Named(id, _) if *id >= HANDLER_STATE => self.f.state.as_ref().and_then(|s| s.1.iter().find(|f| f.0 == *i)).expect("a field of the handler").1.clone(),
                        Ty::Named(id, args) => {
                            let Body::Struct(fields) = &self.p.types[*id].body else { panic!("only structs have fields") };
                            fields[*i].ty.substitute(args)
                        }
                        _ => panic!("only structs and tuples have fields"),
                    };
                    Expr { ty, kind: Kind::Field(Box::new(e), *i) }
                }
                Step::Element => {
                    let (Ty::Array(t, _) | Ty::Vec(t) | Ty::Slice(t)) = e.ty.clone() else { panic!("only sequences have elements") };
                    let i = self.index(&e, k);
                    Expr { ty: *t, kind: Kind::Index(Box::new(e), Box::new(i)) }
                }
            };
        }
        e
    }

    fn index(&mut self, of: &Expr, _: usize) -> Expr {
        let usize = |kind| Expr { ty: Ty::USIZE, kind };
        let most = if let Ty::Array(_, n) = of.ty { n } else { 3 };
        if self.d.chance(45) {
            return usize(Kind::Int(self.d.below(most) as i128, false));
        }
        let indexes: Vec<Path> = self.paths(false, &|t| matches!(t, Ty::Int(_))).into_iter().filter(|p| p.steps.iter().all(|s| matches!(s, Step::Field(_)))).collect();
        let whole = crate::model::walk::root(of);
        let indexes: Vec<Path> = indexes.into_iter().filter(|p| !self.f.locals[p.root].origins.iter().any(|o| Some(*o) == whole)).collect();
        let Some(p) = self.d.maybe(&indexes) else { return usize(Kind::Int(self.d.below(most) as i128, false)) };
        let i = self.place(&p);
        let i = if i.ty == Ty::USIZE { i } else { usize(Kind::Cast(Box::new(i))) };
        if i.ty == Ty::USIZE && self.d.chance(25) {
            return i;
        }
        let bound = if let Ty::Array(_, n) = of.ty {
            usize(Kind::Int(n as i128, false))
        } else {
            usize(Kind::Std(Std::Len, vec![Arg::Read(of.clone())]))
        };
        usize(Kind::Binary(BinOp::Rem, Box::new(i), Box::new(bound)))
    }

}

enum Hold {
    Frozen(usize),
    Hidden(usize),
}
impl Holds {
    fn release(self) -> Vec<Hold> {
        self.frozen.into_iter().map(Hold::Frozen).chain(self.hidden.into_iter().map(Hold::Hidden)).collect()
    }
}

impl Program {
    pub fn parts_all(&self, ty: &Ty, test: &dyn Fn(&Ty) -> bool) -> bool {
        if !test(ty) {
            return false;
        }
        match ty {
            Ty::Tuple(ts) => ts.iter().all(|t| self.parts_all(t, test)),
            Ty::Array(t, _) | Ty::Vec(t) | Ty::Slice(t) | Ty::Option(t) => self.parts_all(t, test),
            Ty::Result(t, e) | Ty::Map(t, e) => self.parts_all(t, test) && self.parts_all(e, test),
            Ty::Named(id, args) => match self.types.get(*id).map(|t| &t.body) {
                Some(Body::Struct(fields)) => fields.iter().all(|f| self.parts_all(&f.ty.substitute(args), test)),
                Some(Body::Enum(variants)) => variants.iter().flat_map(|v| &v.fields).all(|t| self.parts_all(&t.substitute(args), test)),
                None => true,
            },
            _ => true,
        }
    }
    pub fn copies(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Slice(_) => true,
            Ty::Named(id, _) if *id >= HANDLER_STATE => false,
            _ => self.parts_all(ty, &|t| !matches!(t, Ty::Vec(_) | Ty::Text | Ty::Map(..) | Ty::Callback(..) | Ty::This)),
        }
    }
    pub fn views(&self, ty: &Ty) -> bool {
        !self.parts_all(ty, &|t| !matches!(t, Ty::Str | Ty::Slice(_) | Ty::Callback(..)))
    }
    pub fn ordered(&self, ty: &Ty) -> bool {
        self.parts_all(ty, &|t| match t {
            Ty::Float | Ty::Single | Ty::Map(..) | Ty::Callback(..) | Ty::Param(_) | Ty::This => false,
            Ty::Named(id, _) => self.types.get(*id).is_some_and(|t| t.ordered),
            _ => true,
        })
    }
    pub fn shown(&self, ty: &Ty) -> bool {
        self.parts_all(ty, &|t| !matches!(t, Ty::Float | Ty::Single | Ty::Map(..) | Ty::Callback(..) | Ty::This))
    }
}
