use super::Grow;
use super::expr::{node, read, std};
use super::scope::Bind;
use crate::model::tree::*;
use crate::model::walk::{self, Visit};
use std::rc::Rc;

struct Lanes {
    ty: Ty,
    len: usize,
    lists: Vec<usize>,
    others: Vec<usize>,
}

fn local(ty: &Ty, l: usize) -> Expr {
    node(ty, Kind::Local(l))
}
fn number(x: usize) -> Expr {
    node(&Ty::USIZE, Kind::Int(x as i128, false))
}
fn binary(op: BinOp, ty: &Ty, a: Expr, b: Expr) -> Expr {
    node(ty, Kind::Binary(op, Box::new(a), Box::new(b)))
}
fn only(e: Expr) -> Block {
    Block { stmts: vec![], tail: Some(Box::new(e)) }
}
fn element(ty: &Ty, l: usize, at: Expr) -> Expr {
    node(ty, Kind::Index(Box::new(local(&ty.clone().vec(), l)), Box::new(at)))
}

impl Grow {
    pub fn kernel(&mut self, out: &mut Vec<Stmt>) -> Option<Stmt> {
        if !self.f.effects.alloc || !self.f.effects.out || self.f.calm > 0 || self.f.yields.is_some() {
            return None;
        }
        let number = |g: &mut Self| if g.d.chance(30) { g.float_ty() } else { g.int_ty() };
        let (ty, second) = (number(self), number(self));
        let len = self.d.pick(&[3, 5, 8, 9, 16, 17, 31, 33, 48, 64, 70, 100, 300, 513]);
        let mut lanes = Lanes { ty: ty.clone(), len, lists: vec![], others: vec![] };
        for _ in 0..self.d.between(1, 3) {
            lanes.lists.push(self.filled(&ty, len, out));
        }
        if self.d.chance(40) && second != ty {
            lanes.others.push(self.filled(&second, len, out));
        }
        for _ in 0..self.d.between(1, 3) {
            self.lane_loop(&lanes, &second, out);
        }
        let shown = lanes.lists.iter().map(|l| local(&ty.clone().vec(), *l));
        let mut pieces = vec![];
        for e in shown {
            if ty.floats() {
                let bits = self.bits_of(e, &ty);
                pieces.push(Piece::Show(bits, Spec::Debug));
            } else {
                pieces.push(Piece::Show(e, Spec::Debug));
            }
        }
        Some(Stmt::Print(pieces))
    }

    fn bits_of(&mut self, list: Expr, ty: &Ty) -> Expr {
        let l = self.hidden(ty);
        let body = only(super::bits(local(ty, l)));
        let map = Adapter::Map(Rc::new(Lambda { params: vec![(Mode::Read, l, ty.clone())], body, annotated: false }));
        let chain = Chain { source: Source::Elements(Box::new(list)), adapters: vec![map] };
        node(&Ty::U64, Kind::Chain(Box::new(chain), Box::new(Sink::Fold(node(&Ty::U64, Kind::Int(0, true)), self.mixing()))))
    }
    fn mixing(&mut self) -> Rc<Lambda> {
        let (a, b) = (self.hidden(&Ty::U64), self.hidden(&Ty::U64));
        let grown = binary(BinOp::WrapMul, &Ty::U64, local(&Ty::U64, a), node(&Ty::U64, Kind::Int(31, false)));
        let body = only(binary(BinOp::WrapAdd, &Ty::U64, grown, local(&Ty::U64, b)));
        Rc::new(Lambda { params: vec![(Mode::Read, a, Ty::U64), (Mode::Read, b, Ty::U64)], body, annotated: false })
    }
    fn hidden(&mut self, ty: &Ty) -> usize {
        let l = self.declare(ty, Bind::View, vec![]);
        self.f.visible.pop();
        l
    }

    fn filled(&mut self, ty: &Ty, len: usize, out: &mut Vec<Stmt>) -> usize {
        let i = self.hidden(&Ty::USIZE);
        let cast = node(ty, Kind::Cast(Box::new(local(&Ty::USIZE, i))));
        let (scale, offset) = (self.lane_constant(ty), self.lane_constant(ty));
        let floats = ty.floats();
        let scaled = binary(if floats { BinOp::Mul } else { BinOp::WrapMul }, ty, cast, scale);
        let body = only(binary(if floats { BinOp::Add } else { self.d.pick(&[BinOp::WrapAdd, BinOp::Xor]) }, ty, scaled, offset));
        let map = Adapter::Map(Rc::new(Lambda { params: vec![(Mode::Read, i, Ty::USIZE)], body, annotated: false }));
        let source = Source::Range(Box::new(node(&Ty::USIZE, Kind::Int(0, true))), Box::new(number(len)), false);
        let list = ty.clone().vec();
        let init = node(&list, Kind::Chain(Box::new(Chain { source, adapters: vec![map] }), Box::new(Sink::Collect)));
        let l = self.declare(&list, Bind::Var, vec![]);
        out.push(Stmt::Let { pat: Pat::Bind(l), ty: Some(list), init, mutable: true, otherwise: None });
        l
    }

    fn lane_constant(&mut self, ty: &Ty) -> Expr {
        match ty {
            Ty::Int(t) => {
                let x = self.literal(*t);
                node(ty, Kind::Int(x, false))
            }
            _ => node(ty, Kind::Float((self.d.below(64) as f64 / 8.0 - 2.0).to_bits())),
        }
    }

    fn lane(&mut self, x: &Lanes, at: &Expr, d: usize) -> Expr {
        let ty = &x.ty;
        if d == 0 || self.d.chance(20) {
            return match self.d.below(10) {
                0..=5 => element(ty, self.d.pick(&x.lists), at.clone()),
                6 => node(ty, Kind::Cast(Box::new(at.clone()))),
                7 if !x.others.is_empty() => {
                    let l = x.others[0];
                    let Ty::Vec(other) = self.f.locals[l].ty.clone() else { unreachable!() };
                    let e = element(&other, l, at.clone());
                    if other.floats() && !ty.floats() { element(ty, x.lists[0], at.clone()) } else { node(ty, Kind::Cast(Box::new(e))) }
                }
                _ => self.lane_constant(ty),
            };
        }
        let a = self.lane(x, at, d - 1);
        if self.d.chance(15) {
            let b = self.lane(x, at, d - 1);
            let c = self.lane_condition(x, at);
            return node(ty, Kind::If(Box::new(c), only(a), Some(only(b))));
        }
        if ty.floats() {
            let b = self.lane(x, at, d - 1);
            return binary(self.d.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul]), ty, a, b);
        }
        let Ty::Int(t) = ty else { unreachable!() };
        match self.d.below(14) {
            0 | 1 => {
                let b = self.lane(x, at, d - 1);
                std(self.d.pick(&[Std::MinOf, Std::MaxOf]), ty, vec![read(a), read(b)])
            }
            2 | 3 => {
                let by = node(&Ty::U32, Kind::Int(self.d.below(t.bits() as usize) as i128, false));
                binary(self.d.pick(&[BinOp::MaskShl, BinOp::MaskShr]), ty, a, by)
            }
            4 => {
                let by = node(ty, Kind::Int(self.d.between(1, 100) as i128, false));
                binary(self.d.pick(&[BinOp::Div, BinOp::Rem]), ty, a, by)
            }
            5 => {
                let b = self.lane(x, at, d - 1);
                binary(self.d.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul]), ty, a, b)
            }
            6 => {
                let b = self.lane(x, at, d - 1);
                binary(self.d.pick(&[BinOp::SatAdd, BinOp::SatSub]), ty, a, b)
            }
            7 => {
                let narrow = self.int_ty();
                let mut a = a;
                walk::expr(&mut a, &mut Suffixed);
                let inner = node(&narrow, Kind::Cast(Box::new(a)));
                if narrow == *ty { inner } else { node(ty, Kind::Cast(Box::new(inner))) }
            }
            _ => {
                let b = self.lane(x, at, d - 1);
                binary(self.d.pick(&[BinOp::WrapAdd, BinOp::WrapSub, BinOp::WrapMul, BinOp::Xor, BinOp::And, BinOp::Or]), ty, a, b)
            }
        }
    }
    fn lane_condition(&mut self, x: &Lanes, at: &Expr) -> Expr {
        let a = self.lane(x, at, 0);
        let b = self.lane(x, at, 0);
        let op = self.d.pick(&[BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge, BinOp::Eq, BinOp::Ne]);
        binary(op, &Ty::Bool, annotated_first(a), b)
    }

    fn lane_loop(&mut self, x: &Lanes, second: &Ty, out: &mut Vec<Stmt>) {
        let ty = x.ty.clone();
        let floats = ty.floats();
        let target = self.d.pick(&x.lists);
        let op = if floats { self.d.pick(&[BinOp::Add, BinOp::Mul, BinOp::Sub]) } else { self.d.pick(&[BinOp::WrapAdd, BinOp::Xor, BinOp::WrapMul, BinOp::Or, BinOp::And]) };
        let len = std(Std::Len, &Ty::USIZE, vec![Arg::Read(local(&ty.clone().vec(), target))]);
        let end = if self.d.chance(50) { len } else { number(x.len) };
        let kind = self.d.below(12);
        let mut total = None;
        if matches!(kind, 1 | 2 | 8 | 11) {
            let sum = if kind == 2 { second.clone() } else { ty.clone() };
            let l = self.declare(&sum, Bind::Var, vec![]);
            let zero = if sum.floats() { Kind::Float(0) } else { Kind::Int(0, true) };
            out.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init: node(&sum, zero), mutable: true, otherwise: None });
            total = Some((l, sum));
        }
        let mut place = None;
        if kind == 8 || kind == 9 {
            let l = self.declare(&Ty::USIZE, Bind::Var, vec![]);
            out.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init: node(&Ty::USIZE, Kind::Int(x.len as i128, true)), mutable: true, otherwise: None });
            place = Some(l);
        }
        let i = self.hidden(&Ty::USIZE);
        let at = local(&Ty::USIZE, i);
        let assign = |place, op, value| Stmt::Assign { place, op, value };
        let (from, end, inner) = match kind {
            0 => {
                let value = self.lane(x, &at, 3);
                (0, end, assign(element(&ty, target, at.clone()), None, value))
            }
            1 => {
                let (l, sum) = total.clone().expect("a sum");
                let value = self.lane(x, &at, 2);
                (0, end, assign(local(&sum, l), Some(op), value))
            }
            2 => {
                let (l, sum) = total.clone().expect("a sum");
                let one = if sum.floats() { node(&sum, Kind::Float(1.5f64.to_bits())) } else { node(&sum, Kind::Int(1, false)) };
                let step = assign(local(&sum, l), Some(if sum.floats() { BinOp::Add } else { BinOp::WrapAdd }), one);
                let c = self.lane_condition(x, &at);
                (0, end, Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(c), Block { stmts: vec![step], tail: None }, None))))
            }
            3 => {
                let c = self.lane_condition(x, &at);
                let value = self.lane(x, &at, 2);
                let step = assign(element(&ty, target, at.clone()), None, value);
                (0, end, Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(c), Block { stmts: vec![step], tail: None }, None))))
            }
            4 => {
                let by = self.d.between(1, 2);
                let before = binary(BinOp::Sub, &Ty::USIZE, at.clone(), number(by));
                (by, end, assign(element(&ty, target, at.clone()), Some(op), element(&ty, self.d.pick(&x.lists), before)))
            }
            5 => {
                let last = binary(BinOp::Sub, &Ty::USIZE, number(x.len - 1), at.clone());
                let value = self.lane(x, &at, 1);
                (0, end, assign(element(&ty, target, last), Some(op), value))
            }
            6 => {
                let every = self.d.between(2, 3);
                let place = binary(BinOp::Mul, &Ty::USIZE, at.clone(), number(every));
                let value = self.lane(x, &at, 1);
                (0, number(x.len.div_ceil(every)), assign(element(&ty, target, place), Some(op), value))
            }
            8 => {
                let (l, best) = total.clone().expect("the best one");
                let value = self.lane(x, &at, 1);
                let seen = self.hidden(&best);
                let c = binary(self.d.pick(&[BinOp::Lt, BinOp::Gt, BinOp::Ge]), &Ty::Bool, local(&best, seen), local(&best, l));
                let steps = vec![assign(local(&best, l), None, local(&best, seen)), assign(local(&Ty::USIZE, place.expect("where it is")), None, at.clone())];
                let turn = Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(c), Block { stmts: steps, tail: None }, None)));
                let bind = Stmt::Let { pat: Pat::Bind(seen), ty: Some(best.clone()), init: value, mutable: false, otherwise: None };
                (0, end, Stmt::Expr(node(&Ty::Unit, Kind::Block(Block { stmts: vec![bind, turn], tail: None }))))
            }
            9 => {
                let c = self.lane_condition(x, &at);
                let found = assign(local(&Ty::USIZE, place.expect("where it is")), None, at.clone());
                (0, end, Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(c), Block { stmts: vec![found, Stmt::Break(None)], tail: None }, None))))
            }
            10 => {
                let side = x.len.isqrt().min(16);
                let (j, k) = (self.hidden(&Ty::USIZE), self.hidden(&Ty::USIZE));
                let cell = |list: usize, row: &Expr, column: usize| {
                    let start = binary(BinOp::Mul, &Ty::USIZE, row.clone(), number(side));
                    element(&ty, list, binary(BinOp::Add, &Ty::USIZE, start, local(&Ty::USIZE, column)))
                };
                let (left, right) = (self.d.pick(&x.lists), self.d.pick(&x.lists));
                let inner = local(&Ty::USIZE, k);
                let product = binary(if floats { BinOp::Mul } else { BinOp::WrapMul }, &ty, cell(left, &at, k), cell(right, &inner, j));
                let step = assign(cell(target, &at, j), Some(op), product);
                let (outer, within) = if self.d.chance(50) { (j, k) } else { (k, j) };
                let turns = |l: usize, inside: Stmt| {
                    let over = Over::Range(node(&Ty::USIZE, Kind::Int(0, true)), number(side), false);
                    Stmt::For { pat: Pat::Bind(l), over, body: Block { stmts: vec![inside], tail: None }, label: None }
                };
                (0, number(side), turns(outer, turns(within, step)))
            }
            11 => {
                let (l, sum) = total.clone().expect("a sum");
                let value = self.lane(x, &at, 1);
                let by = self.lane_constant(&sum);
                let (times, plus) = if floats { (BinOp::Mul, BinOp::Add) } else { (BinOp::WrapMul, self.d.pick(&[BinOp::WrapAdd, BinOp::Xor])) };
                let grown = binary(times, &sum, local(&sum, l), by);
                (0, end, assign(local(&sum, l), None, binary(plus, &sum, grown, value)))
            }
            _ => {
                let rows = self.d.between(2, 4).min(x.len);
                let row = x.len / rows;
                let j = self.hidden(&Ty::USIZE);
                let start = binary(BinOp::Mul, &Ty::USIZE, at.clone(), number(row));
                let place = binary(BinOp::Add, &Ty::USIZE, start, local(&Ty::USIZE, j));
                let value = self.lane(x, &local(&Ty::USIZE, j), 1);
                let body = Block { stmts: vec![assign(element(&ty, target, place), Some(op), value)], tail: None };
                let over = Over::Range(node(&Ty::USIZE, Kind::Int(0, true)), number(row), false);
                (0, number(rows), Stmt::For { pat: Pat::Bind(j), over, body, label: None })
            }
        };
        let over = Over::Range(node(&Ty::USIZE, Kind::Int(from as i128, true)), end, false);
        out.push(Stmt::For { pat: Pat::Bind(i), over, body: Block { stmts: vec![inner], tail: None }, label: None });
        if let Some(l) = place {
            out.push(Stmt::Print(vec![Piece::Lit("place ".into()), Piece::Show(local(&Ty::USIZE, l), Spec::Plain)]));
        }
        if let Some((l, sum)) = total {
            let e = local(&sum, l);
            let e = if sum.floats() { super::bits(e) } else { e };
            out.push(Stmt::Print(vec![Piece::Lit("total ".into()), Piece::Show(e, Spec::Plain)]));
        }
    }
}

fn annotated_first(e: Expr) -> Expr {
    match e.kind {
        Kind::Int(x, _) => Expr { kind: Kind::Int(x, true), ty: e.ty },
        _ => e,
    }
}

struct Suffixed;
impl Visit for Suffixed {
    fn expr(&mut self, e: &mut Expr) {
        if let Kind::Int(_, suffix) = &mut e.kind {
            *suffix = true;
        }
    }
}
