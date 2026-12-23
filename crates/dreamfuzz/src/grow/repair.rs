use super::expr::node;
use crate::dice::Dice;
use crate::model::eval::{Eval, Outcome};
use crate::model::tree::*;
use crate::model::walk::{self, Visit};

pub const FUEL: usize = 150_000;
const MOST_REPAIRS: usize = 60;

pub fn without_traps(p: &mut Program, d: &mut Dice) {
    for _ in 0..MOST_REPAIRS {
        let Outcome { trapped: Some(at), .. } = Eval::new(p, FUEL).program() else { return };
        let mut r = Repair { at, done: false, stuck: false, d, types: p.types.clone() };
        walk::program(p, &mut r);
        if !r.done || r.stuck {
            return;
        }
    }
}

struct Repair<'d> {
    at: usize,
    done: bool,
    stuck: bool,
    d: &'d mut Dice,
    types: Vec<TypeDef>,
}

fn gentle(op: BinOp) -> Option<BinOp> {
    Some(match op {
        BinOp::Add => BinOp::WrapAdd,
        BinOp::Sub => BinOp::WrapSub,
        BinOp::Mul => BinOp::WrapMul,
        BinOp::Shl => BinOp::MaskShl,
        BinOp::Shr => BinOp::MaskShr,
        _ => return None,
    })
}
fn divisor(b: &Expr) -> Expr {
    let number = |x| Box::new(node(&b.ty, Kind::Int(x, false)));
    let masked = node(&b.ty, Kind::Binary(BinOp::And, Box::new(b.clone()), number(15)));
    node(&b.ty, Kind::Binary(BinOp::Or, Box::new(masked), number(1)))
}

fn empty_index(place: &Expr, at: usize) -> bool {
    match &place.kind {
        Kind::Index(base, i) => std::ptr::from_ref(place).addr() == at && matches!(i.kind, Kind::Int(0, _)) || empty_index(base, at),
        Kind::Field(base, _) | Kind::Slice(base, ..) => empty_index(base, at),
        _ => false,
    }
}

impl Visit for Repair<'_> {
    fn stmt(&mut self, s: &mut Stmt) {
        let place = match s {
            Stmt::Assign { place, .. } => Some(place),
            Stmt::For { over: Over::Exclusive(place), .. } => Some(place),
            Stmt::Expr(Expr { kind: Kind::MatchMut(place, _), .. }) => Some(&mut **place),
            _ => None,
        };
        if !self.done && place.is_some_and(|p| empty_index(p, self.at)) {
            *s = Stmt::Assert(node(&Ty::Bool, Kind::Bool(true)));
            self.done = true;
            return;
        }
        if let Stmt::Provide { borrowed: Some(place), .. } = s
            && !self.done
            && empty_index(place, self.at)
        {
            (self.done, self.stuck) = (true, true);
        }
        if std::ptr::from_ref(s).addr() != self.at || self.done {
            return;
        }
        match s {
            Stmt::Assign { op: Some(op), value, .. } => {
                match gentle(*op) {
                    Some(new) => *op = new,
                    None => *value = divisor(value),
                }
                self.done = true;
            }
            Stmt::Assert(e) => {
                *e = node(&Ty::Bool, Kind::Bool(true));
                self.done = true;
            }
            _ => {}
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        if !self.done
            && let Kind::Call(_, args, _) | Kind::Std(_, args) = &mut e.kind
            && args.iter_mut().any(|a| if let Arg::Mut(p) = a { empty_index(p, self.at) } else { false })
        {
            if let Some(new) = super::plain(&self.types, &e.ty) {
                let settled = matches!(e.ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single | Ty::Str | Ty::Unit);
                let ty = e.ty.clone();
                let only = |e| Block { stmts: vec![], tail: Some(Box::new(e)) };
                let old = std::mem::replace(e, new);
                if !settled {
                    let new = std::mem::replace(e, node(&ty, Kind::Unit));
                    e.kind = Kind::If(Box::new(node(&Ty::Bool, Kind::Bool(false))), only(old), Some(only(new)));
                }
            } else {
                self.stuck = true;
            }
            self.done = true;
            return;
        }
        if std::ptr::from_ref(e).addr() != self.at || self.done {
            return;
        }
        let ty = e.ty.clone();
        let simple = match &ty {
            Ty::Int(_) => Some(Kind::Int(self.d.below(9) as i128, true)),
            Ty::Bool => Some(Kind::Bool(true)),
            Ty::Char => Some(Kind::Char('q' as u32)),
            Ty::Float | Ty::Single => Some(Kind::Float(1.5f64.to_bits())),
            Ty::Str => Some(Kind::Str("none".into())),
            _ => None,
        };
        let new = match &mut e.kind {
            Kind::Binary(op, _, b) => {
                match gentle(*op) {
                    Some(new) => *op = new,
                    None => **b = divisor(b),
                }
                self.done = true;
                return;
            }
            Kind::Index(_, i) if !matches!(i.kind, Kind::Int(0, _)) => {
                i.kind = Kind::Int(0, false);
                self.done = true;
                return;
            }
            Kind::Slice(_, a, b, inclusive) => {
                (*a, *b, *inclusive) = (None, None, false);
                self.done = true;
                return;
            }
            Kind::Chain(_, sink) if matches!(**sink, Sink::Sum | Sink::Product) => {
                **sink = Sink::Count;
                let count = node(&Ty::USIZE, e.kind.clone());
                Some(Kind::Cast(Box::new(count)))
            }
            _ => simple,
        };
        if let Some(new) = new {
            e.kind = new;
            self.done = true;
        }
    }
}
