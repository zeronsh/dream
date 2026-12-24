mod alternatives;
mod chain;
mod expr;
mod items;
mod kernel;
mod repair;
mod scope;
mod stmt;

use crate::dice::Dice;
use crate::model::tree::*;
pub use repair::FUEL;
use scope::Frame;

pub struct Grow {
    pub d: Dice,
    pub p: Program,
    pub f: Frame,
    pub handler_effects: Vec<Effects>,
    pub errors: Vec<usize>,
    pub labels: usize,
    pub binding: Binding,
}

const OF_LOOPS: u64 = 7;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Binding {
    #[default]
    Views,
    Changes,
    Takes,
}

pub fn unrepaired(seed: u64) -> Grow {
    let mut g = Grow { d: Dice::new(seed), p: Program::default(), f: Frame::default(), handler_effects: vec![], errors: vec![], labels: 0, binding: Binding::Views };
    if is_of_loops(seed) { g.loops() } else { g.items() }
    g
}
fn is_of_loops(seed: u64) -> bool {
    seed % OF_LOOPS == 1 || std::env::var_os("DREAMFUZZ_LOOPS").is_some()
}

pub fn program(seed: u64) -> Program {
    let mut g = unrepaired(seed);
    let keep_traps = g.d.chance(if is_of_loops(seed) { 25 } else { 15 });
    if !keep_traps {
        repair::without_traps(&mut g.p, &mut g.d);
    }
    g.p
}

impl Grow {
    pub fn int_ty(&mut self) -> Ty {
        Ty::Int(IntTy::ALL[self.d.weighted(&[20, 14, 14, 12, 16, 12, 6, 6, 6, 4])])
    }
    fn key_ty(&mut self) -> Ty {
        let named: Vec<Ty> = (0..self.p.types.len()).filter(|t| self.p.types[*t].generics == 0).map(|t| Ty::Named(t, vec![])).filter(|t| self.p.ordered(t) && self.p.copies(t) && !self.p.views(t)).collect();
        if self.d.chance(20)
            && let Some(t) = self.d.maybe(&named)
        {
            return t;
        }
        self.d.pick(&[Ty::I64, Ty::U32, Ty::Int(IntTy::U8), Ty::Text, Ty::Char, Ty::Tuple(vec![Ty::Int(IntTy::U8), Ty::Bool])])
    }
    pub fn any_error(&mut self) -> Option<usize> {
        self.d.maybe(&self.errors)
    }
    pub fn scalar(&mut self) -> Ty {
        match self.d.below(12) {
            0 | 1 => Ty::Bool,
            2 => Ty::Char,
            _ => self.int_ty(),
        }
    }
    pub fn ordered_ty(&mut self) -> Ty {
        for _ in 0..4 {
            let ty = self.any_ty(1, true);
            if self.p.ordered(&ty) && self.heapless(&ty) && !matches!(ty, Ty::Slice(_)) {
                return ty;
            }
        }
        self.scalar()
    }
    pub fn shown_ty(&mut self) -> Ty {
        for _ in 0..4 {
            let ty = self.any_ty(1, true);
            if self.p.shown(&ty) && !matches!(ty, Ty::Slice(_)) {
                return ty;
            }
        }
        self.scalar()
    }
    pub fn plain_ty(&mut self) -> Ty {
        for _ in 0..4 {
            let ty = self.any_ty(1, false);
            if self.p.copies(&ty) {
                return ty;
            }
        }
        self.scalar()
    }

    pub fn any_ty(&mut self, d: usize, views: bool) -> Ty {
        let known: Vec<Ty> = self.f.visible.iter().map(|l| self.f.locals[*l].ty.clone()).filter(|t| !matches!(t, Ty::Callback(..) | Ty::Slice(_)) && (views || !self.p.views(t)) && self.heapless(t)).collect();
        if self.d.chance(25)
            && let Some(t) = self.d.maybe(&known)
        {
            return t;
        }
        let alloc = self.f.effects.alloc;
        let below = d.saturating_sub(1);
        match self.d.weighted(&[38, 5, if d > 0 { 40 } else { 0 }, 14]) {
            0 => self.scalar(),
            1 => self.float_ty(),
            2 => match self.d.weighted(&[14, 14, 14, if alloc { 26 } else { 0 }, if alloc { 12 } else { 0 }, if alloc { 6 } else { 0 }, if views { 10 } else { 0 }, if views { 5 } else { 0 }]) {
                0 => {
                    let n = self.d.between(1, 3);
                    Ty::Tuple((0..n).map(|_| self.any_ty(below, views)).collect())
                }
                1 => self.any_ty(below, views).option(),
                2 => Ty::Array(Box::new(self.any_ty(below, views)), self.d.pick(&[1, 2, 3, 4, 7])),
                3 => self.any_ty(below, false).vec(),
                4 => Ty::Text,
                5 => Ty::Map(Box::new(self.key_ty()), Box::new(self.scalar())),
                6 => Ty::Str,
                _ => Ty::Slice(Box::new(self.scalar())),
            },
            _ => {
                let fitting: Vec<usize> = (0..self.p.types.len()).collect();
                let Some(id) = self.d.maybe(&fitting) else { return self.scalar() };
                let args = (0..self.p.types[id].generics).map(|_| self.scalar()).collect();
                let ty = Ty::Named(id, args);
                if (alloc || self.p.copies(&ty)) && (views || !self.p.views(&ty)) { ty } else { self.scalar() }
            }
        }
    }
}

pub fn bits(e: Expr) -> Expr {
    let e = if e.ty == Ty::Single { Expr { ty: Ty::Float, kind: Kind::Cast(Box::new(e)) } } else { e };
    Expr { ty: Ty::U64, kind: Kind::Std(Std::FloatBits, vec![Arg::Read(e)]) }
}

pub fn plain(types: &[TypeDef], ty: &Ty) -> Option<Expr> {
    let all = |ts: &[Ty]| ts.iter().map(|t| plain(types, t)).collect::<Option<Vec<_>>>();
    let kind = match ty {
        Ty::Int(_) => Kind::Int(0, true),
        Ty::Bool => Kind::Bool(false),
        Ty::Char => Kind::Char('a' as u32),
        Ty::Float | Ty::Single => Kind::Float(0),
        Ty::Str => Kind::Str(String::new()),
        Ty::Unit => Kind::Unit,
        Ty::Tuple(ts) => Kind::Tuple(all(ts)?),
        Ty::Array(t, n) => Kind::List(vec![plain(types, t)?; *n]),
        Ty::Vec(_) => Kind::List(vec![]),
        Ty::Option(_) => Kind::None,
        Ty::Map(..) => Kind::EmptyMap,
        Ty::Named(id, args) => match &types.get(*id)?.body {
            Body::Struct(fields) => Kind::Struct(fields.iter().map(|f| plain(types, &f.ty.substitute(args))).collect::<Option<Vec<_>>>()?.into_iter().enumerate().collect(), None),
            Body::Enum(variants) => {
                let least = variants.iter().enumerate().min_by_key(|(_, v)| v.fields.len())?;
                Kind::Variant(least.0, all(&least.1.fields.iter().map(|t| t.substitute(args)).collect::<Vec<_>>())?)
            }
        },
        _ => return None,
    };
    Some(expr::node(ty, kind))
}
