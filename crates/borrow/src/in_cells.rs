use crate::check::{Checker, NOT_A_PARAM, Operand};
use crate::flow::{DEEP, MAX_PARAMS, OWNED, Sources, leads_to_one, parts, source};
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::unseen::is_open;
use crate::token::Token;
use dream_base::sym;
use dream_thir::*;

pub type Entered = (LocalId, u8);

const NEW: LocalId = LocalId::NONE;

#[derive(Default)]
pub struct InCells {
    pub assumed: Option<Vec<Entered>>,
    put: Vec<(Vec<LocalId>, Vec<Entered>)>,
    leaves_out: bool,
}

impl InCells {
    pub fn assuming(assumed: Option<Vec<Entered>>) -> InCells {
        InCells { assumed, ..InCells::default() }
    }
    pub fn not_assumed(&self) -> Option<Vec<Entered>> {
        let assumed = self.assumed.as_ref().filter(|_| self.leaves_out)?;
        let found = self.what_new_cells_hold();
        let more: Vec<Entered> = found.into_iter().filter(|l| !assumed.contains(l)).collect();
        (!more.is_empty()).then(|| assumed.iter().copied().chain(more).collect())
    }
    fn what_new_cells_hold(&self) -> Vec<Entered> {
        let (mut led_to, mut held) = (vec![NEW], vec![]);
        loop {
            let before = (led_to.len(), held.len());
            for (into, what) in &self.put {
                if what.iter().any(|w| w.0 == NEW) {
                    led_to.extend(into.iter().filter(|l| !led_to.contains(l)).copied().collect::<Vec<_>>());
                }
                if into.iter().any(|l| led_to.contains(l)) {
                    for w in what.iter().filter(|w| w.0 != NEW) {
                        if !held.contains(w) {
                            held.push(*w);
                        }
                        if w.1 as usize == OWNED && !led_to.contains(&w.0) {
                            led_to.push(w.0);
                        }
                    }
                }
            }
            if before == (led_to.len(), held.len()) {
                return held;
            }
        }
    }
}

impl Checker<'_> {
    pub fn never_goes_into_a_cell(&mut self, l: LocalId, t: Ty) -> bool {
        self.never_enters(t, |a| a.0 == l)
    }
    pub fn its_cells_go_into_a_cell(&mut self, l: LocalId, t: Ty) -> bool {
        self.in_cells.assumed.is_some() && !self.never_enters(t, |a| *a == (l, OWNED as u8))
    }
    fn never_enters(&mut self, t: Ty, is_it: impl Fn(&Entered) -> bool) -> bool {
        if self.in_cells.assumed.as_ref().is_none_or(|a| a.iter().any(is_it)) || self.props(t) & props::CHANNELS != 0 {
            return false;
        }
        self.in_cells.leaves_out = true;
        true
    }
    pub fn note_put_into_a_cell(&mut self, op: &Operand, v: Val) {
        if self.in_cells.assumed.is_some() {
            let into = self.entered(op.val).into_iter().map(|e| e.0).collect();
            let what = self.entered(v);
            self.note_put(into, what);
        }
    }
    fn note_put(&mut self, mut into: Vec<LocalId>, what: Vec<Entered>) {
        if into.is_empty() {
            into.push(NEW);
        }
        into.sort_unstable();
        into.dedup();
        let put = (into, what);
        if !self.in_cells.put.contains(&put) {
            self.in_cells.put.push(put);
        }
    }
    fn entered(&self, v: Val) -> Vec<Entered> {
        let mut found = vec![];
        let owned = self.s.sets.get(v.owned).len();
        for (i, t) in [v.owned, v.top, v.deep].into_iter().flat_map(|s| self.s.sets.get(s)).enumerate() {
            match self.s.tokens.all[*t as usize] {
                Token::Param { local, slot } if self.params.get(local.0 as usize).is_some_and(|i| *i != NOT_A_PARAM) => found.push((local, if i < owned { OWNED as u8 } else { slot })),
                Token::Param { .. } => {
                    found.push((NEW, 0));
                    found.extend(self.b.params.iter().flat_map(|l| [(*l, OWNED as u8), (*l, DEEP as u8)]));
                }
                _ => found.push((NEW, 0)),
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }
    fn cells_of_params(&mut self, v: Val) -> Set {
        let assumed = self.in_cells.assumed.clone().unwrap_or_default();
        let mut cells = Set::EMPTY;
        for t in self.s.sets.get(v.deep).to_vec() {
            let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { continue };
            let of = self.b.locals[local].ty;
            let k = self.props(of);
            if (k & (props::REFS | props::CHANNELS | props::GENERIC) != 0 || self.hands_out_cells(of)) && (slot as usize == OWNED || assumed.contains(&(local, OWNED as u8)) && k & props::O == 0) {
                let one = self.s.sets.one(t);
                cells = self.union(cells, one);
            }
        }
        cells
    }
    pub fn behind_a_cell(&mut self, v: Val, cell: Ty, content: Ty) -> Val {
        if self.props(cell) & props::LINKS == 0 || self.props(content) & props::REFS == 0 {
            return v;
        }
        let cells = self.cells_of_params(v);
        Val { owned: self.union(v.owned, cells), ..v }
    }
    pub fn out_of_cells(&mut self, mut v: Val, from: Sources, t: Ty, first: usize) -> Val {
        for i in first..self.pending.len().min(first + MAX_PARAMS) {
            let op = self.pending[i];
            if from & source(i - first, OWNED) == 0 || self.props(op.ty) & props::LINKS == 0 {
                continue;
            }
            let cells = self.cells_of_params(op.val);
            if !cells.is_empty() && self.may_lie_in_a_cell_of(op.ty, t) {
                v.owned = self.union(v.owned, cells);
            }
        }
        v
    }
    fn may_lie_in_a_cell_of(&self, holder: Ty, t: Ty) -> bool {
        let is_cell = |t: Ty| matches!(t.kind(), TyKind::Adt(d, _) if self.p.lang.items.get(&sym::REF) == Some(&d) || self.p.is_handle(d));
        let given = self.types_in(vec![t]);
        let cells = self.types_in(vec![holder]).into_iter().filter(|x| is_cell(*x));
        let inside = cells.flat_map(|c| if let TyKind::Adt(_, args) = c.kind() { args.to_vec() } else { vec![] }).collect();
        self.types_in(inside).into_iter().any(|x| is_open(x) || is_cell(x) && given.iter().any(|t| *t == x || is_open(*t)))
    }
    pub fn types_in(&self, mut all: Vec<Ty>) -> Vec<Ty> {
        let mut next = 0;
        while let Some(t) = all.get(next).copied() {
            next += 1;
            let mut add = |x: Ty| {
                if !all.contains(&x) {
                    all.push(x);
                }
            };
            match t.kind() {
                TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) => add(x),
                _ => parts(self.p, t, &mut add),
            }
        }
        all
    }
    pub fn note_moved_between_cells(&mut self, callee: Callee, first: usize) {
        if self.in_cells.assumed.is_none() || !self.reach {
            return;
        }
        let from = first - matches!(callee, Callee::Value(_)) as usize;
        for i in from..self.pending.len() {
            let op = self.pending[i];
            let what = self.entered(op.val);
            if self.runs_something(op.ty) {
                let given = self.pending[first..].to_vec().into_iter().flat_map(|op| self.entered(op.val));
                let into = given.map(|e| e.0).chain(self.b.params.iter().copied()).collect();
                self.note_put(into, what);
            } else if i >= first && !self.is_one_cell(op.ty) && self.links_in(callee, i, first) {
                let into = what.iter().map(|e| e.0).collect();
                self.note_put(into, what);
            }
        }
    }
    fn is_one_cell(&mut self, t: Ty) -> bool {
        match t.kind() {
            TyKind::View(x) => self.is_one_cell(x),
            TyKind::Adt(d, [x]) if self.p.lang.items.get(&sym::REF) == Some(&d) => self.props(*x) & (props::REFS | props::GENERIC) == 0 || self.is_one_cell(*x),
            _ => false,
        }
    }
    fn runs_something(&self, mut t: Ty) -> bool {
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        let none = Generics::default();
        let g = self.sig.map_or(&none, |s| &s.generics);
        let has_methods = |t: Ty| g.bounds.iter().any(|b| b.ty == t && self.p.traits.get(&b.trait_.def).is_none_or(|x| !x.methods.is_empty() || !x.supers.is_empty()));
        leads_to_one(self.p, t, &|t| match t.kind() {
            TyKind::Param(i, _) => has_methods(t) || g.params.get(i as usize).is_none_or(|q| !matches!(q.kind, GenericKind::Type)),
            TyKind::Fn(_) | TyKind::Any(_) | TyKind::Opaque(..) | TyKind::Assoc { .. } => true,
            _ => false,
        })
    }
}
