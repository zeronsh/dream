use crate::check::{Checker, Operand};
use crate::flow::{self, Flows};
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::token::Token;
use dream_base::{Span, sym};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Region {
    Caller,
    Provided(usize),
    Closure(usize),
    Unknown,
}

impl<'a> Checker<'a> {
    fn region_of(&self, token: u32) -> Region {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        match self.s.tokens.all[token as usize] {
            Token::Region { handler } => {
                let at = self.provides.iter().position(|(s, h)| *h == handler && matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc));
                at.map_or(Region::Unknown, Region::Provided)
            }
            Token::Caller { alloc: true } if !Flows::contract(self.p, self.def).1 && !self.sig.is_some_and(|s| s.generator.is_some()) => Region::Caller,
            Token::Param { local, slot } if [flow::OWNED, flow::TOP, flow::DEEP].contains(&(slot as usize)) && self.param_index(local).is_some() && !self.is_handler_self(local) => Region::Caller,
            Token::Param { local, slot } if slot as usize != flow::PLACE && self.param_index(local).is_none() => self.closure_param(local).map_or(Region::Unknown, |(run, _)| Region::Closure(run)),
            _ => Region::Unknown,
        }
    }

    pub fn link(&mut self, op: &Operand, v: Val, span: Span) -> bool {
        if !self.reach || v.is_none() || op.poison != 0 {
            return true;
        }
        let known = self.diags.len();
        let homes = self.s.sets.get(op.val.owned).to_vec();
        if self.props(op.ty) & props::LINKS != 0
            && let Some(first) = homes.first()
        {
            let home = self.region_of(*first);
            let same = |c: &Self, t: &u32| c.region_of(*t) == home && home != Region::Unknown;
            let given = if self.props(op.ty) & props::VIEWS_OWNED != 0 { v.all(&mut self.s.sets) } else { v.owned };
            let given = self.s.sets.get(given).to_vec();
            let odd = given.iter().find(|t| !same(self, t)).copied().or_else(|| homes.iter().find(|t| !same(self, t)).copied().filter(|_| !given.is_empty()));
            if let Some(t) = odd {
                self.report_link(t, op.ty, span);
                return false;
            }
        }
        if self.props(op.ty) & props::V1 != 0 {
            let views = v.views(&mut self.s.sets);
            for t in self.s.sets.get(views).to_vec() {
                if !homes.iter().all(|h| self.outlives_cell(t, *h)) {
                    self.report_link(t, op.ty, span);
                    return false;
                }
            }
        }
        let deep = v.views(&mut self.s.sets);
        for h in homes {
            if let Token::Param { local, .. } = self.s.tokens.all[h as usize]
                && self.param_index(local).is_some()
            {
                self.check_param_store(local, Val { top: Set::EMPTY, deep, ..v }, span);
            }
        }
        self.diags.len() == known
    }
    pub fn kept_in_cells_of(&mut self, cells: Set, views: Set) -> Set {
        if self.s.sets.get(cells).iter().any(|c| matches!(self.region_of(*c), Region::Provided(_))) {
            return views;
        }
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| !matches!(tokens.all[t as usize], Token::Param { slot, .. } if slot as usize == flow::PLACE))
    }
    fn outlives_cell(&self, view: u32, cell: u32) -> bool {
        let home = self.region_of(cell);
        if !matches!(home, Region::Caller | Region::Provided(_)) {
            return false;
        }
        match self.s.tokens.all[view as usize] {
            Token::Loan { .. } => false,
            Token::Region { .. } => matches!((self.region_of(view), home), (Region::Provided(outer), Region::Provided(inner)) if outer <= inner),
            Token::Param { local, slot } => self.param_index(local).is_some() && (slot as usize != flow::PLACE || matches!(home, Region::Provided(_))),
            Token::Caller { alloc } => alloc || matches!(home, Region::Provided(_)),
        }
    }
}
