use crate::check::{Checker, Operand};
use crate::flow;
use crate::props;
use crate::refs::Region;
use crate::token::Token;
use dream_base::Span;
use dream_thir::*;

pub struct Put {
    by: ClosureId,
    token: u32,
    into: Ty,
}

impl Checker<'_> {
    pub fn note_put_through_params(&mut self, params: &[LocalId], given: &[u32], into: Ty) {
        for l in params {
            if self.param_index(*l).is_none() && let Some((r, _)) = self.closure_param(*l) {
                let by = self.runs[r].closure;
                self.note_put_by(by, given, into);
            }
        }
    }
    fn note_put_by(&mut self, by: ClosureId, given: &[u32], into: Ty) {
        for t in given {
            let is_loan = matches!(self.s.tokens.all[*t as usize], Token::Loan { .. });
            if !is_loan && self.region_of(*t) != Region::Caller && !self.put_through.iter().any(|x| x.by == by && x.token == *t && x.into == into) {
                self.put_through.push(Put { by, token: *t, into });
            }
        }
    }
    fn puts_of(&mut self, t: Ty, op: &Operand) -> Vec<(u32, Ty)> {
        let mut by = vec![];
        t.any(&mut |x| {
            if let TyKind::Closure(_, i, _) = x.kind() {
                by.push(i);
            }
            false
        });
        let is_hidden = flow::leads_to_one(self.p, t, &|t| matches!(t.kind(), TyKind::Fn(_) | TyKind::Any(_) | TyKind::Opaque(..)));
        let held = op.val.all(&mut self.s.sets);
        let held = self.s.sets.get(held).to_vec();
        let is_put = |c: &Self, x: &Put| by.contains(&x.by.0) || is_hidden && (held.contains(&x.token) || c.of_closure(x.token) == Some(x.by));
        self.put_through.iter().filter(|x| is_put(self, x)).map(|x| (x.token, x.into)).collect()
    }
    fn of_closure(&self, t: u32) -> Option<ClosureId> {
        let Token::Param { local, .. } = self.s.tokens.all[t as usize] else { return None };
        self.b.closures.iter_enumerated().find(|(_, c)| c.params.iter().any(|q| q.local == local)).map(|x| x.0)
    }
    pub fn check_put_by_callbacks(&mut self, callee: Callee, first: usize, span: Span) {
        if !self.reach || self.put_through.is_empty() {
            return;
        }
        let given = self.pending[first..].to_vec();
        let mut runs: Vec<(Option<usize>, Vec<(u32, Ty)>)> = vec![];
        if let Callee::Value(f) = callee {
            let kept = self.pending[first - 1];
            let puts = self.puts_of(self.called_type(f), &kept);
            runs.push((None, puts));
        }
        for (i, op) in given.iter().enumerate() {
            let puts = self.puts_of(op.ty, op);
            runs.push((Some(i), puts));
        }
        for (i, puts) in runs {
            for (token, into) in puts {
                for (j, place) in given.iter().enumerate() {
                    if Some(j) == i || !self.may_bring_a_place(place.ty) {
                        continue;
                    }
                    let brought = if self.of_closure(token).is_none() { vec![token] } else { self.brought_beside(&given, &[Some(j), i], into) };
                    if let Some(t) = self.ends_before_its_place(&brought, place, into) {
                        let known = self.diags.len();
                        self.report_shared_store(t, into, span);
                        for d in self.diags.drain(known..) {
                            self.reported.remove(&(d.code, d.span));
                            self.told_late.push(d);
                        }
                        return;
                    }
                }
            }
        }
    }
    pub fn tell_what_callbacks_put(&mut self) {
        for d in std::mem::take(&mut self.told_late) {
            if !self.diags.iter().any(|x| x.severity == dream_base::Severity::Error && x.span.lo <= d.span.hi && d.span.lo <= x.span.hi) {
                self.diags.push(d);
            }
        }
    }
    fn may_bring_a_place(&mut self, t: Ty) -> bool {
        self.props(t) & (props::CHANNELS | props::GENERIC) != 0 || self.hands_out_cells(t)
    }
    fn brought_beside(&mut self, given: &[Operand], but: &[Option<usize>], into: Ty) -> Vec<u32> {
        let mut out = vec![];
        for (k, op) in given.iter().enumerate() {
            if !but.contains(&Some(k)) {
                let v = self.accepted(op.val, into);
                let all = v.all(&mut self.s.sets);
                out.extend(self.s.sets.get(all).iter().copied().filter(|t| matches!(self.region_of(*t), Region::Provided(_))));
            }
        }
        out
    }
    fn ends_before_its_place(&mut self, brought: &[u32], place: &Operand, into: Ty) -> Option<u32> {
        let (homes, held) = self.homes_of_a_place(place);
        for h in &homes {
            if let Some(by) = self.of_closure(*h) {
                self.note_put_by(by, brought, into);
            }
        }
        let homes: Vec<u32> = homes.into_iter().filter(|h| self.of_closure(*h).is_none()).collect();
        let is_one_of_many = self.may_own_what_many_lead_to(into);
        brought.iter().copied().find(|t| (is_one_of_many || !held.contains(t)) && !homes.iter().all(|h| h == t || self.outlives_cell(*t, *h)))
    }
    fn homes_of_a_place(&mut self, op: &Operand) -> (Vec<u32>, Vec<u32>) {
        let found = self.reached_by(op);
        let mut homes = self.homes_of_channels(op.val, op.ty);
        let mut held = op.val.all(&mut self.s.sets);
        for l in found.locals.into_iter().chain(found.passed).filter(|l| self.is_body_local(*l)).collect::<Vec<_>>() {
            let (v, of) = (self.s.state.cells[l as usize].val, self.b.locals[LocalId(l)].ty);
            let more = self.homes_of_channels(v, of);
            homes = self.union(homes, more);
            let more = v.all(&mut self.s.sets);
            held = self.union(held, more);
        }
        let homes = self.regions(homes);
        let homes = self.that_may_hold_cells(homes);
        (self.s.sets.get(homes).to_vec(), self.s.sets.get(held).to_vec())
    }
}
