use crate::check::{Checker, Late, Operand, Place};
use crate::flow::{DEEP, OWNED, PLACE, TOP};
use crate::token::Token;
use dream_base::{Diag, Span};
use dream_thir::*;

impl Checker<'_> {
    pub fn check_jump(&mut self, e: ExprId, first: usize) {
        if !self.reach {
            return;
        }
        let span = self.span(e);
        if let Some(late) = self.defers.iter().rev().find_map(|d| if let Late::Run(late) = d.what { Some(late) } else { None }) {
            let d = Diag::error("E0307", span, "a jump cannot leave a function whose `defer` still waits").label(self.span(late), "runs when the function is left");
            return self.report(d.note("nothing of this function is left after `become`: do the work before the jump, or write `return f(..)`"));
        }
        if let Some((_, handler)) = self.provides.last().copied() {
            let d = Diag::error("E0307", span, "a jump cannot leave a `provide` block").label(self.b.locals[handler].span, "this handler lives in the function that would be gone");
            return self.report(d.note("let the caller provide the service, or write `return f(..)`"));
        }
        for k in first..self.pending.len() {
            let op = self.pending[k];
            if !self.outlives_the_frame(&op) {
                return;
            }
        }
    }
    fn outlives_the_frame(&mut self, op: &Operand) -> bool {
        let span = self.span(op.expr);
        let by_place = op.place.is_some() && !op.sliced && (op.mode == Mode::Mut || !self.is_copy(op.ty));
        for slot in [OWNED, TOP, DEEP, if by_place { PLACE } else { TOP }] {
            let set = self.slot_of(op, slot);
            if let Some(t) = self.first_forbidden(set, !0, false) {
                match op.place {
                    Some(pl) if slot == PLACE && matches!(self.s.tokens.all[t as usize], Token::Loan { root, .. } if root == pl.root) => self.report_lent(&pl, op.mode, span),
                    _ => self.report_escape(t, DEEP, span, "what the jump takes along"),
                }
                return false;
            }
        }
        true
    }
    fn report_lent(&mut self, pl: &Place, mode: Mode, span: Span) {
        let name = self.path_text(pl.root, pl.path);
        let d = Diag::error("E0307", span, format!("the jump would lend `{name}`, which ends with this function"));
        let what = if self.kind_of(pl.root) == Some(LocalKind::Param(Mode::Move)) { "owned by this function" } else { "local variable" };
        let d = if self.is_body_local(pl.root) { d.label(self.b.locals[LocalId(pl.root)].span, what) } else { d };
        let help = if mode == Mode::Mut { "what a function changes after a jump must come from the caller: take it as a `mut` parameter" } else { "give it away with `move`, take it as a parameter, or write `return f(..)`" };
        self.report(d.note(help));
    }
}
