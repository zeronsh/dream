use crate::damage::{Damage, Stage};
use crate::diagnostics;
use crate::state::Found;
use dream_ast::Sheet;
use dream_base::{Diag, SourceMap, Span};
use dream_thir::{DefId, Program};

const RUNS_INTO: &str = "E0221";

pub struct Judge<'a> {
    pub asts: &'a [Sheet],
    pub sources: &'a SourceMap,
    pub real: Option<&'a SourceMap>,
    pub first: usize,
    pub damage: Damage,
}

pub type Owned = Vec<(DefId, Diag)>;

pub struct Judged {
    pub failed: bool,
    pub left_out: Vec<DefId>,
}

fn without_what_ran_into(told: &[Diag]) -> Vec<Diag> {
    let ran_into = |l: &(Span, String)| told.iter().any(|d| d.is_error() && d.code != RUNS_INTO && d.span.lo <= l.0.lo && l.0.lo < d.span.hi);
    told.iter().filter(|d| d.code != RUNS_INTO || !d.labels.iter().any(ran_into)).cloned().collect()
}

impl Judge<'_> {
    pub fn settled(&self, diags: Vec<Diag>) -> Vec<Diag> {
        if self.real.is_none() { diags } else { diags.into_iter().map(|d| d.settled(self.sources)).collect() }
    }
    fn shown_in(&self) -> &SourceMap {
        self.real.unwrap_or(self.sources)
    }
    pub fn hold(&self, diags: Vec<Diag>) -> bool {
        diagnostics::hold(self.settled(diags), self.shown_in())
    }
    fn by_place(&self, program: &Program, found: &[(DefId, Diag)]) -> Vec<Diag> {
        let mut found: Vec<_> = found.iter().collect();
        found.sort_by_cached_key(|f| program.defs.get(f.0).map(|d| (self.sources.settled_span(d.span), d.span.lo)));
        found.into_iter().map(|f| f.1.clone()).collect()
    }
    pub fn uncaused<'d>(&self, diags: impl IntoIterator<Item = &'d Diag>) -> Vec<Diag> {
        diags.into_iter().filter(|d| !self.damage.caused(d, self.sources)).cloned().collect()
    }

    pub fn text(&mut self, found: &Found) {
        if self.hold(found.parsed.clone()) {
            self.damage.add(&found.parsed, Stage::Parsed, self.asts, self.sources);
        }
        if self.hold(self.uncaused(&found.expanded)) {
            self.damage.add(&found.expanded, Stage::Expanded, self.asts, self.sources);
        }
    }

    pub fn bodies(&mut self, program: &mut Program, found: &mut Found, unfinished: Option<&[DefId]>, borrow: impl FnOnce(&Program, &[DefId]) -> Owned, prove: impl FnOnce(&mut Program, &[DefId], &mut Found) -> Option<()>) -> Option<Judged> {
        let told = without_what_ran_into(&[&found.headers, &found.checked].map(|f| self.by_place(program, f)).concat());
        let news = self.settled(crate::damage::beyond_imports(self.uncaused(&told), self.asts, self.sources));
        diagnostics::hold(dream_sema::arrange(news, self.shown_in()), self.shown_in());
        self.damage.add(found.headers.iter().chain(&found.checked).map(|f| &f.1), Stage::Expanded, self.asts, self.sources);
        let mut left_out = self.leave_out(program, unfinished);
        found.borrowed = borrow(program, &left_out);
        if self.hold(self.by_place(program, &found.borrowed)) {
            self.damage.add(found.borrowed.iter().map(|f| &f.1), Stage::Expanded, self.asts, self.sources);
        }
        left_out.extend(self.leave_out(program, unfinished));
        prove(program, &left_out, found)?;
        let mut unproven = found.proven.clone();
        self.damage.forget_caused(program, &mut unproven);
        let failed = self.hold(self.by_place(program, &unproven)) || !self.damage.is_empty();
        Some(Judged { failed, left_out })
    }

    fn leave_out(&mut self, program: &mut Program, unfinished: Option<&[DefId]>) -> Vec<DefId> {
        if self.damage.is_empty() {
            program.left_out.clear();
            return vec![];
        }
        self.damage.leave_out(program, self.first, unfinished, self.sources)
    }
}
