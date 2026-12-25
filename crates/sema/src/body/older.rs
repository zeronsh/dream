use super::*;
use ast::{BinOp, ExprKind as Ast};

const RANGE: &str = "`copy_within` takes a range of elements now: `copy_within(from..from + count, to)`";
pub const TREES_ARE_READ: &str = "`Value.parse` makes a tree that is only read; one that is built and changed is an `enum` of your own with `impl Json`, and `json.Writer` writes a text without a tree";

impl Fcx<'_> {
    pub fn repair_older_call(&mut self, told: usize, callee: DefId, given: &[ast::Arg], name: Span, first: usize) {
        if self.diags.len() == told || !self.cx.comes_with_the_compiler(callee) || given.iter().any(|g| g.mode != ast::Mode::Read) {
            return;
        }
        let named = |names: &[&str]| given.len() == names.len() && given.iter().zip(names).all(|(g, n)| g.name.is_none() || g.name.sym.as_str() == *n);
        let module = self.cx.p.path(self.cx.module_of(callee));
        let (called, module) = (self.cx.name(callee), module.rsplit('.').next().unwrap_or(""));
        let d = std::mem::replace(&mut self.diags[told], Diag::error("E0203", name, ""));
        self.diags[told] = match called.as_str() {
            "copy_within" if module == "slice" && named(&["from", "count", "to"]) => {
                let (from, count) = (given[0].value, given[1].value);
                let place = self.ast.exprs[from].span.to(self.ast.exprs[count].span);
                match self.range_of(from, count).filter(|_| self.is_only_read(from, first)) {
                    Some(range) => d.note(RANGE).replace(place, range),
                    None if self.source_of(from).is_empty() => d.note(RANGE),
                    None => d.note(RANGE).note(format!("`{}` would run twice: give its value a name first", self.source_of(from))),
                }
            }
            "run" if matches!(module, "vulkan" | "metal") && named(&["kernel", "count"]) => d.note("`dispatch` runs a kernel that was compiled before").replace(name, "dispatch"),
            _ => d,
        };
    }
    pub fn is_older_member(&mut self, e: ast::ExprId, recv: ast::ExprId, t: Ty, name: ast::Ident, args: &[ast::Arg]) -> bool {
        let sign = match name.sym.as_str() {
            "scale" => "*",
            "split" => "/",
            _ => return false,
        };
        let ([by], Some((d, _))) = (args, self.zonk(t).as_adt()) else { return false };
        if !self.cx.in_std(d) || self.cx.name(d).as_str() != "Duration" {
            return false;
        }
        let by = match self.ast.exprs[by.value].kind {
            Ast::Binary(..) => format!("({})", self.source_of(by.value)),
            _ => self.source_of(by.value).to_string(),
        };
        let span = self.ast.exprs[e].span;
        let written = format!("{} {sign} {by}", self.source_of(recv));
        let written = if self.binds_closer_than_a_product(e) { format!("({written})") } else { written };
        let d = Diag::error("E0112", name.span, format!("`Duration` has no field or method `{}`", name.sym));
        self.diags.push(d.note(format!("a time is counted with `{sign}`, as numbers are")).replace(span, written));
        true
    }
    pub fn surface_of_a_window(&self, d: Diag, span: Span, want: DefId, got: DefId) -> Diag {
        let is = |d: DefId, name: &str| self.cx.name(d).as_str() == name && self.cx.comes_with_the_compiler(d) && !self.cx.in_std(d);
        if !is(want, "Surface") || !is(got, "Window") {
            return d;
        }
        let d = d.note("`surface(window)` of `ui.surface` gives it").insert_before(span, "surface(").insert_after(span, ")");
        if self.cx.lookup(self.scope, Symbol::intern("surface"), VAL).val.is_none() { self.cx.with_use(d, "ui.surface.surface") } else { d }
    }
    pub fn with_its_move(&self, s: Span) -> Span {
        let whole = self.cx.with_word_before(s, "move");
        let text = self.cx.sm.text(whole);
        Span::new(whole.lo + (text.len() - text.trim_start().len()) as u32, whole.hi)
    }
    pub fn is_part_of_a_json_tree(&self, t: Ty) -> bool {
        t.as_adt().is_some_and(|(d, _)| ["std.jsonindex.Items", "std.jsonindex.Fields"].contains(&&*self.cx.p.path(d)))
    }
    fn source_of(&self, e: ast::ExprId) -> &str {
        self.cx.sm.text(self.ast.exprs[e].span)
    }
    fn bare(&self, mut e: ast::ExprId) -> ast::ExprId {
        while let Ast::Paren(x) = self.ast.exprs[e].kind {
            e = x;
        }
        e
    }
    fn is_written_twice(&self, e: ast::ExprId) -> bool {
        match self.ast.exprs[e].kind {
            Ast::Int { .. } | Ast::Path(_) => true,
            Ast::Field(x, _) | Ast::Paren(x) | Ast::Cast(x, _) => self.is_written_twice(x),
            Ast::Index(a, b) | Ast::Binary(_, a, b) => self.is_written_twice(a) && self.is_written_twice(b),
            _ => false,
        }
    }
    fn is_only_read(&self, e: ast::ExprId, first: usize) -> bool {
        let whole = self.ast.exprs[e].span;
        self.is_written_twice(e) && !self.body.exprs.raw[first..].iter().any(|x| whole.lo <= x.span.lo && x.span.hi <= whole.hi && matches!(x.kind, ExprKind::Call { .. }))
    }
    fn added(&self, e: ast::ExprId) -> String {
        let text = self.source_of(e);
        match self.ast.exprs[e].kind {
            Ast::Binary(op, ..) if !matches!(op, BinOp::Add | BinOp::Mul | BinOp::Div | BinOp::Rem) => format!("({text})"),
            Ast::If { .. } | Ast::Match { .. } | Ast::Block { .. } | Ast::Else { .. } | Ast::Catch { .. } => format!("({text})"),
            _ => text.to_string(),
        }
    }
    fn range_of(&self, from: ast::ExprId, count: ast::ExprId) -> Option<String> {
        let (a, n) = (self.source_of(from), self.source_of(count));
        let is_same = |x: ast::ExprId, y: ast::ExprId| self.source_of(self.bare(x)) == self.source_of(self.bare(y));
        if a.is_empty() || n.is_empty() {
            return None;
        }
        if let Ast::Binary(BinOp::Sub, end, start) = self.ast.exprs[self.bare(count)].kind
            && is_same(start, from)
        {
            return Some(format!("{a}..{}", self.source_of(end)));
        }
        Some(match self.ast.exprs[self.bare(from)].kind {
            Ast::Binary(BinOp::Sub, end, less) if is_same(less, count) => format!("{a}..{}", self.source_of(end)),
            Ast::Int { value: 0, .. } => format!("{a}..{}", self.added(count)),
            Ast::Binary(BinOp::Sub, ..) => format!("{a}..{a} + {}", self.added(count)),
            _ => format!("{a}..{} + {}", self.added(from), self.added(count)),
        })
    }
    fn binds_closer_than_a_product(&self, e: ast::ExprId) -> bool {
        let span = self.ast.exprs[e].span;
        let around = self.ast.exprs.raw.iter().filter(|x| x.span.lo <= span.lo && span.hi <= x.span.hi && x.span != span).min_by_key(|x| x.span.hi - x.span.lo);
        around.is_some_and(|x| match x.kind {
            Ast::Unary(..) | Ast::Cast(..) | Ast::Propagate(_) | Ast::Field(..) => true,
            Ast::Binary(op, ..) => matches!(op, BinOp::Mul | BinOp::Div | BinOp::Rem),
            Ast::Method { recv, .. } | Ast::Index(recv, _) => recv == e,
            _ => false,
        })
    }
}
