use dream_ast::*;
use dream_base::{Symbol, sym};
use std::fmt::Write;

fn escaped(s: Symbol) -> String {
    let mut out = String::new();
    for b in s.as_str().bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b' '..=b'~' => out.push(b as char),
            _ => _ = write!(out, "\\x{b:02x}"),
        }
    }
    out
}

pub fn tokens(ast: &Ast, base: u32) -> String {
    let mut out = String::new();
    for t in ast.tokens.iter() {
        let _ = write!(out, "{} {} {:?}{}{}", t.lo - base, t.hi - base, t.kind, if t.nl { " nl" } else { "" }, if t.ws { " ws" } else { "" });
        if t.kind.is_open() {
            let _ = write!(out, " {}", t.val as i32);
        } else if t.val != sym::EMPTY.0 {
            let _ = write!(out, " {}", escaped(t.sym()));
        }
        out.push('\n');
    }
    out
}

pub fn tree(ast: &Ast, base: u32) -> String {
    let mut d = Dump { ast, base, out: String::new(), depth: 0 };
    for i in &ast.root {
        d.item(*i);
    }
    let _ = writeln!(d.out, "{} tokens, {} items, {} statements, {} expressions, {} patterns, {} types", ast.tokens.len(), ast.items.len(), ast.stmts.raw.len(), ast.exprs.len(), ast.pats.len(), ast.tys.len());
    d.out
}

struct Dump<'a> {
    ast: &'a Ast,
    base: u32,
    out: String,
    depth: usize,
}

impl Dump<'_> {
    fn line(&mut self, span: Option<dream_base::Span>, text: &str) {
        self.out.extend(std::iter::repeat_n("  ", self.depth));
        self.out.push_str(text);
        if let Some(s) = span {
            let _ = write!(self.out, " {}..{}", s.lo.wrapping_sub(self.base) as i32, s.hi.wrapping_sub(self.base) as i32);
        }
        self.out.push('\n');
    }
    fn inside(&mut self, f: impl FnOnce(&mut Self)) {
        self.depth += 1;
        f(self);
        self.depth -= 1;
    }
    fn path(&self, p: Path) -> String {
        self.ast.path_string(p)
    }
    fn part(&mut self, name: &str, f: impl FnOnce(&mut Self)) {
        self.line(None, name);
        self.inside(f);
    }
    fn path_args(&mut self, p: Path) {
        for s in &self.ast.segs[p.segs] {
            self.generic_args(s.args);
        }
    }
    fn generic_args(&mut self, l: dream_base::List<GenericArg>) {
        for a in &self.ast.generic_args[l] {
            match *a {
                GenericArg::Ty(t) => self.ty(t),
                GenericArg::Const(e) => self.expr(e),
                GenericArg::Is(n, t) => {
                    self.line(Some(n.span), &format!("is {}", n.sym));
                    self.inside(|d| d.ty(t));
                }
            }
        }
    }
    fn opt_expr(&mut self, name: &str, e: ExprId) {
        if e.is_some() {
            self.part(name, |d| d.expr(e));
        }
    }
    fn opt_ty(&mut self, name: &str, t: TyId) {
        if t.is_some() {
            self.part(name, |d| d.ty(t));
        }
    }
    fn tys(&mut self, name: &str, l: dream_base::List<TyId>) {
        if !l.is_empty() {
            self.part(name, |d| d.ast.ty_lists[l].iter().for_each(|t| d.ty(*t)));
        }
    }
    fn exprs(&mut self, l: dream_base::List<ExprId>) {
        for e in &self.ast.expr_lists[l] {
            self.expr(*e);
        }
    }

    fn attrs(&mut self, l: dream_base::List<Attr>) {
        for a in &self.ast.attrs[l] {
            self.line(Some(a.span), &format!("@{}", a.name.sym));
            self.inside(|d| d.exprs(a.args));
        }
    }
    fn generics(&mut self, g: Generics) {
        for p in &self.ast.generic_params[g.params] {
            self.line(Some(p.name.span), &format!("generic {}", p.name.sym));
            self.inside(|d| {
                d.tys("bounds", p.bounds);
                d.opt_ty("const", p.const_ty);
            });
        }
        for w in &self.ast.wheres[g.wheres] {
            self.part("where", |d| {
                d.ty(w.ty);
                d.tys("bounds", w.bounds);
            });
        }
    }
    fn params(&mut self, l: dream_base::List<Param>) {
        for p in &self.ast.params[l] {
            self.line(Some(p.name.span), &format!("param {}{}", mode(p.mode), p.name.sym));
            self.inside(|d| {
                d.opt_ty("type", p.ty);
                d.from(p.from);
                d.opt_expr("default", p.default);
            });
        }
    }
    fn from(&mut self, l: dream_base::List<Ident>) {
        for name in &self.ast.idents[l] {
            self.line(Some(name.span), &format!("from {}", name.sym));
        }
    }
    fn fields(&mut self, l: dream_base::List<FieldDecl>) {
        for f in &self.ast.fields[l] {
            self.line(Some(f.name.span), &format!("{}field {}", if f.ghost { "ghost " } else { "" }, f.name.sym));
            self.inside(|d| {
                d.attrs(f.attrs);
                d.ty(f.ty);
                d.from(f.from);
                d.opt_expr("default", f.default);
            });
        }
    }
    fn use_tree(&mut self, u: &UseTree) {
        let path: Vec<&str> = self.ast.idents[u.path].iter().map(|i| i.sym.as_str()).collect();
        self.line(Some(u.alias.span), &format!("use {} as {}{}", path.join("."), u.alias.sym, if u.braced { " braced" } else { "" }));
        self.inside(|d| d.ast.uses[u.children].iter().for_each(|c| d.use_tree(c)));
    }
    fn items(&mut self, l: dream_base::List<ItemId>) {
        for i in &self.ast.item_lists[l] {
            self.item(*i);
        }
    }
    fn item(&mut self, id: ItemId) {
        let i = self.ast.items[id];
        let word = match i.kind {
            ItemKind::Error => "error",
            ItemKind::Fn(f) => match f.flavor {
                FnFlavor::Normal => "fn",
                FnFlavor::Comptime => "comptime fn",
                FnFlavor::Ghost => "ghost fn",
                FnFlavor::Macro => "macro",
            },
            ItemKind::Struct { linear: true, .. } => "linear struct",
            ItemKind::Struct { tuple: true, .. } => "tuple struct",
            ItemKind::Struct { .. } => "struct",
            ItemKind::Enum { .. } => "enum",
            ItemKind::TypeAlias { .. } => "type",
            ItemKind::Const { .. } => "const",
            ItemKind::Trait { .. } => "trait",
            ItemKind::Service { .. } => "service",
            ItemKind::Impl { .. } => "impl",
            ItemKind::Foreign { .. } => "foreign",
            ItemKind::Law { .. } => "law",
            ItemKind::Test { .. } => "test",
            ItemKind::Use(_) => "use",
            ItemKind::MacroCall { .. } => "macro call",
        };
        self.line(Some(i.span), &format!("{}{word} {} [{} {}]", if i.is_pub { "pub " } else { "" }, escaped(i.name.sym), i.tokens.start, i.tokens.end));
        self.inside(|d| {
            d.attrs(i.attrs);
            match i.kind {
                ItemKind::Error => {}
                ItemKind::Fn(f) => {
                    d.generics(f.generics);
                    d.params(f.params);
                    d.opt_ty("returns", f.ret);
                    d.from(f.from);
                    d.tys("needs", f.needs);
                    d.tys("fails", f.fails);
                    d.from(f.fails_from);
                    for (name, l) in [("requires", f.requires), ("ensures", f.ensures)] {
                        for e in &d.ast.expr_lists[l] {
                            d.opt_expr(name, *e);
                        }
                    }
                    d.opt_expr("body", f.body);
                }
                ItemKind::Struct { generics, fields, invariants, .. } => {
                    d.generics(generics);
                    d.fields(fields);
                    d.ast.expr_lists[invariants].iter().for_each(|e| d.opt_expr("invariant", *e));
                }
                ItemKind::Enum { generics, variants } => {
                    d.generics(generics);
                    for v in &d.ast.variants[variants] {
                        d.line(Some(v.name.span), &format!("variant {} {:?}", v.name.sym, v.shape));
                        d.inside(|d| {
                            d.attrs(v.attrs);
                            d.fields(v.fields);
                        });
                    }
                }
                ItemKind::TypeAlias { generics, ty, bounds } => {
                    d.generics(generics);
                    d.tys("bounds", bounds);
                    d.opt_ty("is", ty);
                }
                ItemKind::Const { ty, value } => {
                    d.opt_ty("type", ty);
                    d.opt_expr("value", value);
                }
                ItemKind::Trait { generics, supers, items } => {
                    d.generics(generics);
                    d.tys("supers", supers);
                    d.items(items);
                }
                ItemKind::Service { generics, items } => {
                    d.generics(generics);
                    d.items(items);
                }
                ItemKind::Impl { generics, of, ty, items } => {
                    d.generics(generics);
                    d.opt_ty("of", of);
                    d.opt_ty("for", ty);
                    d.items(items);
                }
                ItemKind::Foreign { library, items, .. } => {
                    d.line(None, &format!("library {}", escaped(library)));
                    d.items(items);
                }
                ItemKind::Law { params, body } => {
                    d.params(params);
                    d.expr(body);
                }
                ItemKind::Test { params, requires, body } => {
                    if !params.is_empty() {
                        d.params(params);
                    }
                    d.ast.expr_lists[requires].iter().for_each(|e| d.opt_expr("requires", *e));
                    d.opt_expr("body", body);
                }
                ItemKind::Use(u) => d.use_tree(&u),
                ItemKind::MacroCall { path, tokens } => d.macro_call(path, tokens),
            }
        });
    }
    fn macro_call(&mut self, p: Path, tokens: TokenRange) {
        let name = self.path(p);
        self.line(Some(p.span), &format!("{name}! [{} {}]", tokens.start, tokens.end));
        self.inside(|d| d.path_args(p));
    }

    fn ty(&mut self, id: TyId) {
        let t = self.ast.tys[id];
        let word = match t.kind {
            TyKind::Error => "error type".into(),
            TyKind::Infer => "type _".into(),
            TyKind::Path(p) => format!("type {}", self.path(p)),
            TyKind::Slice(_) => "slice type".into(),
            TyKind::Array(..) => "array type".into(),
            TyKind::Tuple(_) => "tuple type".into(),
            TyKind::Option(_) => "option type".into(),
            TyKind::Mut(_) => "mut type".into(),
            TyKind::View(_) => "view type".into(),
            TyKind::Any(_) => "any type".into(),
            TyKind::Shared(_) => "shared service".into(),
            TyKind::Fn { kind, .. } => format!("fn type {kind:?}"),
            TyKind::MacroCall { .. } => "macro type".into(),
        };
        self.line(Some(t.span), &word);
        self.inside(|d| match t.kind {
            TyKind::Error | TyKind::Infer => {}
            TyKind::Path(p) => d.path_args(p),
            TyKind::Slice(t) | TyKind::Option(t) | TyKind::Mut(t) | TyKind::View(t) | TyKind::Shared(t) => d.ty(t),
            TyKind::Array(t, n) => {
                d.ty(t);
                d.expr(n);
            }
            TyKind::Tuple(l) | TyKind::Any(l) => d.ast.ty_lists[l].iter().for_each(|t| d.ty(*t)),
            TyKind::Fn { params, ret, from, needs, fails, fails_from, like, .. } => {
                for p in &d.ast.fn_ty_params[params] {
                    d.part(&format!("param {}{}", mode(p.mode), p.name.sym), |d| {
                        d.ty(p.ty);
                        d.from(p.from);
                    });
                }
                d.opt_ty("returns", ret);
                d.from(from);
                d.tys("needs", needs);
                d.tys("fails", fails);
                d.from(fails_from);
                if let Some(p) = like {
                    let name = d.path(p);
                    d.line(Some(p.span), &format!("like {name}"));
                }
            }
            TyKind::MacroCall { path, tokens } => d.macro_call(path, tokens),
        });
    }

    fn pats(&mut self, l: dream_base::List<PatId>) {
        for p in &self.ast.pat_lists[l] {
            self.pat(*p);
        }
    }
    fn pat(&mut self, id: PatId) {
        let p = self.ast.pats[id];
        let word = match p.kind {
            PatKind::Error => "error pattern".into(),
            PatKind::Wild => "wild".into(),
            PatKind::Bind { name, mode: m, .. } => format!("bind {}{}", mode(m), name.sym),
            PatKind::Lit(_) => "literal pattern".into(),
            PatKind::Range { inclusive, .. } => format!("range pattern{}", if inclusive { " inclusive" } else { "" }),
            PatKind::Tuple(_) => "tuple pattern".into(),
            PatKind::Seq { .. } => "sequence".into(),
            PatKind::Path(p) => format!("path pattern {}", self.path(p)),
            PatKind::TupleVariant { path, .. } => format!("variant pattern {}", self.path(path)),
            PatKind::Record { path, rest, .. } => format!("record pattern {}{}", self.path(path), if rest { " .." } else { "" }),
            PatKind::Or(_) => "or".into(),
            PatKind::MacroCall { .. } => "macro pattern".into(),
        };
        self.line(Some(p.span), &word);
        self.inside(|d| match p.kind {
            PatKind::Error | PatKind::Wild => {}
            PatKind::Bind { sub, .. } => {
                if sub.is_some() {
                    d.pat(sub);
                }
            }
            PatKind::Lit(e) => d.expr(e),
            PatKind::Range { lo, hi, .. } => {
                d.opt_expr("from", lo);
                d.opt_expr("to", hi);
            }
            PatKind::Tuple(l) | PatKind::Or(l) => d.pats(l),
            PatKind::Seq { before, rest, after } => {
                d.pats(before);
                if let Some(r) = rest {
                    d.part("rest", |d| {
                        if r.is_some() {
                            d.pat(r);
                        }
                    });
                }
                d.pats(after);
            }
            PatKind::Path(p) => d.path_args(p),
            PatKind::TupleVariant { path, pats } => {
                d.path_args(path);
                d.pats(pats);
            }
            PatKind::Record { path, fields, .. } => {
                d.path_args(path);
                for f in &d.ast.field_pats[fields] {
                    d.line(Some(f.name.span), &format!("field {}", f.name.sym));
                    d.inside(|d| d.pat(f.pat));
                }
            }
            PatKind::MacroCall { path, tokens } => d.macro_call(path, tokens),
        });
    }

    fn block_stmts(&mut self, l: dream_base::List<Stmt>) {
        for s in &self.ast.stmts[l] {
            let word = match s.kind {
                StmtKind::Let { place: true, .. } => "let place",
                StmtKind::Let { mutable: false, ghost: true, .. } => "ghost let",
                StmtKind::Let { ghost: true, .. } => "ghost var",
                StmtKind::Let { mutable: false, .. } => "let",
                StmtKind::Let { .. } => "var",
                StmtKind::Ghost(_) => "ghost",
                StmtKind::Expr(_) => "do",
                StmtKind::Provide { .. } => "provide",
                StmtKind::Defer(_) => "defer",
                StmtKind::Assert { .. } => "assert",
                StmtKind::Assume(_) => "assume",
                StmtKind::Expect(_) => "expect",
                StmtKind::Item(_) => "item",
                StmtKind::Step { .. } => "step",
            };
            self.line(Some(s.span), word);
            self.inside(|d| match s.kind {
                StmtKind::Let { pat, ty, init, els, .. } => {
                    d.pat(pat);
                    d.opt_ty("type", ty);
                    d.opt_expr("init", init);
                    d.opt_expr("else", els);
                }
                StmtKind::Expr(e) | StmtKind::Ghost(e) | StmtKind::Defer(e) | StmtKind::Assume(e) | StmtKind::Expect(e) => d.expr(e),
                StmtKind::Provide { service, value } => {
                    d.ty(service);
                    d.expr(value);
                }
                StmtKind::Assert { cond, by } => {
                    d.expr(cond);
                    d.opt_expr("by", by);
                }
                StmtKind::Item(i) => d.item(i),
                StmtKind::Step { goal, by } => {
                    d.expr(goal);
                    d.part("by", |d| d.expr(by));
                }
            });
        }
    }
    fn arms(&mut self, l: dream_base::List<Arm>) {
        for a in &self.ast.arms[l] {
            self.part("arm", |d| {
                d.pat(a.pat);
                d.opt_expr("if", a.guard);
                d.expr(a.body);
            });
        }
    }
    fn args(&mut self, l: dream_base::List<Arg>) {
        for a in &self.ast.args[l] {
            self.part(&format!("arg {}{}", mode(a.mode), a.name.sym), |d| d.expr(a.value));
        }
    }
    fn specs(&mut self, l: dream_base::List<LoopSpec>) {
        for s in &self.ast.loop_specs[l] {
            match *s {
                LoopSpec::Invariant(e) => self.opt_expr("invariant", e),
                LoopSpec::Decreases(e) => self.opt_expr("decreases", e),
            }
        }
    }
    fn expr(&mut self, id: ExprId) {
        let e = self.ast.exprs[id];
        let word = match e.kind {
            ExprKind::Error => "error".into(),
            ExprKind::Int { value, suffix } => format!("int {value}{suffix}"),
            ExprKind::Float { bits, suffix, .. } => format!("float {bits:016x}{suffix}"),
            ExprKind::Bool(b) => format!("bool {b}"),
            ExprKind::Char(c) => format!("char {c}"),
            ExprKind::Byte(c) => format!("byte {c}"),
            ExprKind::Str(s) => format!("str {}", escaped(s)),
            ExprKind::ByteStr(s) => format!("bytes {}", escaped(s)),
            ExprKind::Interp(_) => "interpolation".into(),
            ExprKind::Path(p) => format!("path {}", self.path(p)),
            ExprKind::Unary(op, _) => format!("unary {}", op.as_str()),
            ExprKind::Binary(op, ..) => format!("binary {}", op.as_str()),
            ExprKind::Assign { op, .. } => format!("assign {}", op.map_or("", |o| o.as_str())),
            ExprKind::Cast(..) => "cast".into(),
            ExprKind::Is(..) => "is".into(),
            ExprKind::Field(_, n) => format!("field {}", n.sym),
            ExprKind::Index(..) => "index".into(),
            ExprKind::Call { .. } => "call".into(),
            ExprKind::Method { name, .. } => format!("method {}", name.sym),
            ExprKind::Range { inclusive, .. } => format!("range{}", if inclusive { " inclusive" } else { "" }),
            ExprKind::Struct { path, .. } => format!("struct {}", self.path(path)),
            ExprKind::Tuple(_) => "tuple".into(),
            ExprKind::Array(_) => "array".into(),
            ExprKind::Repeat(..) => "repeat".into(),
            ExprKind::Paren(_) => "paren".into(),
            ExprKind::Move(_) => "move".into(),
            ExprKind::Place(_) => "place".into(),
            ExprKind::Block { .. } => "block".into(),
            ExprKind::If { .. } => "if".into(),
            ExprKind::Match { mode: m, .. } => format!("match {}", mode(m)),
            ExprKind::Loop { label, .. } => format!("loop {}", label.sym),
            ExprKind::While { label, .. } => format!("while {}", label.sym),
            ExprKind::For { label, mode: m, .. } => format!("for {}{}", mode(m), label.sym),
            ExprKind::Break { label, .. } => format!("break {}", label.sym),
            ExprKind::Continue { label } => format!("continue {}", label.sym),
            ExprKind::Return(_) => "return".into(),
            ExprKind::Become(_) => "become".into(),
            ExprKind::Fail(_) => "fail".into(),
            ExprKind::Yield(_) => "yield".into(),
            ExprKind::Propagate(_) => "propagate".into(),
            ExprKind::ToResult(_) => "try".into(),
            ExprKind::Catch { .. } => "catch".into(),
            ExprKind::Else { .. } => "else".into(),
            ExprKind::Closure { owned, trailing, .. } => format!("closure{}{}", if owned { " owned" } else { "" }, if trailing { " trailing" } else { "" }),
            ExprKind::Comptime(_) => "comptime".into(),
            ExprKind::Quote(r) => format!("quote [{} {}]", r.start, r.end),
            ExprKind::MacroCall { .. } => "macro".into(),
            ExprKind::Quant { forall, var, .. } => format!("{} {}", if forall { "forall" } else { "exists" }, var.sym),
        };
        self.line(Some(e.span), &word);
        self.inside(|d| d.operands(e.kind));
    }
    fn operands(&mut self, kind: ExprKind) {
        match kind {
            ExprKind::Error | ExprKind::Int { .. } | ExprKind::Float { .. } | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Byte(_) | ExprKind::Str(_) | ExprKind::ByteStr(_) | ExprKind::Continue { .. } | ExprKind::Quote(_) => {}
            ExprKind::Interp(l) => {
                for p in &self.ast.interp[l] {
                    match *p {
                        InterpPart::Lit(s) => self.line(None, &format!("text {}", escaped(s))),
                        InterpPart::Expr { value, spec } => self.part(&format!("value {}", escaped(spec)), |d| d.expr(value)),
                    }
                }
            }
            ExprKind::Path(p) => self.path_args(p),
            ExprKind::Unary(_, e) | ExprKind::Paren(e) | ExprKind::Move(e) | ExprKind::Place(e) | ExprKind::Propagate(e) | ExprKind::ToResult(e) | ExprKind::Comptime(e) | ExprKind::Field(e, _) | ExprKind::Become(e) | ExprKind::Fail(e) | ExprKind::Yield(e) => self.expr(e),
            ExprKind::Return(e) | ExprKind::Break { value: e, .. } => {
                if e.is_some() {
                    self.expr(e);
                }
            }
            ExprKind::Binary(_, a, b) | ExprKind::Assign { place: a, value: b, .. } | ExprKind::Index(a, b) | ExprKind::Repeat(a, b) | ExprKind::Else { value: a, block: b } | ExprKind::Quant { range: a, body: b, .. } => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Cast(e, t) => {
                self.expr(e);
                self.ty(t);
            }
            ExprKind::Is(e, p) => {
                self.expr(e);
                self.pat(p);
            }
            ExprKind::Call { callee, args } => {
                self.expr(callee);
                self.args(args);
            }
            ExprKind::Method { recv, targs, args, .. } => {
                self.expr(recv);
                self.generic_args(targs);
                self.args(args);
            }
            ExprKind::Range { lo, hi, .. } => {
                self.opt_expr("from", lo);
                self.opt_expr("to", hi);
            }
            ExprKind::Struct { path, fields, base } => {
                self.path_args(path);
                for f in &self.ast.field_inits[fields] {
                    self.line(Some(f.name.span), &format!("field {}{}", mode(f.mode), f.name.sym));
                    self.inside(|d| d.expr(f.value));
                }
                self.opt_expr("base", base);
            }
            ExprKind::Tuple(l) | ExprKind::Array(l) => self.exprs(l),
            ExprKind::Block { stmts, tail } => {
                self.block_stmts(stmts);
                self.opt_expr("tail", tail);
            }
            ExprKind::If { cond, then, els } => {
                self.expr(cond);
                self.expr(then);
                self.opt_expr("else", els);
            }
            ExprKind::Match { scrut: value, arms, .. } | ExprKind::Catch { value, arms } => {
                self.expr(value);
                self.arms(arms);
            }
            ExprKind::Loop { specs, body, .. } => {
                self.specs(specs);
                self.expr(body);
            }
            ExprKind::While { cond, specs, body, .. } => {
                self.expr(cond);
                self.specs(specs);
                self.expr(body);
            }
            ExprKind::For { pat, iter, specs, body, .. } => {
                self.pat(pat);
                self.expr(iter);
                self.specs(specs);
                self.expr(body);
            }
            ExprKind::Closure { params, ret, body, .. } => {
                for p in &self.ast.closure_params[params] {
                    self.part(&format!("param {}", mode(p.mode)), |d| {
                        d.pat(p.pat);
                        d.opt_ty("type", p.ty);
                        d.from(p.from);
                    });
                }
                self.opt_ty("ret", ret);
                self.expr(body);
            }
            ExprKind::MacroCall { path, tokens } => self.macro_call(path, tokens),
        }
    }
}

fn mode(m: Mode) -> &'static str {
    match m {
        Mode::Read => "",
        Mode::Mut => "mut ",
        Mode::Move => "move ",
    }
}
