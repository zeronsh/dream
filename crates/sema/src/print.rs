use dream_base::{List, SourceMap, Symbol, sym};
use dream_thir::*;
use std::fmt::Write;

pub fn user_program(p: &Program, sm: &SourceMap) -> String {
    let is_user = |d: DefId| {
        let s = p.defs[d].span;
        !s.is_none() && sm.loc(s.lo).is_some_and(|l| !l.file.module.starts_with("std."))
    };
    let items = p.defs.iter_enumerated().filter(|(d, _)| is_user(*d)).map(|(d, _)| item(p, d));
    items.filter(|s| !s.is_empty()).collect::<Vec<_>>().join("\n")
}

pub fn item(p: &Program, d: DefId) -> String {
    let mut o = String::new();
    if let Some(a) = p.adts.get(&d) {
        let word = if a.is_enum { "enum" } else { "struct" };
        let _ = writeln!(o, "{word} {}{} {{", p.path(d), generics(p, &a.generics));
        for v in &a.variants {
            let fields: Vec<String> = v.fields.iter().map(|f| format!("{}: {}", f.name, p.ty_str(f.ty))).collect();
            let name = if a.is_enum { format!("{} ", v.name) } else { String::new() };
            let _ = writeln!(o, "  {name}{{ {} }}", fields.join(", "));
        }
        o += "}\n";
        return o;
    }
    let Some(b) = p.body(d) else { return o };
    let mut w = Printer { p, b, owner: d, o, depth: 0 };
    w.header();
    w.o
}

fn generics(p: &Program, g: &Generics) -> String {
    if g.params.is_empty() {
        return String::new();
    }
    let ps: Vec<String> = g
        .params
        .iter()
        .enumerate()
        .map(|(i, x)| match x.kind {
            GenericKind::Implicit(b) => format!("{}~{}", x.name, p.ty_str(b)),
            GenericKind::Const(t) => format!("const {}: {}", x.name, p.ty_str(t)),
            GenericKind::Errors => format!("errors {}", x.name),
            GenericKind::Type => {
                let bs: Vec<String> = g.bounds.iter().filter(|b| matches!(b.ty.kind(), TyKind::Param(k, _) if k as usize == i)).map(|b| trait_ref(p, b.trait_)).collect();
                if bs.is_empty() { x.name.to_string() } else { format!("{}: {}", x.name, bs.join(" + ")) }
            }
        })
        .collect();
    format!("<{}>", ps.join(", "))
}
pub fn head_of_impl(p: &Program, trait_: &str, of: DefId) -> String {
    let g = &p.adts[&of].generics;
    let names: Vec<&str> = g.params.iter().map(|x| x.name.as_str()).collect();
    let named = if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) };
    format!("impl{} {trait_} for {}{named}", generics(p, g), p.defs[of].name)
}
pub fn trait_ref(p: &Program, t: TraitRef) -> String {
    format!("{}{}", p.defs[t.def].name, args(p, t.args))
}
fn args(p: &Program, ts: Tys) -> String {
    if ts.is_empty() { String::new() } else { format!("<{}>", ts.iter().map(|t| p.ty_str(*t)).collect::<Vec<_>>().join(", ")) }
}
fn mode(m: Mode) -> &'static str {
    match m {
        Mode::Read => "",
        Mode::Mut => "mut ",
        Mode::Move => "move ",
    }
}

struct Printer<'a> {
    p: &'a Program,
    b: &'a Body,
    owner: DefId,
    o: String,
    depth: usize,
}
impl Printer<'_> {
    fn header(&mut self) {
        let (p, b) = (self.p, self.b);
        let def = &p.defs[self.owner];
        let word = match def.kind {
            DefKind::Const => "const",
            DefKind::Law => "law",
            DefKind::Test => "test",
            _ => "fn",
        };
        let _ = write!(self.o, "{word} {}", p.path(self.owner));
        if let Some(s) = p.fns.get(&self.owner) {
            self.o += &generics(p, &s.generics);
            let ps: Vec<String> = b.params.iter().enumerate().map(|(i, l)| self.param(*l) + &self.origins(&s.from, i as u32)).collect();
            let _ = write!(self.o, "({})", ps.join(", "));
            if s.ret != Ty::UNIT {
                let _ = write!(self.o, " -> {}", p.ty_str(s.ret));
                self.o += &self.origins(&s.from, Origin::RESULT);
            }
            for (w, l) in [("needs", &s.needs[..]), ("fails", &s.fails[..])] {
                if !l.is_empty() {
                    let _ = write!(self.o, " {w} {}", l.iter().map(|t| if s.shared.contains(t) { format!("shared {}", p.ty_str(*t)) } else { p.ty_str(*t) }).collect::<Vec<_>>().join(", "));
                }
            }
            self.o += &self.origins(&s.from, Origin::ERROR);
        } else if let Some(t) = p.consts.get(&self.owner) {
            let _ = write!(self.o, ": {}", p.ty_str(*t));
        }
        self.depth = 1;
        for (w, l) in [("requires", &b.requires), ("requires", &b.raw_requires), ("ensures", &b.ensures), ("ensures", &b.raw_ensures)] {
            for e in l {
                self.line();
                self.o += w;
                self.o.push(' ');
                self.expr(*e);
            }
        }
        if let Some(o) = p.opaque.get(&self.owner)
            && let Some(h) = o.hidden
        {
            self.line();
            let _ = write!(self.o, "hidden {}", p.ty_str(h));
        }
        if b.value.0.is_some() {
            self.line();
            self.expr(b.value.0);
        }
        self.o.push('\n');
    }
    fn origins(&self, from: &[Origin], into: u32) -> String {
        let Some(sources) = Origin::of(from, into) else { return String::new() };
        let names: Vec<String> = self.b.params.iter().take(Origin::MOST).enumerate().filter(|(i, _)| sources >> i & 1 != 0).map(|(_, l)| self.name(*l)).collect();
        let alloc = (sources & Origin::ALLOC != 0).then(|| "Alloc".to_string());
        format!(" from ({})", names.into_iter().chain(alloc).collect::<Vec<_>>().join(", "))
    }
    fn param(&self, l: LocalId) -> String {
        let x = &self.b.locals[l];
        let m = if let LocalKind::Param(m) = x.kind { mode(m) } else { "" };
        format!("{m}{}: {}", self.name(l), self.p.ty_str(x.ty))
    }
    fn name(&self, l: LocalId) -> String {
        format!("{}_{}", self.b.locals[l].name, l.0)
    }
    fn line(&mut self) {
        self.o.push('\n');
        for _ in 0..self.depth {
            self.o += "  ";
        }
    }
    fn list(&mut self, l: List<ExprId>) {
        for (i, e) in self.b.expr_lists[l].iter().enumerate() {
            if i > 0 {
                self.o += ", ";
            }
            self.expr(*e);
        }
    }
    fn ty(&mut self, t: Ty) {
        self.o += &self.p.ty_str(t);
    }
    fn wrapped(&mut self, name: &str, e: ExprId) {
        self.o += name;
        self.o.push('(');
        self.expr(e);
        self.o.push(')');
    }
    fn callee(&mut self, c: Callee) {
        match c {
            Callee::Fn { def, args: a } => {
                self.o += &self.p.path(def);
                self.o += &args(self.p, a);
            }
            Callee::Trait { method, args: a, .. } => {
                if method.is_none() {
                    self.o += "display";
                    return;
                }
                self.o += "dyn ";
                self.o += &self.p.path(method);
                self.o += &args(self.p, a);
            }
            Callee::Service { service, method, args: a } => {
                self.ty(service);
                let _ = write!(self.o, "!{}{}", self.p.defs[method].name, args(self.p, a));
            }
            Callee::Value(e) => self.expr(e),
        }
    }
    fn arms(&mut self, l: List<Arm>) {
        self.o += " {";
        self.depth += 1;
        for a in &self.b.arms[l] {
            self.line();
            self.pat(a.pat);
            if a.guard.is_some() {
                self.o += " if ";
                self.expr(a.guard);
            }
            self.o += " => ";
            self.expr(a.body);
        }
        self.depth -= 1;
        self.line();
        self.o.push('}');
    }
    fn map(&mut self, m: ErrorMap) {
        match m {
            ErrorMap::Same => self.o.push('?'),
            ErrorMap::Widen => self.o += "?widen",
            ErrorMap::From { def, args } => {
                self.o += "?from ";
                self.callee(Callee::Fn { def, args });
            }
        }
    }

    fn expr(&mut self, e: ExprId) {
        if e.is_none() {
            self.o.push('_');
            return;
        }
        let b = self.b;
        let x = b.exprs[e];
        match x.kind {
            ExprKind::Error => self.o += "<error>",
            ExprKind::Int(n) => {
                let _ = write!(self.o, "{n}");
                self.ty(x.ty);
            }
            ExprKind::Float(f) => {
                let _ = write!(self.o, "{:?}", f64::from_bits(f));
                self.ty(x.ty);
            }
            ExprKind::Bool(v) => {
                let _ = write!(self.o, "{v}");
            }
            ExprKind::Char(c) => {
                let _ = write!(self.o, "{:?}", char::from_u32(c).unwrap_or('?'));
            }
            ExprKind::Str(s) => {
                let _ = write!(self.o, "{:?}", s.as_str());
            }
            ExprKind::Wide(s) => {
                let _ = write!(self.o, "L{:?}", s.as_str());
            }
            ExprKind::Bytes(s) => {
                let _ = write!(self.o, "b{:?}", s.as_str());
            }
            ExprKind::Local(l) => self.o += &self.name(l),
            ExprKind::Const(d, a) | ExprKind::FnItem(d, a) => self.callee(Callee::Fn { def: d, args: a }),
            ExprKind::ConstParam(t) => self.ty(t),
            ExprKind::Interp { parts, scratch } => {
                self.o += if scratch { "scratch\"" } else { "\"" };
                for p in &b.interp[parts] {
                    match *p {
                        InterpPart::Lit(s) => self.o += &format!("{:?}", s.as_str()).trim_matches('"').replace('{', "\\{"),
                        InterpPart::Expr { value, spec, method } => {
                            self.o.push('{');
                            self.expr(value);
                            self.o += " by ";
                            self.callee(method);
                            if spec != sym::EMPTY {
                                let _ = write!(self.o, ":{spec}");
                            }
                            self.o.push('}');
                        }
                    }
                }
                self.o.push('"');
            }
            ExprKind::Unary(op, ov, a) => {
                self.o += match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::BitNot => "~",
                };
                let _ = ov;
                self.wrapped("", a);
            }
            ExprKind::Binary(op, ov, l, r) => {
                self.o.push('(');
                self.expr(l);
                let _ = write!(self.o, " {}{} ", binop(op), overflow(op, ov));
                self.expr(r);
                self.o.push(')');
            }
            ExprKind::Logic(op, l, r) => {
                self.o.push('(');
                self.expr(l);
                self.o += match op {
                    LogicOp::And => " && ",
                    LogicOp::Or => " || ",
                    LogicOp::Implies => " implies ",
                };
                self.expr(r);
                self.o.push(')');
            }
            ExprKind::Cast(a) => {
                self.o.push('(');
                self.expr(a);
                self.o += " as ";
                self.ty(x.ty);
                self.o.push(')');
            }
            ExprKind::Coerce(c, a) => {
                let n = match c {
                    Coercion::ArrayToSlice | Coercion::VecToSlice => "slice",
                    Coercion::StringToStr => "str",
                    Coercion::ToView | Coercion::StrToString | Coercion::SliceToVec => "view",
                    Coercion::NeverToAny => return self.expr(a),
                    Coercion::Subset => "widen",
                    Coercion::Closure => "own",
                    Coercion::Behind => "behind",
                    Coercion::Boxed => "boxed",
                    Coercion::ToMut => "place",
                    Coercion::Through => "through",
                    Coercion::Reveal => "iter",
                    Coercion::ToGhost => "ghost",
                    Coercion::FromGhost => return self.expr(a),
                };
                self.wrapped(n, a)
            }
            ExprKind::Is(a, _, p) => {
                self.o.push('(');
                self.expr(a);
                self.o += " is ";
                self.pat(p);
                self.o.push(')');
            }
            ExprKind::Field(a, i) => {
                self.expr(a);
                let name = match b.exprs[a].ty.kind() {
                    TyKind::Adt(d, _) => self.p.adts[&d].variants[0].fields[i as usize].name,
                    _ => Symbol::intern(&i.to_string()),
                };
                let _ = write!(self.o, ".{name}");
            }
            ExprKind::Len(a) => {
                self.expr(a);
                self.o += ".len";
            }
            ExprKind::Index(a, i) => {
                self.expr(a);
                self.o.push('[');
                self.expr(i);
                self.o.push(']');
            }
            ExprKind::Slice { base, lo, hi, inclusive } => {
                self.expr(base);
                self.o.push('[');
                self.range(lo, hi, inclusive);
                self.o.push(']');
            }
            ExprKind::Adt { variant, fields, base } => {
                self.ty(x.ty);
                if let TyKind::Adt(d, _) = x.ty.kind() {
                    let a = &self.p.adts[&d];
                    if a.is_enum {
                        let _ = write!(self.o, ".{}", a.variants[variant as usize].name);
                    }
                    if !fields.is_empty() || base.is_some() || !a.is_enum {
                        self.o += " {";
                        for f in &b.field_inits[fields] {
                            let _ = write!(self.o, " {}: {}", a.variants[variant as usize].fields[f.field as usize].name, if f.mode == Mode::Mut { "mut " } else { "" });
                            self.expr(f.value);
                            self.o.push(',');
                        }
                        if base.is_some() {
                            self.o += " ..";
                            self.expr(base);
                        }
                        if self.o.ends_with(',') {
                            self.o.pop();
                        }
                        self.o += if fields.is_empty() && base.is_none() { "}" } else { " }" };
                    }
                }
            }
            ExprKind::Tuple(l) => {
                self.o.push('(');
                self.list(l);
                self.o.push(')');
            }
            ExprKind::Array(l) => {
                self.o.push('[');
                self.list(l);
                self.o.push(']');
            }
            ExprKind::VecLit(l) => {
                self.o += "vec[";
                self.list(l);
                self.o.push(']');
            }
            ExprKind::Repeat(v, n) => {
                self.o.push('[');
                self.expr(v);
                self.o += "; ";
                self.ty(n);
                self.o.push(']');
            }
            ExprKind::VecRepeat(v, n) => {
                self.o += "vec[";
                self.expr(v);
                self.o += "; ";
                self.expr(n);
                self.o.push(']');
            }
            ExprKind::Range { lo, hi, inclusive } => {
                self.o.push('(');
                self.range(lo, hi, inclusive);
                self.o.push(')');
            }
            ExprKind::Call { callee, args, fails, jumps } => {
                if jumps {
                    self.o += "become ";
                }
                self.callee(callee);
                self.o.push('(');
                for (i, a) in b.args[args].iter().enumerate() {
                    if i > 0 {
                        self.o += ", ";
                    }
                    self.o += mode(a.mode);
                    self.expr(a.value);
                }
                self.o.push(')');
                if let TyKind::ErrorSet(ts) = fails.kind()
                    && !ts.is_empty()
                {
                    let _ = write!(self.o, "!<{}>", self.p.ty_str(fails));
                }
            }
            ExprKind::Intrinsic { op, targs, args: a } => {
                let _ = write!(self.o, "@{}{}(", op.name(), args(self.p, targs));
                self.list(a);
                self.o.push(')');
            }
            ExprKind::Block { stmts, tail } => {
                self.o.push('{');
                self.depth += 1;
                for s in &b.stmts[stmts] {
                    self.line();
                    self.stmt(s);
                }
                if tail.is_some() {
                    self.line();
                    self.expr(tail);
                }
                self.depth -= 1;
                if stmts.is_empty() && tail.is_none() {
                    self.o.push('}');
                } else {
                    self.line();
                    self.o.push('}');
                }
            }
            ExprKind::If { cond, then, els } => {
                self.o += "if ";
                self.expr(cond);
                self.o.push(' ');
                self.expr(then);
                if els.is_some() {
                    self.o += " else ";
                    self.expr(els);
                }
            }
            ExprKind::Match { scrut, mode: m, arms } => {
                let _ = write!(self.o, "match {}", mode(m));
                self.expr(scrut);
                self.arms(arms);
            }
            ExprKind::Loop { id, invariants, decreases, body } => {
                let _ = write!(self.o, "{id:?}: loop");
                self.specs("invariant", invariants);
                self.specs("decreases", decreases);
                self.o.push(' ');
                self.expr(body);
            }
            ExprKind::While { id, cond, invariants, decreases, body } => {
                let _ = write!(self.o, "{id:?}: while ");
                self.expr(cond);
                self.specs("invariant", invariants);
                self.specs("decreases", decreases);
                self.o.push(' ');
                self.expr(body);
            }
            ExprKind::For { id, pat, iter, source, mode: m, invariants, body } => {
                let _ = write!(self.o, "{id:?}: for ");
                self.pat(pat);
                let kind = match source {
                    IterSource::Range => "range",
                    IterSource::Slice => "slice",
                    IterSource::Array => "array",
                    IterSource::Generator => "generator",
                    IterSource::Next { .. } => "next",
                };
                let _ = write!(self.o, " in {kind} {}", mode(m));
                self.expr(iter);
                if let IterSource::Next { method, args } = source {
                    self.o += " by ";
                    self.callee(Callee::Fn { def: method, args });
                }
                self.specs("invariant", invariants);
                self.o.push(' ');
                self.expr(body);
            }
            ExprKind::Break { id, value } => {
                let _ = write!(self.o, "break {id:?}");
                self.operand(value);
            }
            ExprKind::Continue { id } => {
                let _ = write!(self.o, "continue {id:?}");
            }
            ExprKind::Return(v) => {
                self.o += "return";
                self.operand(v);
            }
            ExprKind::Fail { value, .. } => {
                self.o += "fail ";
                self.expr(value);
            }
            ExprKind::Yield(v) => {
                self.o += "yield ";
                self.expr(v);
            }
            ExprKind::Propagate { call, map } => {
                self.expr(call);
                self.map(map);
            }
            ExprKind::PropagateOption(v) => {
                self.expr(v);
                self.o += "?none";
            }
            ExprKind::PropagateResult { value, map } => {
                self.expr(value);
                self.o += "?result";
                self.map(map);
            }
            ExprKind::ToResult(v) => self.wrapped("try", v),
            ExprKind::Catch { value, arms } | ExprKind::CatchResult { value, arms } => {
                self.expr(value);
                self.o += if matches!(x.kind, ExprKind::Catch { .. }) { " catch" } else { " catch_result" };
                self.arms(arms);
            }
            ExprKind::ElseFail { value, block } | ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => {
                self.expr(value);
                self.o += match x.kind {
                    ExprKind::ElseFail { .. } => " else_fail ",
                    ExprKind::ElseOption { .. } => " else_none ",
                    _ => " else_err ",
                };
                self.expr(block);
            }
            ExprKind::Closure(c) => {
                let c = &b.closures[c];
                self.o += c.kind.written();
                let ps: Vec<String> = c.params.iter().map(|p| self.param(p.local)).collect();
                let _ = write!(self.o, "|{}|", ps.join(", "));
                if !c.captures.is_empty() {
                    let cs: Vec<String> = c.captures.iter().map(|c| format!("{}{}", mode(c.mode), self.name(c.local))).collect();
                    let _ = write!(self.o, "[{}]", cs.join(", "));
                }
                for (pat, init) in &c.copies {
                    self.o += " with ";
                    self.pat(*pat);
                    self.o += " = ";
                    self.expr(*init);
                }
                if !c.needs.is_empty() {
                    let _ = write!(self.o, " needs {}", c.needs.iter().map(|t| self.p.ty_str(*t)).collect::<Vec<_>>().join(", "));
                }
                if !c.given.is_empty() {
                    let _ = write!(self.o, " given {}", c.given.iter().map(|g| self.p.ty_str(g.0)).collect::<Vec<_>>().join(", "));
                }
                if !c.fails.is_empty() {
                    let _ = write!(self.o, " fails {}", c.fails.iter().map(|t| self.p.ty_str(*t)).collect::<Vec<_>>().join(", "));
                }
                self.o.push(' ');
                for p in &c.params {
                    if p.pat.is_some() {
                        self.pat(p.pat);
                        self.o += " = ";
                        self.o += &self.name(p.local);
                        self.o += "; ";
                    }
                }
                self.expr(c.body);
            }
            ExprKind::Assign { place, value } => {
                self.expr(place);
                self.o += " = ";
                self.expr(value);
            }
            ExprKind::AssignOp { op, ov, place, value } => {
                self.expr(place);
                let _ = write!(self.o, " {}{}= ", binop(op), overflow(op, ov));
                self.expr(value);
            }
            ExprKind::Comptime(v) => self.wrapped("comptime", v),
            ExprKind::Quant { forall, var, lo, hi, body } => {
                let _ = write!(self.o, "({} {} in ", if forall { "forall" } else { "exists" }, self.name(var));
                if lo.is_some() { self.range(lo, hi, false) } else { self.ty(self.b.locals[var].ty) }
                self.o += ": ";
                self.expr(body);
                self.o.push(')');
            }
            ExprKind::Old(v) => self.wrapped("old", v),
        }
    }
    fn operand(&mut self, v: ExprId) {
        if v.is_some() {
            self.o.push(' ');
            self.expr(v);
        }
    }
    fn specs(&mut self, word: &str, l: List<ExprId>) {
        for e in &self.b.expr_lists[l] {
            let _ = write!(self.o, " {word} ");
            self.expr(*e);
        }
    }
    fn range(&mut self, lo: ExprId, hi: ExprId, inclusive: bool) {
        if lo.is_some() {
            self.expr(lo);
        }
        self.o += if inclusive { "..=" } else { ".." };
        if hi.is_some() {
            self.expr(hi);
        }
    }
    fn stmt(&mut self, s: &Stmt) {
        match s.kind {
            StmtKind::Let { pat, init, els, mode } => {
                self.o += "let ";
                self.pat(pat);
                if init.is_some() {
                    let place = matches!(self.b.exprs[init].kind, ExprKind::Local(_) | ExprKind::Field(..));
                    self.o += match mode {
                        Mode::Mut => " = mut ",
                        Mode::Move if place => " = move ",
                        _ => " = ",
                    };
                    self.expr(init);
                }
                if els.is_some() {
                    self.o += " else ";
                    self.expr(els);
                }
            }
            StmtKind::Expr(e) => self.expr(e),
            StmtKind::Ghost(e) => self.wrapped("ghost", e),
            StmtKind::Provide { service, handler, value } => {
                self.o += "provide ";
                self.ty(service);
                let _ = write!(self.o, " as {} = ", self.name(handler));
                self.expr(value);
            }
            StmtKind::Defer(e) => {
                self.o += "defer ";
                self.expr(e);
            }
            StmtKind::Assert { cond, by } => {
                self.o += "assert ";
                self.expr(cond);
                if by.is_some() {
                    self.o += " by ";
                    self.expr(by);
                }
            }
            StmtKind::Assume(e) => {
                self.o += "assume ";
                self.expr(e);
            }
            StmtKind::Expect(e) => {
                self.o += "expect ";
                self.expr(e);
            }
        }
    }
    fn pats(&mut self, l: List<PatId>, sep: &str) {
        for (i, p) in self.b.pat_lists[l].iter().enumerate() {
            if i > 0 {
                self.o += sep;
            }
            self.pat(*p);
        }
    }
    fn fields(&mut self, t: Ty, variant: u32, l: List<(u32, PatId)>) {
        let TyKind::Adt(d, _) = t.kind() else { return };
        let v = &self.p.adts[&d].variants[variant as usize];
        self.o += &v.name.to_string();
        if l.is_empty() {
            return;
        }
        self.o += " { ";
        for (i, (f, p)) in self.b.field_pats[l].iter().enumerate() {
            if i > 0 {
                self.o += ", ";
            }
            let _ = write!(self.o, "{}: ", v.fields[*f as usize].name);
            self.pat(*p);
        }
        self.o += " }";
    }
    fn pat(&mut self, p: PatId) {
        if p.is_none() {
            self.o.push('_');
            return;
        }
        let q = self.b.pats[p];
        match q.kind {
            PatKind::Error => self.o += "<error>",
            PatKind::Wild => self.o.push('_'),
            PatKind::Bind { local, sub } => {
                let l = &self.b.locals[local];
                self.o += match l.kind {
                    LocalKind::Borrow => "ref ",
                    LocalKind::MutBorrow => "mut ref ",
                    _ if l.mutable => "var ",
                    _ => "",
                };
                let _ = write!(self.o, "{}: {}", self.name(local), self.p.ty_str(l.ty));
                if sub.is_some() {
                    self.o += " @ ";
                    self.pat(sub);
                }
            }
            PatKind::Lit(e) => self.expr(e),
            PatKind::Range { lo, hi, inclusive } => self.range(lo, hi, inclusive),
            PatKind::Variant { variant, fields } => self.fields(q.ty, variant, fields),
            PatKind::Struct { fields } => self.fields(q.ty, 0, fields),
            PatKind::Tuple(l) => {
                self.o.push('(');
                self.pats(l, ", ");
                self.o.push(')');
            }
            PatKind::ErrorCase { ty, pat } => {
                self.o += "error ";
                self.ty(ty);
                self.o.push(' ');
                self.pat(pat);
            }
            PatKind::Seq { before, rest, has_rest, after } => {
                self.o.push('[');
                self.pats(before, ", ");
                if has_rest {
                    self.o += " ..";
                    self.pat(rest);
                    self.o.push(' ');
                }
                self.pats(after, ", ");
                self.o.push(']');
            }
            PatKind::IterSeq { items, next } => {
                self.o += "iter[";
                self.pats(items, ", ");
                self.o += "] by ";
                self.callee(next);
            }
            PatKind::Or(l) => self.pats(l, " | "),
        }
    }
}
pub(crate) fn binop(op: BinOp) -> &'static str {
    use BinOp::*;
    match op {
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
        Shl => "<<",
        Shr => ">>",
        And => "&",
        Or => "|",
        Xor => "^",
        Eq => "==",
        Ne => "!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
    }
}
pub(crate) fn overflow(op: BinOp, ov: Overflow) -> &'static str {
    match (op, ov) {
        (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr, Overflow::Wrap) => "%",
        (BinOp::Add | BinOp::Sub, Overflow::Saturate) => "|",
        _ => "",
    }
}
