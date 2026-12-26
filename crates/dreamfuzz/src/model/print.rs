use super::tree::*;
use super::walk::{names_only_numbers_beside, root};
use super::value::{field_name, type_name, variant_name};
use crate::helpers::helper;
use std::fmt::Write;

const POSTFIX: u8 = 15;
const UNARY: u8 = 14;
const CAST: u8 = 13;
const RANGE: u8 = 5;
const COMPARISON: u8 = 4;
const HANDLED: u8 = 1;
const GENERICS: [&str; 4] = ["A", "B", "C", "D"];

struct Printer<'p> {
    p: &'p Program,
    out: String,
    depth: usize,
    method: bool,
    head: bool,
    tasks: usize,
    asked: usize,
    passed_on: u64,
}

const PLACES: [(&str, &str); 3] = [("same", "x"), ("paired", "let (_, mut y) = (1, mut x); y"), ("chosen", "match Some(mut x) { Some(mut y) => y, None => panic(\"no place\") }")];

pub fn program(p: &Program) -> String {
    let mut x = Printer { p, out: String::new(), depth: 0, method: false, head: false, tasks: 0, asked: 0, passed_on: 0 };
    for (name, body) in PLACES {
        let _ = write!(x.out, "fn {name}<T>(mut x: T) -> mut T {{ {body} }}\n\n");
    }
    for h in &p.helpers {
        x.out.push_str(&helper(*h).text);
        x.out.push_str("\n\n");
    }
    for (i, t) in p.types.iter().enumerate() {
        x.type_def(i, t);
    }
    for (i, c) in p.consts.iter().enumerate() {
        let _ = write!(x.out, "const C{i}: {} = {}", x.ty(&c.ty), if c.comptime { "comptime " } else { "" });
        x.expr(&c.value, 0);
        x.out.push_str("\n\n");
    }
    for (i, t) in p.traits.iter().enumerate() {
        x.trait_def(i, t);
        x.behind(i, t);
    }
    for i in &p.impls {
        x.impl_def(i);
    }
    for f in &p.froms {
        let _ = write!(x.out, "impl From<{}> for {} {{", type_name(f.from), type_name(f.to));
        x.depth += 1;
        x.line();
        x.function("from", &f.body, vec![]);
        x.depth -= 1;
        x.line();
        x.out.push_str("}\n\n");
    }
    for o in &p.operators {
        let (name, method) = operator_trait(o.op, o.assigns);
        let _ = write!(x.out, "impl {name}<{}> for {} {{", x.ty(&o.right), x.ty(&o.left));
        x.depth += 1;
        x.line();
        x.function(method, &o.body, vec![]);
        x.depth -= 1;
        x.line();
        x.out.push_str("}\n\n");
    }
    for (i, s) in p.services.iter().enumerate() {
        x.service(i, s);
    }
    for (i, h) in p.handlers.iter().enumerate() {
        x.handler(i, h);
    }
    for (i, f) in p.functions.iter().enumerate() {
        let name = if i == p.main { "main".to_owned() } else { format!("g{i}") };
        x.function(&name, f, f.params.iter().map(|p| p.ty.clone()).collect());
        x.out.push('\n');
    }
    for (name, text) in [("float_bits_of(", FLOAT_BITS), ("compared(", COMPARED)] {
        if x.out.contains(name) {
            x.out.push_str(text);
        }
    }
    x.out
}

pub fn one(p: &Program, e: &Expr) -> String {
    let mut x = Printer { p, out: String::new(), depth: 0, method: false, head: false, tasks: 0, asked: 0, passed_on: 0 };
    x.expr(e, 0);
    x.out
}

const FLOAT_BITS: &str = "fn float_bits_of(x: f64) -> u64 { if x.is_nan() { 0 } else { x.to_bits() } }\n\n";
const COMPARED: &str = "fn compared<T: Ord>(a: T, b: T) -> i64 { match a.cmp(b) { Less => -1, Equal => 0, Greater => 1 } }\n\n";

pub fn text_literal(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\0' => out.push_str("\\0"),
            '\\' | '"' | '{' | '}' => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 32 => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn char_literal(c: u32) -> String {
    match char::from_u32(c).expect("a valid character") {
        '\n' => "'\\n'".into(),
        '\t' => "'\\t'".into(),
        '\\' => "'\\\\'".into(),
        '\'' => "'\\''".into(),
        c if (c as u32) < 32 || c == '\u{7f}' => format!("'\\u{{{:x}}}'", c as u32),
        c => format!("'{c}'"),
    }
}

fn float_literal(bits: u64) -> String {
    let x = f64::from_bits(bits);
    let s = format!("{x:?}");
    if s.contains(['.', 'e']) { s } else { format!("{s}.0") }
}

enum Form {
    Property(&'static str),
    Method(&'static str),
    Free(&'static str),
}

fn form(f: Std, ty: &Ty) -> Form {
    use Form::*;
    match f {
        Std::Len => Property("len"),
        Std::IsEmpty => Property("is_empty"),
        Std::VecPush | Std::PushChar => Method("push"),
        Std::VecPop | Std::PopChar => Method("pop"),
        Std::VecInsert | Std::MapInsert => Method("insert"),
        Std::VecRemove | Std::MapRemove => Method("remove"),
        Std::VecSwapRemove => Method("swap_remove"),
        Std::VecClear | Std::TextClear => Method("clear"),
        Std::VecTruncate => Method("truncate"),
        Std::VecExtend => Method("extend"),
        Std::VecDedup => Method("dedup"),
        Std::VecReserve => Method("reserve"),
        Std::Swap => Method("swap"),
        Std::Reverse => Method("reverse"),
        Std::Sort => Method("sort"),
        Std::Fill => Method("fill"),
        Std::Contains | Std::StrContains | Std::MapContains => Method("contains"),
        Std::Find | Std::StrFind => Method("find"),
        Std::ToVec => Method("to_vec"),
        Std::First => Method("first"),
        Std::Last => Method("last"),
        Std::At => Method("at"),
        Std::RotateLeft => Method("rotate_left"),
        Std::PushStr => Method("push_str"),
        Std::ToText => Method("to_string"),
        Std::AsStr => Method("as_str"),
        Std::Upper => Method("to_upper"),
        Std::Repeat => Method("repeat"),
        Std::StartsWith => Method("starts_with"),
        Std::Trim => Method("trim"),
        Std::CharCount => Method("char_count"),
        Std::ParseInt => match ty {
            Ty::Option(t) => Method(match **t {
                Ty::Int(IntTy::I8) => "to_i8",
                Ty::Int(IntTy::I16) => "to_i16",
                Ty::Int(IntTy::I32) => "to_i32",
                Ty::Int(IntTy::I64) => "to_i64",
                Ty::Int(IntTy::Isize) => "to_isize",
                Ty::Int(IntTy::U8) => "to_u8",
                Ty::Int(IntTy::U16) => "to_u16",
                Ty::Int(IntTy::U32) => "to_u32",
                Ty::Int(IntTy::U64) => "to_u64",
                _ => "to_usize",
            }),
            _ => panic!("parsing gives an option"),
        },
        Std::MapGet => Method("get"),
        Std::IsSome => Property("is_some"),
        Std::IsNone => Property("is_none"),
        Std::Unwrap => Method("unwrap"),
        Std::Or => Method("or"),
        Std::Take => Method("take"),
        Std::Replace => Free("replace"),
        Std::MinOf => Free("min"),
        Std::MaxOf => Free("max"),
        Std::Abs => Method("abs"),
        Std::CheckedAdd => Method("checked_add"),
        Std::CheckedSub => Method("checked_sub"),
        Std::CheckedMul => Method("checked_mul"),
        Std::CountOnes => Method("count_ones"),
        Std::LeadingZeros => Method("leading_zeros"),
        Std::TrailingZeros => Method("trailing_zeros"),
        Std::SwapBytes => Method("swap_bytes"),
        Std::RotateBits => Method("rotate_left"),
        Std::Pow => Method("pow"),
        Std::Sqrt => Method("sqrt"),
        Std::FloatBits => Free("float_bits_of"),
        Std::Compare => Free("compared"),
    }
}

fn operator_trait(op: BinOp, assigns: bool) -> (&'static str, &'static str) {
    match (op, assigns) {
        (BinOp::Add, false) => ("Add", "add"),
        (BinOp::Sub, false) => ("Sub", "sub"),
        (BinOp::Mul, false) => ("Mul", "mul"),
        (BinOp::Div, false) => ("Div", "div"),
        (BinOp::Add, true) => ("AddAssign", "add_assign"),
        (BinOp::Sub, true) => ("SubAssign", "sub_assign"),
        (BinOp::Mul, true) => ("MulAssign", "mul_assign"),
        _ => panic!("no trait stands for this operator"),
    }
}

impl Printer<'_> {
    fn line(&mut self) {
        self.out.push('\n');
        for _ in 0..self.depth {
            self.out.push_str("    ");
        }
    }

    fn ty(&self, t: &Ty) -> String {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", ");
        match t {
            Ty::Int(t) => t.name().into(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Float => "f64".into(),
            Ty::Single => "f32".into(),
            Ty::Str => "str".into(),
            Ty::Text => "String".into(),
            Ty::Unit => "()".into(),
            Ty::Tuple(ts) if ts.len() == 1 => format!("({},)", self.ty(&ts[0])),
            Ty::Tuple(ts) => format!("({})", all(ts)),
            Ty::Array(t, n) => format!("[{}; {n}]", self.ty(t)),
            Ty::Vec(t) => format!("Vec<{}>", self.ty(t)),
            Ty::Slice(t) => format!("[{}]", self.ty(t)),
            Ty::Option(t) => format!("Option<{}>", self.ty(t)),
            Ty::Result(t, e) => format!("Result<{}, {}>", self.ty(t), self.ty(e)),
            Ty::Map(k, v) => format!("Map<{}, {}>", self.ty(k), self.ty(v)),
            Ty::Named(n, ts) if ts.is_empty() => type_name(*n),
            Ty::Named(n, ts) => format!("{}<{}>", type_name(*n), all(ts)),
            Ty::Param(i) => GENERICS[*i].into(),
            Ty::This => "Self".into(),
            Ty::Callback(ps, r) if **r == Ty::Unit => format!("fn({})", all(ps)),
            Ty::Callback(ps, r) => format!("fn({}) -> {}", all(ps), self.ty(r)),
        }
    }

    fn generics(n: usize) -> String {
        if n == 0 { String::new() } else { format!("<{}>", GENERICS[..n].join(", ")) }
    }

    fn type_def(&mut self, i: usize, t: &TypeDef) {
        let derives = if t.ordered { "Eq, Ord, Hash, Debug, Clone" } else { "Debug, Clone" };
        let _ = write!(self.out, "@derive({derives})\n{} {}{} {{", if matches!(t.body, Body::Struct(_)) { "struct" } else { "enum" }, type_name(i), Self::generics(t.generics));
        self.depth += 1;
        match &t.body {
            Body::Struct(fields) => {
                for (k, f) in fields.iter().enumerate() {
                    self.line();
                    let _ = write!(self.out, "{}: {}", field_name(k), self.ty(&f.ty));
                    if let Some(d) = &f.default {
                        self.out.push_str(" = ");
                        self.expr(d, 0);
                    }
                }
            }
            Body::Enum(variants) => {
                for (k, v) in variants.iter().enumerate() {
                    self.line();
                    self.out.push_str(&variant_name(i, k));
                    let tys: Vec<String> = v.fields.iter().map(|t| self.ty(t)).collect();
                    match v.shape {
                        Shape::Unit => {}
                        Shape::Tuple => {
                            let _ = write!(self.out, "({})", tys.join(", "));
                        }
                        Shape::Record => {
                            let named: Vec<String> = tys.iter().enumerate().map(|(i, t)| format!("{}: {t}", field_name(i))).collect();
                            let _ = write!(self.out, " {{ {} }}", named.join(", "));
                        }
                    }
                }
            }
        }
        self.depth -= 1;
        self.line();
        self.out.push_str("}\n\n");
    }

    fn trait_def(&mut self, i: usize, t: &TraitDef) {
        let _ = write!(self.out, "trait Tr{i} {{");
        self.depth += 1;
        for (m, method) in t.methods.iter().enumerate() {
            self.line();
            match &method.default {
                Some(f) => self.function(&format!("m{i}x{m}"), f, method.params.clone()),
                None => {
                    let params: String = method.params.iter().enumerate().map(|(k, t)| format!(", v{}: {}", k + 1, self.ty(t))).collect();
                    let _ = write!(self.out, "fn m{i}x{m}(self{params}) -> {}", self.ty(&method.ret));
                }
            }
        }
        self.depth -= 1;
        self.line();
        self.out.push_str("}\n\n");
    }

    fn behind(&mut self, i: usize, t: &TraitDef) {
        for (m, method) in t.methods.iter().enumerate() {
            let params: String = method.params.iter().enumerate().map(|(k, t)| format!(", v{}: {}", k + 1, self.ty(t))).collect();
            let given: Vec<String> = (1..=method.params.len()).map(|k| format!("v{k}")).collect();
            let (given, ret) = (given.join(", "), self.ty(&method.ret));
            let _ = write!(self.out, "fn lent{i}x{m}(v0: any Tr{i}{params}) -> {ret} {{ v0.m{i}x{m}({given}) }}\n\n");
            let _ = write!(self.out, "fn listed{i}x{m}<T: Tr{i}>(v0: T{params}) -> {ret} {{\n    let all: [view any Tr{i}; 2] = [v0, v0]\n    all[1].m{i}x{m}({given})\n}}\n\n");
        }
    }

    fn impl_def(&mut self, i: &ImplDef) {
        let _ = write!(self.out, "impl Tr{} for {} {{", i.of, self.ty(&i.ty));
        self.depth += 1;
        for (m, f) in i.methods.iter().enumerate() {
            let Some(f) = f else { continue };
            self.line();
            self.function(&format!("m{}x{m}", i.of), f, vec![]);
        }
        self.depth -= 1;
        self.line();
        self.out.push_str("}\n\n");
    }

    fn service(&mut self, i: usize, s: &ServiceDef) {
        let _ = write!(self.out, "service S{i} {{");
        self.depth += 1;
        for (m, method) in s.methods.iter().enumerate() {
            self.line();
            let params: Vec<String> = method.params.iter().enumerate().map(|(k, t)| format!("v{}: {}", k + 1, self.ty(t))).collect();
            let _ = write!(self.out, "fn s{m}({})", params.join(", "));
            if method.ret != Ty::Unit {
                let _ = write!(self.out, " -> {}", self.ty(&method.ret));
            }
            if method.alloc {
                self.out.push_str(" needs Alloc");
            }
            if let Some(e) = method.fails {
                self.depth += 1;
                self.line();
                let _ = write!(self.out, "fails {}", type_name(e));
                self.depth -= 1;
            }
        }
        self.depth -= 1;
        self.line();
        self.out.push_str("}\n\n");
    }

    fn handler(&mut self, i: usize, h: &HandlerDef) {
        let _ = write!(self.out, "struct H{i} {{");
        self.depth += 1;
        for (k, t) in h.fields.iter().enumerate() {
            self.line();
            let _ = write!(self.out, "{}: {}", field_name(k), self.ty(t));
        }
        if let Some(t) = &h.borrows {
            self.line();
            let _ = write!(self.out, "{}: mut {}", field_name(h.fields.len()), self.ty(t));
        }
        self.depth -= 1;
        self.line();
        let _ = write!(self.out, "}}\nimpl S{} for H{i} {{", h.of);
        self.depth += 1;
        for (m, f) in h.methods.iter().enumerate() {
            self.line();
            self.function(&format!("s{m}"), f, vec![]);
        }
        self.depth -= 1;
        self.line();
        self.out.push_str("}\n\n");
    }

    fn function(&mut self, name: &str, f: &Function, _: Vec<Ty>) {
        if f.requires.is_some() {
            self.out.push_str("@checked");
            self.line();
        }
        if let Some(a) = f.attribute {
            let _ = write!(self.out, "@{a}");
            self.line();
        }
        let bounds = |b: &Bounds| {
            let mut all: Vec<String> = (0..32).filter(|t| b.traits >> t & 1 != 0).map(|t| format!("Tr{t}")).collect();
            all.push("Debug".into());
            all.push("Copy".into());
            if b.ordered {
                all.push("Ord".into());
            }
            all.join(" + ")
        };
        let generics: Vec<String> = f.generics.iter().enumerate().map(|(i, b)| format!("{}: {}", GENERICS[i], bounds(b))).collect();
        let generics = if generics.is_empty() { String::new() } else { format!("<{}>", generics.join(", ")) };
        let mode = |m: Mode| match m {
            Mode::Read => "",
            Mode::Mut => "mut ",
            Mode::Move => "move ",
        };
        let params: Vec<String> = f.params.iter().enumerate().map(|(i, p)| if f.method && i == 0 { format!("{}self", mode(p.mode)) } else { format!("{}v{}: {}", mode(p.mode), p.local, self.ty(&p.ty)) }).collect();
        let _ = write!(self.out, "fn {name}{generics}({})", params.join(", "));
        if f.yields {
            let _ = write!(self.out, " -> Iter<{}>", self.ty(&f.ret));
        } else if f.ret != Ty::Unit {
            let _ = write!(self.out, " -> {}", self.ty(&f.ret));
        }
        let mut needs: Vec<String> = vec![];
        if f.effects.alloc {
            needs.push("Alloc".into());
        }
        if f.effects.out {
            needs.push("Out".into());
        }
        if f.effects.io {
            needs.push("Io".into());
        }
        needs.extend(f.effects.services.iter().map(|s| format!("S{s}")));
        self.depth += 1;
        if !needs.is_empty() {
            self.line();
            let _ = write!(self.out, "needs {}", needs.join(", "));
        }
        if let Some(e) = f.effects.fails {
            self.line();
            let _ = write!(self.out, "fails {}", type_name(e));
        }
        if let Some(e) = &f.requires {
            self.line();
            self.out.push_str("requires ");
            self.expr(e, 0);
        }
        if let Some(k) = f.ensures {
            self.line();
            let _ = write!(self.out, "ensures result < {k}");
        }
        self.depth -= 1;
        self.line();
        let method = std::mem::replace(&mut self.method, f.method);
        self.block(&f.body);
        self.method = method;
        self.out.push('\n');
    }

    fn block(&mut self, b: &Block) {
        let head = std::mem::replace(&mut self.head, false);
        self.out.push('{');
        self.depth += 1;
        for s in &b.stmts {
            self.line();
            self.stmt(s);
        }
        if let Some(e) = &b.tail {
            self.line();
            self.expr(e, 0);
        }
        self.depth -= 1;
        if b.stmts.is_empty() && b.tail.is_none() {
            self.out.push('}');
        } else {
            self.line();
            self.out.push('}');
        }
        self.head = head;
    }
    fn short_block(&mut self, b: &Block) {
        let Some(e) = b.tail.as_ref().filter(|_| b.stmts.is_empty()) else { return self.block(b) };
        let head = std::mem::replace(&mut self.head, false);
        self.out.push_str("{ ");
        self.expr(e, 0);
        self.out.push_str(" }");
        self.head = head;
    }

    fn in_head(&mut self, print: impl FnOnce(&mut Self)) {
        let head = std::mem::replace(&mut self.head, true);
        print(self);
        self.head = head;
    }
    fn free(&mut self, open: &str, close: &str, print: impl FnOnce(&mut Self)) {
        let head = std::mem::replace(&mut self.head, false);
        self.out.push_str(open);
        print(self);
        self.out.push_str(close);
        self.head = head;
    }

    fn name(&self, l: usize) -> String {
        if self.method && l == 0 { "self".into() } else { format!("v{l}") }
    }
    fn label(&mut self, l: &Option<usize>) {
        if let Some(l) = l {
            let _ = write!(self.out, "'l{l}: ");
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { pat, ty, init, mutable, otherwise } => {
                self.out.push_str(if *mutable { "var " } else { "let " });
                self.pat(pat);
                if let Some(t) = ty {
                    let _ = write!(self.out, ": {}", self.ty(t));
                }
                self.out.push_str(" = ");
                self.expr(init, if otherwise.is_some() || !matches!(pat, Pat::Bind(_)) { HANDLED + 1 } else { 0 });
                if let Some(b) = otherwise {
                    self.out.push_str(" else ");
                    self.block(b);
                }
            }
            Stmt::Assign { place, op, value } => {
                self.asked += 1;
                if self.asked.is_multiple_of(2) && !(op.is_none() && matches!(place.kind, Kind::Local(_))) && matches!(place.ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float | Ty::Single | Ty::Tuple(_)) && names_only_numbers_beside(value, root(place)) {
                    self.passed_on_place(place);
                } else {
                    self.expr(place, POSTFIX);
                }
                let _ = write!(self.out, " {}= ", op.map_or("", BinOp::text));
                self.expr(value, 0);
            }
            Stmt::Expr(e) => self.expr(e, 0),
            Stmt::While { cond, body, label } => {
                self.label(label);
                self.out.push_str("while ");
                self.in_head(|p| p.expr(cond, 0));
                self.out.push(' ');
                self.block(body);
            }
            Stmt::Loop { body, label } => {
                self.label(label);
                self.out.push_str("loop ");
                self.block(body);
            }
            Stmt::For { pat, over: Over::Stepped(c), body, label } => {
                self.tasks += 1;
                let name = format!("steps{}", self.tasks);
                self.out.push('{');
                self.depth += 1;
                self.line();
                let _ = write!(self.out, "var {name} = ");
                self.chain(c);
                self.line();
                self.label(label);
                let _ = write!(self.out, "while {name}.next() is Some(");
                self.pat(pat);
                self.out.push_str(") ");
                self.block(body);
                self.depth -= 1;
                self.line();
                self.out.push('}');
            }
            Stmt::For { pat, over, body, label } => {
                self.label(label);
                self.out.push_str("for ");
                if let Over::Exclusive(_) = over {
                    self.out.push_str("mut ");
                }
                self.pat(pat);
                self.out.push_str(" in ");
                self.in_head(|p| match over {
                    Over::Range(a, b, inclusive) => p.range(a, b, *inclusive),
                    Over::Elements(e) => p.expr(e, HANDLED + 1),
                    Over::Exclusive(e) => {
                        p.out.push_str("mut ");
                        p.expr(e, POSTFIX);
                    }
                    Over::Chain(c) | Over::Stepped(c) => p.chain(c),
                });
                self.out.push(' ');
                self.block(body);
            }
            Stmt::Return(e) => self.keyword("return", e.as_ref()),
            Stmt::Break(l) => {
                self.out.push_str("break");
                if let Some(l) = l {
                    let _ = write!(self.out, " 'l{l}");
                }
            }
            Stmt::Give(l, e) => {
                self.out.push_str("break ");
                if let Some(l) = l {
                    let _ = write!(self.out, "'l{l} ");
                }
                self.expr(e, 0);
            }
            Stmt::AssignParts(places, e) => {
                self.free("(", ") = ", |p| {
                    for (i, place) in places.iter().enumerate() {
                        p.out.push_str(if i > 0 { ", " } else { "" });
                        p.expr(place, POSTFIX);
                    }
                });
                self.expr(e, 0);
            }
            Stmt::Continue(l) => {
                self.out.push_str("continue");
                if let Some(l) = l {
                    let _ = write!(self.out, " 'l{l}");
                }
            }
            Stmt::Fail(e) => self.keyword("fail", Some(e)),
            Stmt::Yield(e) => self.keyword("yield", Some(e)),
            Stmt::Defer(e) => self.keyword("defer", Some(e)),
            Stmt::Assert(e) => self.keyword("assert", Some(e)),
            Stmt::Provide { handler, fields, borrowed } => {
                let _ = write!(self.out, "provide S{} = H{handler} {{", self.p.handlers[*handler].of);
                for (i, f) in fields.iter().enumerate() {
                    let _ = write!(self.out, "{} {}: ", if i == 0 { "" } else { "," }, field_name(i));
                    self.expr(f, 0);
                }
                if let Some(e) = borrowed {
                    let _ = write!(self.out, "{} {}: mut ", if fields.is_empty() { "" } else { "," }, field_name(fields.len()));
                    self.expr(e, POSTFIX);
                }
                self.out.push_str(" }");
            }
            Stmt::ProvideMemory(m) => {
                self.out.push_str("provide Alloc = ");
                let _ = match m {
                    Memory::Arena(n) => write!(self.out, "Arena({n})"),
                    Memory::Growing => write!(self.out, "Arena {{}}"),
                    Memory::Heap => write!(self.out, "Heap {{}}"),
                    Memory::Shared => write!(self.out, "SharedArena.new()"),
                    Memory::SharedHeap => write!(self.out, "SharedHeap {{}}"),
                };
            }
            Stmt::Pause => self.out.push_str("Io.yield() else {}"),
            Stmt::Print(pieces) => {
                self.out.push_str("Out.println(");
                self.text(pieces);
                self.out.push(')');
            }
            Stmt::Scope(b) => self.block(b),
        }
    }
    fn keyword(&mut self, word: &str, e: Option<&Expr>) {
        self.out.push_str(word);
        if let Some(e) = e {
            self.out.push(' ');
            self.expr(e, 0);
        }
    }
    fn range(&mut self, a: &Expr, b: &Expr, inclusive: bool) {
        self.expr(a, RANGE + 1);
        self.out.push_str(if inclusive { "..=" } else { ".." });
        self.expr(b, RANGE + 1);
    }

    fn text(&mut self, pieces: &[Piece]) {
        self.out.push('"');
        for p in pieces {
            match p {
                Piece::Lit(s) => self.out.push_str(&text_literal(s)),
                Piece::Show(e, spec) => {
                    self.free("{", "", |p| p.shown(e));
                    let _ = match spec {
                        Spec::Plain => Ok(()),
                        Spec::Debug => write!(self.out, ":?"),
                        Spec::Hex => write!(self.out, ":x"),
                        Spec::Width(n, left) => write!(self.out, ":{}{n}", if *left { "<" } else { ">" }),
                        Spec::ZeroWidth(n) => write!(self.out, ":0{n}"),
                    };
                    self.out.push('}');
                }
            }
        }
        self.out.push('"');
    }

    fn shown(&mut self, e: &Expr) {
        self.apart(e, POSTFIX, ":");
    }
    fn item(&mut self, e: &Expr) {
        self.apart(e, 0, " < ");
    }
    fn apart(&mut self, e: &Expr, level: u8, mark: &str) {
        let start = self.out.len();
        self.expr(e, level);
        let mut depth = 0;
        let text = &self.out[start..];
        let open = text.char_indices().any(|(i, c)| {
            depth += matches!(c, '(' | '[' | '{') as i32 - matches!(c, ')' | ']' | '}') as i32;
            depth == 0 && text[i..].starts_with(mark)
        });
        if open {
            self.out.insert(start, '(');
            self.out.push(')');
        }
    }

    fn pats(&mut self, ps: &[Pat]) {
        for (i, p) in ps.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.pat(p);
        }
    }
    fn pat(&mut self, p: &Pat) {
        match p {
            Pat::Wild => self.out.push('_'),
            Pat::Bind(l) => self.out.push_str(&self.name(*l)),
            Pat::Mut(l) => {
                let _ = write!(self.out, "mut {}", self.name(*l));
            }
            Pat::Int(x) => {
                let _ = write!(self.out, "{x}");
            }
            Pat::Range(a, b) => {
                let _ = write!(self.out, "{a}..={b}");
            }
            Pat::Bool(b) => {
                let _ = write!(self.out, "{b}");
            }
            Pat::Char(c) => self.out.push_str(&char_literal(*c)),
            Pat::Str(s) => {
                let _ = write!(self.out, "\"{}\"", text_literal(s));
            }
            Pat::Tuple(ps) => {
                self.out.push('(');
                self.pats(ps);
                self.out.push_str(if ps.len() == 1 { ",)" } else { ")" });
            }
            Pat::Struct(id, ps) => {
                let _ = write!(self.out, "{} {{ ", type_name(*id));
                self.named(ps);
                let Body::Struct(fields) = &self.p.types[*id].body else { panic!("a struct pattern names a struct") };
                self.out.push_str(match (ps.is_empty(), ps.len() < fields.len()) {
                    (true, true) => ".. }",
                    (false, true) => ", .. }",
                    _ => " }",
                });
            }
            Pat::Variant(id, n, ps) => {
                self.out.push_str(&variant_name(*id, *n));
                let Body::Enum(variants) = &self.p.types[*id].body else { panic!("a variant pattern names an enum") };
                match variants[*n].shape {
                    Shape::Unit => {}
                    Shape::Tuple => {
                        self.out.push('(');
                        self.pats(ps);
                        self.out.push(')');
                    }
                    Shape::Record => {
                        self.out.push_str(" { ");
                        self.named(&ps.iter().cloned().enumerate().collect::<Vec<_>>());
                        self.out.push_str(" }");
                    }
                }
            }
            Pat::Some(p) => self.wrapped("Some", p),
            Pat::None => self.out.push_str("None"),
            Pat::Ok(p) => self.wrapped("Ok", p),
            Pat::Err(p) => self.wrapped("Err", p),
            Pat::Or(ps) => {
                for (i, p) in ps.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(" | ");
                    }
                    self.pat(p);
                }
            }
            Pat::At(l, p) => {
                let _ = write!(self.out, "{} @ ", self.name(*l));
                self.pat(p);
            }
            Pat::Sequence(head, rest, tail) => {
                self.out.push('[');
                self.pats(head);
                if let Some(rest) = rest {
                    if !head.is_empty() {
                        self.out.push_str(", ");
                    }
                    self.out.push_str("..");
                    if let Some(l) = rest {
                        self.out.push_str(&self.name(*l));
                    }
                }
                if !tail.is_empty() {
                    if !head.is_empty() || rest.is_some() {
                        self.out.push_str(", ");
                    }
                    self.pats(tail);
                }
                self.out.push(']');
            }
        }
    }
    fn named(&mut self, ps: &[(usize, Pat)]) {
        for (k, (i, p)) in ps.iter().enumerate() {
            if k > 0 {
                self.out.push_str(", ");
            }
            self.out.push_str(&field_name(*i));
            self.out.push_str(": ");
            self.pat(p);
        }
    }
    fn wrapped(&mut self, name: &str, p: &Pat) {
        self.out.push_str(name);
        self.out.push('(');
        self.pat(p);
        self.out.push(')');
    }

    fn exprs(&mut self, open: &str, es: &[Expr], close: &str) {
        self.free(open, close, |p| {
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    p.out.push_str(", ");
                }
                p.item(e);
            }
        });
    }

    fn lambda(&mut self, l: &Lambda) {
        self.out.push('|');
        for (i, (mode, local, ty)) in l.params.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            if *mode == Mode::Mut {
                self.out.push_str("mut ");
            }
            self.out.push_str(&self.name(*local));
            if l.annotated {
                let _ = write!(self.out, ": {}", self.ty(ty));
            }
        }
        self.out.push_str("| ");
        match &l.body.tail {
            Some(e) if l.body.stmts.is_empty() => self.apart(e, HANDLED + 1, " < "),
            _ => self.block(&l.body),
        }
    }

    fn passed_on_place(&mut self, place: &Expr) {
        let _ = write!(self.out, "{}(mut ", PLACES[self.asked % PLACES.len()].0);
        self.expr(place, POSTFIX);
        self.out.push(')');
    }
    fn args(&mut self, args: &[Arg]) {
        let trailing = args.last().and_then(|a| if let Arg::Lambda(l) = a { Some(l.clone()) } else { None }).filter(|l| !self.head && !l.body.stmts.is_empty());
        let inside = &args[..args.len() - trailing.is_some() as usize];
        let passed_on = std::mem::take(&mut self.passed_on);
        self.free("(", ")", |p| {
            for (i, a) in inside.iter().enumerate() {
                if i > 0 {
                    p.out.push_str(", ");
                }
                if let (Arg::Mut(e), 1) = (a, passed_on.checked_shr(i as u32).unwrap_or(0) & 1) {
                    p.asked += 1;
                    p.out.push_str("mut ");
                    p.passed_on_place(e);
                } else {
                    p.arg(a);
                }
            }
        });
        if let Some(l) = trailing {
            self.out.push(' ');
            self.lambda(&l);
        }
    }
    fn arg(&mut self, a: &Arg) {
        match a {
            Arg::Read(e) | Arg::Move(e) => self.item(e),
            Arg::Mut(e) => {
                self.out.push_str("mut ");
                self.expr(e, POSTFIX);
            }
            Arg::Lambda(l) => self.lambda(l),
        }
    }

    fn arms(&mut self, arms: &[Arm]) {
        let head = std::mem::replace(&mut self.head, false);
        self.out.push('{');
        self.depth += 1;
        for a in arms {
            self.line();
            self.pat(&a.pat);
            if let Some(g) = &a.guard {
                self.out.push_str(" if ");
                self.in_head(|p| p.expr(g, 0));
            }
            self.out.push_str(" => ");
            match &a.body.tail {
                Some(e) if a.body.stmts.is_empty() && !matches!(e.kind, Kind::Block(_) | Kind::Spawned(..) | Kind::Called { .. }) => self.expr(e, 0),
                _ => self.block(&a.body),
            }
        }
        self.depth -= 1;
        self.line();
        self.out.push('}');
        self.head = head;
    }

    fn chain(&mut self, c: &Chain) {
        match &c.source {
            Source::Range(a, b, inclusive) => {
                self.free("(", ")", |p| p.range(a, b, *inclusive));
                self.out.push_str(".iter()");
            }
            Source::Reversed(a, b) => {
                self.free("(", ")", |p| p.range(a, b, false));
                self.out.push_str(".rev()");
            }
            Source::Elements(e) => self.suffixed(e, ".iter()"),
            Source::Backwards(e) => self.suffixed(e, ".rev()"),
            Source::Characters(e) => self.suffixed(e, ".chars()"),
            Source::Bytes(e) => self.suffixed(e, ".bytes().iter()"),
            Source::Windows(e, n) => self.suffixed(e, &format!(".windows({n})")),
            Source::Generator(e) => self.expr(e, POSTFIX),
        }
        for a in &c.adapters {
            let one = |p: &mut Self, name: &str, l: &Lambda| {
                p.out.push_str(name);
                p.free("(", ")", |p| p.lambda(l));
            };
            match a {
                Adapter::Map(l) => one(self, ".map", l),
                Adapter::Filter(l) => one(self, ".filter", l),
                Adapter::FilterMap(l) => one(self, ".filter_map", l),
                Adapter::TakeWhile(l) => one(self, ".take_while", l),
                Adapter::SkipWhile(l) => one(self, ".skip_while", l),
                Adapter::FlatMap(l, inner) => {
                    let name = self.name(l.params[0].1);
                    let _ = write!(self.out, ".flat_map(|{name}| ");
                    self.free("", ")", |p| p.chain(inner));
                }
                Adapter::Take(e) => self.exprs(".take(", std::slice::from_ref(e), ")"),
                Adapter::Skip(e) => self.exprs(".skip(", std::slice::from_ref(e), ")"),
                Adapter::StepBy(n) => {
                    let _ = write!(self.out, ".step_by({n})");
                }
                Adapter::Enumerate => self.out.push_str(".enumerate()"),
                Adapter::Append(c) => self.free(".chain(", ")", |p| p.chain(c)),
                Adapter::Zip(c) => self.free(".zip(", ")", |p| p.chain(c)),
                Adapter::Dedup => self.out.push_str(".dedup()"),
                Adapter::Scan(e, l) => self.free(".scan(", ")", |p| {
                    p.expr(e, 0);
                    p.out.push_str(", ");
                    p.lambda(l);
                }),
            }
        }
    }
    fn suffixed(&mut self, e: &Expr, suffix: &str) {
        self.expr(e, POSTFIX);
        self.out.push_str(suffix);
    }

    fn level(&self, e: &Expr) -> u8 {
        match &e.kind {
            Kind::Unary(..) => UNARY,
            Kind::Int(x, _) if *x < 0 => UNARY,
            Kind::Float(bits) if f64::from_bits(*bits).is_sign_negative() => UNARY,
            Kind::Moved(_) => HANDLED + 1,
            Kind::Binary(op, ..) => op.level(),
            Kind::Cast(_) => CAST,
            Kind::Is(..) | Kind::Items(..) => COMPARISON,
            Kind::If(..) | Kind::Match(..) | Kind::MatchMut(..) | Kind::Block(_) | Kind::LoopValue(..) | Kind::Spawned(..) | Kind::Called { .. } => 0,
            Kind::ElseValue(..) | Kind::MapTasks(..) => HANDLED,
            Kind::Struct(..) | Kind::Variant(..) if self.head => 0,
            Kind::Call(callee, args, handle) => match handle {
                Handle::Plain | Handle::Question | Handle::Convert(_) if self.head && matches!(args.last(), Some(Arg::Lambda(_))) => POSTFIX,
                Handle::Plain | Handle::Question | Handle::Convert(_) => POSTFIX,
                Handle::Try => 0,
                _ if matches!(callee, Callee::Local(_)) => HANDLED,
                _ => HANDLED,
            },
            _ => POSTFIX,
        }
    }

    fn expr(&mut self, e: &Expr, least: u8) {
        let level = self.level(e);
        let bare = level >= least && !(self.head && matches!(level, HANDLED)) && !(self.head && matches!(e.kind, Kind::Struct(..) | Kind::Variant(..) | Kind::If(..) | Kind::Match(..) | Kind::MatchMut(..) | Kind::Block(_) | Kind::LoopValue(..) | Kind::Spawned(..)));
        if !bare {
            return self.free("(", ")", |p| p.expr(e, 0));
        }
        match &e.kind {
            Kind::Int(x, suffix) => {
                let _ = write!(self.out, "{x}");
                if *suffix {
                    self.out.push_str(&self.ty(&e.ty));
                }
            }
            Kind::Bool(b) => {
                let _ = write!(self.out, "{b}");
            }
            Kind::Char(c) => self.out.push_str(&char_literal(*c)),
            Kind::Float(bits) => {
                self.out.push_str(&float_literal(*bits));
                if e.ty == Ty::Single {
                    self.out.push_str("f32");
                }
            }
            Kind::Str(s) => {
                let _ = write!(self.out, "\"{}\"", text_literal(s));
            }
            Kind::Text(pieces) => self.text(pieces),
            Kind::Unit => self.out.push_str("()"),
            Kind::Local(l) => self.out.push_str(&self.name(*l)),
            Kind::Moved(l) => {
                let _ = write!(self.out, "move {}", self.name(*l));
            }
            Kind::Const(c) => {
                let _ = write!(self.out, "C{c}");
            }
            Kind::Field(b, i) => {
                self.expr(b, POSTFIX);
                self.out.push('.');
                if let Ty::Tuple(_) = b.ty {
                    let _ = write!(self.out, "{i}");
                } else {
                    self.out.push_str(&field_name(*i));
                }
            }
            Kind::Index(b, i) => {
                self.expr(b, POSTFIX);
                self.free("[", "]", |p| p.expr(i, 0));
            }
            Kind::Slice(b, from, to, inclusive) => {
                self.expr(b, POSTFIX);
                self.free("[", "]", |p| {
                    if let Some(e) = from {
                        p.expr(e, RANGE + 1);
                    }
                    p.out.push_str(if *inclusive { "..=" } else { ".." });
                    if let Some(e) = to {
                        p.expr(e, RANGE + 1);
                    }
                });
            }
            Kind::Unary(op, a) => {
                self.out.push(match op {
                    UnOp::Neg => '-',
                    UnOp::Not => '!',
                    UnOp::BitNot => '~',
                });
                self.expr(a, POSTFIX);
            }
            Kind::Binary(op, a, b) => {
                let level = op.level();
                self.expr(a, level + (level == COMPARISON) as u8);
                let _ = write!(self.out, " {} ", op.text());
                self.expr(b, level + 1);
            }
            Kind::Cast(a) => {
                self.expr(a, CAST);
                let _ = write!(self.out, " as {}", self.ty(&e.ty));
            }
            Kind::If(c, a, b) => {
                self.out.push_str("if ");
                self.in_head(|p| p.expr(c, 0));
                self.out.push(' ');
                self.short_block(a);
                if let Some(b) = b {
                    self.out.push_str(" else ");
                    match &b.tail {
                        Some(e) if b.stmts.is_empty() && matches!(e.kind, Kind::If(..)) => self.expr(e, 0),
                        _ => self.short_block(b),
                    }
                }
            }
            Kind::Match(from, arms) | Kind::MatchMut(from, arms) => {
                let changes = matches!(e.kind, Kind::MatchMut(..));
                self.out.push_str(if changes { "match mut " } else { "match " });
                self.in_head(|p| p.expr(from, if changes { POSTFIX } else { 0 }));
                self.out.push(' ');
                self.arms(arms);
            }
            Kind::Block(b) => self.block(b),
            Kind::Is(e, p) => {
                self.expr(e, COMPARISON + 1);
                self.out.push_str(" is ");
                self.pat(p);
            }
            Kind::Tuple(es) => self.exprs("(", es, if es.len() == 1 { ",)" } else { ")" }),
            Kind::List(es) => self.exprs("[", es, "]"),
            Kind::Repeated(e, n) => {
                self.free("[", "", |p| p.expr(e, 0));
                let _ = write!(self.out, "; {n}]");
            }
            Kind::VecRepeated(e, n) => {
                self.free("[", "", |p| p.expr(e, 0));
                self.free("; ", "]", |p| p.expr(n, 0));
            }
            Kind::LoopValue(b, label) => {
                self.label(label);
                self.out.push_str("loop ");
                self.block(b);
            }
            Kind::Items(c, items) => {
                self.chain(c);
                self.out.push_str(" is [");
                self.pats(items);
                self.out.push(']');
            }
            Kind::Struct(given, base) => {
                let Ty::Named(id, _) = &e.ty else { panic!("a struct literal has a struct type") };
                self.out.push_str(&type_name(*id));
                self.free(" {", " }", |p| {
                    for (k, (i, e)) in given.iter().enumerate() {
                        let _ = write!(p.out, "{} {}: ", if k == 0 { "" } else { "," }, field_name(*i));
                        p.expr(e, 0);
                    }
                    if let Some(b) = base {
                        p.out.push_str(if given.is_empty() { " .." } else { ", .." });
                        p.expr(b, POSTFIX);
                    }
                });
            }
            Kind::Variant(n, es) => {
                let Ty::Named(id, _) = &e.ty else { panic!("a variant has an enum type") };
                let Body::Enum(variants) = &self.p.types[*id].body else { panic!("a variant has an enum type") };
                let _ = write!(self.out, "{}.{}", type_name(*id), variant_name(*id, *n));
                match variants[*n].shape {
                    Shape::Unit => {}
                    Shape::Tuple => self.exprs("(", es, ")"),
                    Shape::Record => self.free(" {", " }", |p| {
                        for (i, e) in es.iter().enumerate() {
                            let _ = write!(p.out, "{} {}: ", if i == 0 { "" } else { "," }, field_name(i));
                            p.expr(e, 0);
                        }
                    }),
                }
            }
            Kind::Some(e) => self.exprs("Some(", std::slice::from_ref(e), ")"),
            Kind::None => self.out.push_str("None"),
            Kind::Ok(e) => self.exprs("Ok(", std::slice::from_ref(e), ")"),
            Kind::Err(e) => self.exprs("Err(", std::slice::from_ref(e), ")"),
            Kind::EmptyMap => self.out.push_str("Map.new()"),
            Kind::Clone(e) => self.suffixed(e, ".clone()"),
            Kind::Call(callee, args, handle) => self.call(callee, args, handle),
            Kind::Std(f, args) => self.std(*f, args, &e.ty),
            Kind::ElseValue(e, b) => {
                self.expr(e, HANDLED + 1 + matches!(e.kind, Kind::Moved(_)) as u8);
                self.out.push_str(" else ");
                self.short_block(b);
            }
            Kind::Propagate(e) => self.suffixed(e, "?"),
            Kind::Both(a, b) => {
                self.out.push_str("Io.both");
                self.free("(", ")", |p| {
                    p.lambda(a);
                    p.out.push_str(", ");
                    p.lambda(b);
                });
            }
            Kind::Called { moves, varies, held, .. } => {
                self.tasks += 1;
                let name = format!("held{}", self.tasks);
                self.out.push('{');
                self.depth += 1;
                self.line();
                let _ = write!(self.out, "{} {name} = {}", if *varies { "var" } else { "let" }, if *moves { "move " } else { "" });
                self.free("", "", |p| p.lambda(held));
                self.line();
                let _ = write!(self.out, "{name}()");
                self.depth -= 1;
                self.line();
                self.out.push('}');
            }
            Kind::Spawned(l, b) => {
                self.tasks += 1;
                let task = format!("task{}", self.tasks);
                self.out.push('{');
                self.depth += 1;
                self.line();
                let _ = write!(self.out, "let {task} = Io.spawn");
                self.free("(", ")", |p| p.lambda(l));
                self.line();
                self.free("", "", |p| b.stmts.iter().for_each(|s| {
                    p.stmt(s);
                    p.line();
                }));
                let _ = write!(self.out, "Io.wait(move {task})");
                self.depth -= 1;
                self.line();
                self.out.push('}');
            }
            Kind::MapTasks(e, limit, l) => {
                self.out.push_str("Io.map");
                self.free("(", ")", |p| {
                    p.item(e);
                    let _ = write!(p.out, ", {limit}, ");
                    p.lambda(l);
                });
                self.out.push_str(" else { [] }");
            }
            Kind::Chain(c, sink) => {
                self.chain(c);
                self.sink(sink);
            }
        }
    }

    fn sink(&mut self, sink: &Sink) {
        let one = |p: &mut Self, name: &str, l: &Lambda| {
            p.out.push_str(name);
            p.free("(", ")", |p| p.lambda(l));
        };
        match sink {
            Sink::Count => self.out.push_str(".count()"),
            Sink::Sum => self.out.push_str(".sum()"),
            Sink::Product => self.out.push_str(".product()"),
            Sink::Min => self.out.push_str(".min()"),
            Sink::Max => self.out.push_str(".max()"),
            Sink::First => self.out.push_str(".first()"),
            Sink::Last => self.out.push_str(".last()"),
            Sink::Collect => self.out.push_str(".collect()"),
            Sink::Nth(e) => self.exprs(".nth(", std::slice::from_ref(e), ")"),
            Sink::Any(l) => one(self, ".any", l),
            Sink::All(l) => one(self, ".all", l),
            Sink::Find(l) => one(self, ".find", l),
            Sink::Position(l) => one(self, ".position", l),
            Sink::Each(l) => one(self, ".each", l),
            Sink::Fold(e, l) => self.free(".fold(", ")", |p| {
                p.expr(e, 0);
                p.out.push_str(", ");
                p.lambda(l);
            }),
        }
    }

    fn call(&mut self, callee: &Callee, args: &[Arg], handle: &Handle) {
        if let Handle::Try = handle {
            self.out.push_str("try ");
        }
        match callee {
            Callee::Function(f, tys) => {
                let _ = write!(self.out, "g{f}");
                if !tys.is_empty() {
                    let tys: Vec<String> = tys.iter().map(|t| self.ty(t)).collect();
                    let _ = write!(self.out, "<{}>", tys.join(", "));
                }
                let called = &self.p.functions[*f];
                self.asked += 1;
                if called.requires.is_none() && self.asked % 4 != 0 {
                    self.passed_on = called.params.iter().enumerate().filter(|(i, q)| *i < 64 && !matches!(q.ty, Ty::Slice(_) | Ty::Callback(..))).map(|(i, _)| 1 << i).sum();
                }
                self.args(args);
            }
            Callee::Local(l) => {
                self.out.push_str(&self.name(*l));
                self.args(args);
            }
            Callee::Helper(h) => {
                self.out.push_str(&helper(*h).name);
                self.args(args);
            }
            Callee::Service(s, m) => {
                let _ = write!(self.out, "S{s}.s{m}");
                self.args(args);
            }
            Callee::Operator(k) => {
                let o = &self.p.operators[*k];
                let (Arg::Read(a) | Arg::Mut(a), Arg::Read(b)) = (&args[0], &args[1]) else { panic!("operators borrow their operands") };
                self.out.push_str(if o.assigns { "" } else { "(" });
                self.expr(a, POSTFIX);
                let _ = write!(self.out, " {}{} ", o.op.text(), if o.assigns { "=" } else { "" });
                self.expr(b, POSTFIX);
                self.out.push_str(if o.assigns { "" } else { ")" });
            }
            Callee::Method(t, m) => {
                let Arg::Read(receiver) = &args[0] else { panic!("trait methods borrow their receiver") };
                self.asked += 1;
                if self.asked % 4 < 2 && !matches!(receiver.kind, Kind::Moved(_) | Kind::If(..) | Kind::Match(..) | Kind::MatchMut(..) | Kind::ElseValue(..)) {
                    let _ = write!(self.out, "{}{t}x{m}", if self.asked % 4 == 0 { "lent" } else { "listed" });
                    self.args(args);
                } else {
                    self.expr(receiver, POSTFIX);
                    let _ = write!(self.out, ".m{t}x{m}");
                    self.args(&args[1..]);
                }
            }
        }
        match handle {
            Handle::Plain | Handle::Try => {}
            Handle::Question | Handle::Convert(_) => self.out.push('?'),
            Handle::Else(b) => {
                self.out.push_str(" else ");
                self.short_block(b);
            }
            Handle::Catch(arms) => {
                self.out.push_str(" catch ");
                self.arms(arms);
            }
            Handle::CatchAll(l, b) => {
                let _ = write!(self.out, " catch {} ", self.name(*l));
                self.block(b);
            }
        }
    }

    fn std(&mut self, f: Std, args: &[Arg], ty: &Ty) {
        let (Arg::Read(first) | Arg::Move(first) | Arg::Mut(first)) = &args[0] else { panic!("closures go to chains") };
        match form(f, ty) {
            Form::Free(name) => {
                self.out.push_str(name);
                self.args(args);
            }
            Form::Property(name) => {
                self.expr(first, POSTFIX);
                self.out.push('.');
                self.out.push_str(name);
            }
            Form::Method(name) => {
                self.expr(first, POSTFIX);
                self.out.push('.');
                self.out.push_str(name);
                self.args(&args[1..]);
            }
        }
    }
}
