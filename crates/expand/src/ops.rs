use crate::compile::TyLite;
use crate::eval::{Evaluator, R};
use dream_base::written::{token_is, token_text};
use crate::value::*;
use dream_ast::{BinOp, UnOp};
use dream_base::{Symbol, sym};
use std::cmp::Ordering;
use std::fmt::Write;
use std::rc::Rc;

impl Evaluator<'_> {
    pub fn unary(&mut self, op: UnOp, v: Value) -> R<Value> {
        Ok(match (op, v) {
            (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
            (UnOp::Neg, Value::Float(f)) => Value::Float(-f),
            (UnOp::Neg, Value::Int(i)) => {
                let r = -i.wide();
                if !i.ty.holds(r) {
                    return self.trapped(format!("-{} overflows {}", i.wide(), i.ty.name()));
                }
                Value::typed(r, i.ty)
            }
            (UnOp::BitNot, Value::Int(i)) => Value::typed(i.ty.truncate(!i.wide()), i.ty),
            (_, v) => {
                let what = v.describe();
                return self.trapped(format!("`{}` does not apply to {what}", op.as_str()));
            }
        })
    }

    pub fn binary(&mut self, op: BinOp, a: Value, b: Value) -> R<Value> {
        if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
            return self.integers(op, *x, *y);
        }
        match op {
            BinOp::Eq => return Ok(Value::Bool(self.equal(&a, &b))),
            BinOp::Ne => return Ok(Value::Bool(!self.equal(&a, &b))),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if let (Value::Float(x), Value::Float(y)) = (&a, &b) {
                    return Ok(Value::Bool(match op {
                        BinOp::Lt => x < y,
                        BinOp::Le => x <= y,
                        BinOp::Gt => x > y,
                        _ => x >= y,
                    }));
                }
                let o = self.compare(&a, &b)?;
                return Ok(Value::Bool(match op {
                    BinOp::Lt => o == Ordering::Less,
                    BinOp::Le => o != Ordering::Greater,
                    BinOp::Gt => o == Ordering::Greater,
                    _ => o != Ordering::Less,
                }));
            }
            _ => {}
        }
        Ok(match (op, a, b) {
            (BinOp::Add, Value::Float(x), Value::Float(y)) => Value::Float(x + y),
            (BinOp::Sub, Value::Float(x), Value::Float(y)) => Value::Float(x - y),
            (BinOp::Mul, Value::Float(x), Value::Float(y)) => Value::Float(x * y),
            (BinOp::Div, Value::Float(x), Value::Float(y)) => Value::Float(x / y),
            (BinOp::Rem, Value::Float(x), Value::Float(y)) => Value::Float(x % y),
            (BinOp::BitAnd, Value::Bool(x), Value::Bool(y)) => Value::Bool(x & y),
            (BinOp::BitOr, Value::Bool(x), Value::Bool(y)) => Value::Bool(x | y),
            (BinOp::BitXor, Value::Bool(x), Value::Bool(y)) => Value::Bool(x ^ y),
            (BinOp::Add, Value::Code(mut x), b @ (Value::Code(_) | Value::Tokens(_) | Value::Token(_))) => {
                let y = self.to_code(&b)?;
                self.charge(48)?;
                if Rc::strong_count(&x.rc) > 1 {
                    self.burn(x.rc.len())?;
                }
                x.push(Piece::Code(y, Lead { nl: false, ws: true }));
                Value::Code(x)
            }
            (_, a, b) => {
                if let Some(name) = operator_method(op)
                    && let Some(m) = self.find_method(&a, Symbol::intern(name))
                {
                    let f = self.function(m);
                    return self.call(&f, vec![a, b]);
                }
                let (x, y) = (a.describe(), b.describe());
                return self.trapped(format!("`{}` does not apply to {x} and {y}", op.as_str()));
            }
        })
    }

    fn integers(&mut self, op: BinOp, x: Int, y: Int) -> R<Value> {
        let ty = if x.ty == IntTy::Lit { y.ty } else { x.ty };
        let shift = matches!(op, BinOp::Shl | BinOp::Shr | BinOp::WShl | BinOp::WShr);
        let ty = if shift { x.ty } else { ty };
        if !shift && x.ty != y.ty && x.ty != IntTy::Lit && y.ty != IntTy::Lit {
            return self.trapped(format!("`{}` needs two values of one type, found {} and {}", op.as_str(), x.ty.name(), y.ty.name()));
        }
        let (a, b) = (x.wide(), y.wide());
        let r = match op {
            BinOp::Eq => return Ok(Value::Bool(a == b)),
            BinOp::Ne => return Ok(Value::Bool(a != b)),
            BinOp::Lt => return Ok(Value::Bool(a < b)),
            BinOp::Le => return Ok(Value::Bool(a <= b)),
            BinOp::Gt => return Ok(Value::Bool(a > b)),
            BinOp::Ge => return Ok(Value::Bool(a >= b)),
            BinOp::Add => a + b,
            BinOp::Sub => a - b,
            BinOp::Mul => a * b,
            BinOp::Div | BinOp::Rem => {
                if b == 0 {
                    return self.trapped("division by zero");
                }
                if op == BinOp::Div { a / b } else { a % b }
            }
            BinOp::WAdd => ty.truncate(a + b),
            BinOp::WSub => ty.truncate(a - b),
            BinOp::WMul => ty.truncate(a * b),
            BinOp::SAdd => (a + b).clamp(ty.min(), ty.max()),
            BinOp::SSub => (a - b).clamp(ty.min(), ty.max()),
            BinOp::Shl | BinOp::Shr => {
                if b < 0 || b >= ty.bits() as i128 {
                    return self.trapped(format!("shifting {} by {b} is out of range", ty.name()));
                }
                if op == BinOp::Shl { ty.truncate(a << b) } else { a >> b }
            }
            BinOp::WShl => ty.truncate(a << (b & (ty.bits() as i128 - 1))),
            BinOp::WShr => a >> (b & (ty.bits() as i128 - 1)),
            BinOp::BitAnd => a & b,
            BinOp::BitOr => a | b,
            BinOp::BitXor => a ^ b,
            BinOp::And | BinOp::Or | BinOp::Implies => return self.trapped(format!("`{}` needs two bools", op.as_str())),
        };
        if !ty.holds(r) {
            return self.trapped(format!("{a} {} {b} overflows {}", op.as_str(), ty.name()));
        }
        Ok(Value::typed(r, ty))
    }

    pub fn cast(&mut self, v: Value, t: &TyLite) -> R<Value> {
        Ok(match (v, t) {
            (Value::Int(i), TyLite::Int(to)) => Value::typed(to.truncate(i.wide()), *to),
            (Value::Int(i), TyLite::Float) => Value::Float(i.wide() as f64),
            (Value::Float(f), TyLite::Int(to)) => Value::typed(if f.is_nan() { 0 } else { (f as i128).clamp(to.min(), to.max()) }, *to),
            (Value::Float(f), TyLite::Float) => Value::Float(f),
            (Value::Char(c), TyLite::Int(to)) => Value::typed(to.truncate(c as i128), *to),
            (Value::Bool(b), TyLite::Int(to)) => Value::typed(b as i128, *to),
            (Value::Int(i), TyLite::Any) if i.wide() >= 0 && char::from_u32(i.wide() as u32).is_some() => Value::Char(i.wide() as u32),
            (v, TyLite::Any) => v,
            (v, _) => {
                let what = v.describe();
                return self.trapped(format!("{what} cannot be converted with `as` here"));
            }
        })
    }
    pub fn coerce(&mut self, v: Value, t: &TyLite) -> R<Value> {
        Ok(match (v, t) {
            (Value::Int(i), TyLite::Int(to)) if i.ty == IntTy::Lit => {
                if !to.holds(i.wide()) {
                    return self.trapped(format!("{} does not fit in {}", i.wide(), to.name()));
                }
                Value::typed(i.wide(), *to)
            }
            (Value::Int(i), TyLite::Float) if i.ty == IntTy::Lit => Value::Float(i.wide() as f64),
            (Value::List(l), TyLite::List(el)) if **el == TyLite::Code => Value::List(List { code: true, ..l }),
            (Value::List(mut l), TyLite::List(el)) if el.matters() => {
                let settled = match (l.items().first(), &**el) {
                    (None, _) => true,
                    (Some(Value::Int(i)), TyLite::Int(to)) => i.ty == *to,
                    (Some(Value::Struct(_)), TyLite::Adt(_)) => true,
                    _ => false,
                };
                if settled {
                    return Ok(Value::List(l));
                }
                let items = std::mem::take(l.owned());
                self.burn(items.len())?;
                let mut out = Vec::with_capacity(items.len());
                for x in items {
                    out.push(self.coerce(x, el)?);
                }
                Value::list(out)
            }
            (Value::Enum(mut e), TyLite::Option(el)) if e.adt == AdtId::OPTION && el.matters() => {
                if let Some(p) = &mut e.fields {
                    let x = self.coerce(p[0].clone(), el)?;
                    *p = Rc::new(vec![x]);
                }
                Value::Enum(e)
            }
            (Value::Tuple(l), TyLite::Tuple(ts)) if l.len() == ts.len() => {
                let mut out = Vec::with_capacity(l.len());
                for (x, t) in l.iter().zip(ts.iter()) {
                    out.push(self.coerce(x.clone(), t)?);
                }
                Value::Tuple(Rc::new(out))
            }
            (Value::Enum(mut e), TyLite::Adt(a)) if e.adt != *a => {
                if self.world.adt(*a).is_enum && self.world.adt(*a).variant(e.name).is_some() {
                    e.adt = *a;
                }
                Value::Enum(e)
            }
            (v, _) => v,
        })
    }

    pub fn equal(&self, a: &Value, b: &Value) -> bool {
        let all = |x: &[Value], y: &[Value]| x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.equal(p, q));
        match (a, b) {
            (Value::Int(x), Value::Int(y)) => x.wide() == y.wide(),
            (Value::Str(x), Value::Str(y)) => x.as_str() == y.as_str(),
            (Value::Char(x), Value::Char(y)) => x == y,
            (Value::Bool(x), Value::Bool(y)) => x == y,
            (Value::Float(x), Value::Float(y)) => x == y,
            (Value::Unit, Value::Unit) => true,
            (Value::List(x), Value::List(y)) => all(x.items(), y.items()),
            (Value::Tuple(x), Value::Tuple(y)) => all(x, y),
            (Value::Struct(x), Value::Struct(y)) => x.adt == y.adt && all(&x.fields, &y.fields),
            (Value::Enum(x), Value::Enum(y)) => {
                x.name == y.name
                    && match (&x.fields, &y.fields) {
                        (Some(p), Some(q)) => all(p, q),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (Value::Map(x), Value::Map(y)) => x.live == y.live && x.index.keys().all(|k| y.get(k).is_some_and(|v| self.equal(v, x.get(k).unwrap()))),
            (Value::Set(x), Value::Set(y)) => x.live == y.live && x.index.keys().all(|k| y.index.contains_key(k)),
            (Value::Span(x), Value::Span(y)) => x == y,
            (Value::Token(x), Value::Token(y)) => x.kind == y.kind && token_text(x) == token_text(y),
            (Value::Token(x), Value::Str(y)) | (Value::Str(y), Value::Token(x)) => token_is(x, y.as_str()),
            (Value::Type(x), Value::Type(y)) => self.type_text(x) == self.type_text(y),
            (Value::Type(x), Value::Str(y)) | (Value::Str(y), Value::Type(x)) => self.type_text(x) == y.as_str(),
            _ => false,
        }
    }
    pub fn compare(&mut self, a: &Value, b: &Value) -> R<Ordering> {
        let lists = |s: &mut Self, x: &[Value], y: &[Value]| {
            for (p, q) in x.iter().zip(y) {
                match s.compare(p, q)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            Ok(x.len().cmp(&y.len()))
        };
        Ok(match (a, b) {
            (Value::Int(x), Value::Int(y)) => x.wide().cmp(&y.wide()),
            (Value::Char(x), Value::Char(y)) => x.cmp(y),
            (Value::Str(x), Value::Str(y)) => x.as_str().cmp(y.as_str()),
            (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
            (Value::Float(x), Value::Float(y)) => x.partial_cmp(y).unwrap_or(Ordering::Equal),
            (Value::Unit, Value::Unit) => Ordering::Equal,
            (Value::List(x), Value::List(y)) => lists(self, x.items(), y.items())?,
            (Value::Tuple(x), Value::Tuple(y)) => lists(self, x, y)?,
            (Value::Struct(x), Value::Struct(y)) if x.adt == y.adt => {
                if let Some(m) = self.find_method(a, sym::CMP) {
                    let f = self.function(m);
                    return Ok(match self.call(&f, vec![a.clone(), b.clone()])? {
                        Value::Enum(e) if e.name == sym::LESS => Ordering::Less,
                        Value::Enum(e) if e.name == sym::GREATER => Ordering::Greater,
                        _ => Ordering::Equal,
                    });
                }
                lists(self, &x.fields, &y.fields)?
            }
            (Value::Enum(x), Value::Enum(y)) => {
                let rank = |e: &Variant| self.world.adt(e.adt).variant(e.name);
                match rank(x).cmp(&rank(y)) {
                    Ordering::Equal => {
                        let (p, q) = (x.fields.clone(), y.fields.clone());
                        lists(self, p.as_ref().map_or(&[], |p| &p[..]), q.as_ref().map_or(&[], |q| &q[..]))?
                    }
                    o => o,
                }
            }
            _ => {
                let (x, y) = (a.describe(), b.describe());
                return self.trapped(format!("{x} and {y} cannot be compared"));
            }
        })
    }

    pub fn debug(&self, v: &Value) -> String {
        let mut s = String::new();
        self.debug_to(&mut s, v, 0);
        if s.len() > 400 {
            let cut = (0..=400).rev().find(|i| s.is_char_boundary(*i)).unwrap();
            s.truncate(cut);
            s.push_str("...");
        }
        s
    }
    pub fn debug_to(&self, o: &mut String, v: &Value, depth: u32) {
        if depth > 64 {
            return o.push_str("...");
        }
        let list = |o: &mut String, vs: &[Value], open: &str, close: &str| {
            o.push_str(open);
            for (i, x) in vs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                self.debug_to(o, x, depth + 1);
            }
            o.push_str(close);
        };
        let record = |o: &mut String, names: &[Symbol], vs: &[Value]| {
            for (i, (n, x)) in names.iter().zip(vs).enumerate() {
                o.push_str(if i > 0 { ", " } else { " { " });
                let _ = write!(o, "{n}: ");
                self.debug_to(o, x, depth + 1);
            }
            o.push_str(if names.is_empty() { " {}" } else { " }" });
        };
        match v {
            Value::Unit => o.push_str("()"),
            Value::Str(s) => {
                let _ = write!(o, "{:?}", s.as_str());
            }
            Value::Char(c) => {
                let _ = write!(o, "{:?}", char::from_u32(*c).unwrap_or('?'));
            }
            Value::List(l) => list(o, l.items(), "[", "]"),
            Value::Tuple(l) => list(o, l, "(", ")"),
            Value::Struct(r) if r.adt == AdtId::RANGE => {
                for (i, x) in r.fields[..2].iter().enumerate() {
                    if i > 0 {
                        o.push_str(if matches!(r.fields[2], Value::Bool(true)) { "..=" } else { ".." });
                    }
                    if !matches!(x, Value::Unit) {
                        self.debug_to(o, x, depth + 1);
                    }
                }
            }
            Value::Struct(r) => {
                let a = self.world.adt(r.adt);
                o.push_str(a.name.as_str());
                if a.variants[0].shape == dream_ast::VariantShape::Tuple { list(o, &r.fields, "(", ")") } else { record(o, &a.variants[0].names, &r.fields) }
            }
            Value::Enum(e) => {
                o.push_str(e.name.as_str());
                let a = self.world.adt(e.adt);
                let shape = a.variant(e.name).map(|i| &a.variants[i]);
                match (&e.fields, shape) {
                    (Some(f), Some(s)) if s.shape == dream_ast::VariantShape::Record => record(o, &s.names, f),
                    (Some(f), _) => list(o, f, "(", ")"),
                    _ => {}
                }
            }
            Value::Map(m) => {
                o.push('{');
                for (i, (k, v)) in m.entries.iter().flatten().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    self.debug_to(o, k, depth + 1);
                    o.push_str(": ");
                    self.debug_to(o, v, depth + 1);
                }
                o.push('}');
            }
            Value::Set(m) => {
                let items: Vec<Value> = m.entries.iter().flatten().map(|e| e.0.clone()).collect();
                list(o, &items, "{", "}");
            }
            v => {
                if !self.show(o, v) {
                    let _ = write!(o, "<{}>", v.describe());
                }
            }
        }
    }
    pub fn show(&self, o: &mut String, v: &Value) -> bool {
        match v {
            Value::Str(s) => o.push_str(s.as_str()),
            Value::Int(i) => {
                let _ = write!(o, "{}", i.wide());
            }
            Value::Char(c) => o.push(char::from_u32(*c).unwrap_or('\u{fffd}')),
            Value::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
            Value::Float(f) => {
                let _ = write!(o, "{f:?}");
            }
            Value::Token(t) => o.push_str(token_text(t)),
            Value::Tokens(t) => o.push_str(&self.tokens_text(t)),
            Value::Type(t) => o.push_str(&self.type_text(t)),
            Value::Field(f) => o.push_str(f.name.as_str()),
            Value::VariantInfo(f) => o.push_str(f.name.as_str()),
            Value::Attr(f) => o.push_str(f.name.as_str()),
            Value::Item(i) => o.push_str(i.name()),
            Value::Param(p) => o.push_str(token_text(&p.name)),
            Value::Module(m) => o.push_str(&self.world.module(*m).name),
            Value::Code(c) => o.push_str(&self.code_text(c)),
            _ => return false,
        }
        true
    }
    pub fn display(&mut self, o: &mut String, v: &Value) -> R<()> {
        if self.show(o, v) {
            return Ok(());
        }
        for name in [sym::FMT, Symbol::intern("debug")] {
            if let Some(m) = self.find_method(v, name)
                && self.world.module(crate::world::ModId(m.file)).name != "std.fmt"
            {
                let f = self.function(m);
                let mut args = vec![v.clone(), Value::str("")];
                self.call_value_back(&Value::Func(f), &mut args)?;
                if let Value::Str(s) = &args[1] {
                    o.push_str(s.as_str());
                }
                return Ok(());
            }
        }
        self.debug_to(o, v, 0);
        Ok(())
    }

    pub fn format(&mut self, o: &mut String, v: &Value, spec: &str) -> R<()> {
        if spec.is_empty() {
            return self.display(o, v);
        }
        let Some(s) = Spec::parse(spec) else { return self.trapped(format!("invalid format spec `{spec}`")) };
        let mut body = String::new();
        let mut number = false;
        match (v, s.kind) {
            (_, '?') => self.debug_to(&mut body, v, 0),
            (Value::Int(i), k) => {
                number = true;
                let raw = i.wide() & ((1i128 << i.ty.bits()) - 1);
                let _ = match k {
                    'x' => write!(body, "{}{raw:x}", if s.alternate { "0x" } else { "" }),
                    'X' => write!(body, "{}{raw:X}", if s.alternate { "0x" } else { "" }),
                    'b' => write!(body, "{}{raw:b}", if s.alternate { "0b" } else { "" }),
                    'o' => write!(body, "{}{raw:o}", if s.alternate { "0o" } else { "" }),
                    _ => write!(body, "{}{}", if s.plus && i.wide() >= 0 { "+" } else { "" }, i.wide()),
                };
            }
            (Value::Float(f), k) => {
                number = true;
                if s.plus && *f >= 0.0 {
                    body.push('+');
                }
                let _ = match (k, s.precision) {
                    ('e', Some(p)) => write!(body, "{f:.p$e}"),
                    ('e', None) => write!(body, "{f:e}"),
                    (_, Some(p)) => write!(body, "{f:.p$}"),
                    _ => write!(body, "{f:?}"),
                };
            }
            _ => {
                self.display(&mut body, v)?;
                if let Some(p) = s.precision {
                    body = body.chars().take(p).collect();
                }
            }
        }
        let n = body.chars().count();
        let pad = s.width.saturating_sub(n);
        if s.zero && number {
            let sign = body.len() - body.trim_start_matches(['-', '+']).len();
            o.push_str(&body[..sign]);
            o.extend(std::iter::repeat_n('0', pad));
            o.push_str(&body[sign..]);
            return Ok(());
        }
        let left = match (s.align, number) {
            ('<', _) | ('\0', false) => 0,
            ('^', _) => pad / 2,
            _ => pad,
        };
        o.extend(std::iter::repeat_n(s.fill, left));
        o.push_str(&body);
        o.extend(std::iter::repeat_n(s.fill, pad - left));
        Ok(())
    }
}

fn operator_method(op: BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::Rem => "rem",
        BinOp::BitAnd => "bit_and",
        BinOp::BitOr => "bit_or",
        BinOp::BitXor => "bit_xor",
        BinOp::Shl => "shl",
        BinOp::Shr => "shr",
        _ => return None,
    })
}

struct Spec {
    fill: char,
    align: char,
    plus: bool,
    alternate: bool,
    zero: bool,
    width: usize,
    precision: Option<usize>,
    kind: char,
}
impl Spec {
    fn parse(text: &str) -> Option<Spec> {
        let c: Vec<char> = text.chars().collect();
        let mut i = 0;
        let is_align = |c: Option<&char>| c.is_some_and(|c| matches!(c, '<' | '>' | '^'));
        let mut s = Spec { fill: ' ', align: '\0', plus: false, alternate: false, zero: false, width: 0, precision: None, kind: '\0' };
        if is_align(c.get(1)) {
            (s.fill, s.align, i) = (c[0], c[1], 2);
        } else if is_align(c.first()) {
            (s.align, i) = (c[0], 1);
        }
        let mut flag = |want: char| {
            let y = c.get(i) == Some(&want);
            i += y as usize;
            y
        };
        s.plus = flag('+');
        s.alternate = flag('#');
        s.zero = flag('0');
        let number = |i: &mut usize| {
            let mut n = 0usize;
            while let Some(d) = c.get(*i).and_then(|c| c.to_digit(10)) {
                n = (n * 10 + d as usize).min(10_000);
                *i += 1;
            }
            n
        };
        s.width = number(&mut i);
        if c.get(i) == Some(&'.') {
            i += 1;
            s.precision = Some(number(&mut i));
        }
        if let Some(k) = c.get(i) {
            s.kind = *k;
            i += 1;
        }
        (i == c.len() && "\0xXboe?".contains(s.kind)).then_some(s)
    }
}
