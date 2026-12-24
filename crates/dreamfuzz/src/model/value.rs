use super::tree::{Body, Lambda, Program, Shape, Ty};
use std::cmp::Ordering;
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone)]
pub enum Value {
    Unit,
    Int(i128),
    Bool(bool),
    Char(u32),
    Float(f64),
    Str(Rc<str>),
    Tuple(Vec<Value>),
    List(Vec<Value>),
    Variant(usize, Vec<Value>),
    Map(Vec<(Value, Value)>),
    Lambda(usize, Rc<Lambda>),
}

pub const NONE: usize = 0;
pub const SOME: usize = 1;
pub const OK: usize = 0;
pub const ERR: usize = 1;

impl Value {
    pub fn some(v: Value) -> Value {
        Value::Variant(SOME, vec![v])
    }
    pub fn none() -> Value {
        Value::Variant(NONE, vec![])
    }
    pub fn option(v: Option<Value>) -> Value {
        v.map_or(Value::none(), Value::some)
    }
    pub fn text(s: impl AsRef<str>) -> Value {
        Value::Str(s.as_ref().into())
    }
    pub fn int(&self) -> i128 {
        if let Value::Int(x) = self { *x } else { panic!("the generator promised an integer") }
    }
    pub fn bool(&self) -> bool {
        if let Value::Bool(x) = self { *x } else { panic!("the generator promised a bool") }
    }
    pub fn float(&self) -> f64 {
        if let Value::Float(x) = self { *x } else { panic!("the generator promised a float") }
    }
    pub fn str(&self) -> &str {
        if let Value::Str(x) = self { x } else { panic!("the generator promised a string") }
    }
    pub fn parts(&self) -> usize {
        match self {
            Value::Str(x) => x.len() / 16,
            Value::Tuple(x) | Value::List(x) | Value::Variant(_, x) => x.iter().map(|v| 1 + v.parts()).sum(),
            Value::Map(x) => x.iter().map(|(k, v)| 2 + k.parts() + v.parts()).sum(),
            _ => 0,
        }
    }
    pub fn items(&self) -> &[Value] {
        match self {
            Value::List(x) | Value::Tuple(x) | Value::Variant(_, x) => x,
            _ => panic!("the generator promised a value with parts"),
        }
    }
    pub fn items_mut(&mut self) -> &mut Vec<Value> {
        match self {
            Value::List(x) | Value::Tuple(x) | Value::Variant(_, x) => x,
            _ => panic!("the generator promised a value with parts"),
        }
    }
    pub fn map_mut(&mut self) -> &mut Vec<(Value, Value)> {
        if let Value::Map(m) = self { m } else { panic!("the generator promised a map") }
    }
    pub fn size(&self) -> usize {
        match self {
            Value::Str(s) => 1 + s.len() / 8,
            Value::Tuple(x) | Value::List(x) | Value::Variant(_, x) => 1 + x.iter().map(Value::size).sum::<usize>(),
            Value::Map(m) => 1 + m.iter().map(|(k, v)| k.size() + v.size()).sum::<usize>(),
            _ => 1,
        }
    }
    pub fn compare(&self, other: &Value) -> Ordering {
        let all = |a: &[Value], b: &[Value]| a.iter().zip(b).map(|(x, y)| x.compare(y)).find(|o| o.is_ne()).unwrap_or(a.len().cmp(&b.len()));
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a.cmp(b),
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Char(a), Value::Char(b)) => a.cmp(b),
            (Value::Str(a), Value::Str(b)) => a.as_bytes().cmp(b.as_bytes()),
            (Value::Tuple(a), Value::Tuple(b)) | (Value::List(a), Value::List(b)) => all(a, b),
            (Value::Variant(i, a), Value::Variant(j, b)) => i.cmp(j).then_with(|| all(a, b)),
            (Value::Unit, Value::Unit) => Ordering::Equal,
            _ => panic!("the generator compared values which have no order"),
        }
    }
    pub fn same(&self, other: &Value) -> bool {
        self.compare(other).is_eq()
    }
}

fn is_invisible(c: char) -> bool {
    matches!(
        c as u32,
        0x7f..=0x9f | 0xad | 0x61c | 0x115f | 0x1160 | 0x180e | 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0x3164 | 0xe000..=0xf8ff | 0xfe00..=0xfe0f | 0xfeff | 0xfff0..=0xfffb | 0xe0000..
    )
}

fn escaped(out: &mut String, c: char, delimiter: char) {
    match c {
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        '\0' => out.push_str("\\0"),
        '\\' => out.push_str("\\\\"),
        _ if c == delimiter => {
            out.push('\\');
            out.push(c);
        }
        _ if c < ' ' || is_invisible(c) => {
            let _ = write!(out, "\\u{{{:x}}}", c as u32);
        }
        _ => out.push(c),
    }
}

pub fn display(v: &Value) -> String {
    match v {
        Value::Int(x) => x.to_string(),
        Value::Bool(x) => x.to_string(),
        Value::Char(c) => char::from_u32(*c).expect("the generator makes valid characters").to_string(),
        Value::Str(s) => s.to_string(),
        _ => panic!("the generator displayed a value without Display"),
    }
}

pub fn type_name(t: usize) -> String {
    format!("T{t}")
}
pub fn variant_name(t: usize, v: usize) -> String {
    format!("V{t}x{v}")
}
pub fn field_name(f: usize) -> String {
    format!("f{f}")
}

pub fn debug(p: &Program, v: &Value, ty: &Ty, out: &mut String) {
    let list = |items: &[Value], tys: &mut dyn FnMut(usize) -> Ty, out: &mut String| {
        for (i, v) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            debug(p, v, &tys(i), out);
        }
    };
    let record = |name: String, items: &[Value], tys: &[Ty], out: &mut String| {
        out.push_str(&name);
        if items.is_empty() {
            return;
        }
        for (i, (v, t)) in items.iter().zip(tys).enumerate() {
            out.push_str(if i == 0 { " { " } else { ", " });
            out.push_str(&field_name(i));
            out.push_str(": ");
            debug(p, v, t, out);
        }
        out.push_str(" }");
    };
    match (v, ty) {
        (Value::Unit, _) => out.push_str("()"),
        (Value::Str(s), _) => {
            out.push('"');
            s.chars().for_each(|c| escaped(out, c, '"'));
            out.push('"');
        }
        (Value::Char(c), _) => {
            out.push('\'');
            escaped(out, char::from_u32(*c).expect("the generator makes valid characters"), '\'');
            out.push('\'');
        }
        (Value::Tuple(items), Ty::Tuple(tys)) => {
            out.push('(');
            list(items, &mut |i| tys[i].clone(), out);
            if tys.len() == 1 {
                out.push(',');
            }
            out.push(')');
        }
        (Value::List(items), Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _)) => {
            out.push('[');
            list(items, &mut |_| (**t).clone(), out);
            out.push(']');
        }
        (Value::Variant(n, items), Ty::Option(t)) => {
            if *n == NONE {
                return out.push_str("None");
            }
            out.push_str("Some(");
            debug(p, &items[0], t, out);
            out.push(')');
        }
        (Value::Variant(n, items), Ty::Result(t, e)) => {
            out.push_str(if *n == OK { "Ok(" } else { "Err(" });
            debug(p, &items[0], if *n == OK { t } else { e }, out);
            out.push(')');
        }
        (Value::Tuple(items), Ty::Named(id, args)) => {
            let Body::Struct(fields) = &p.types[*id].body else { panic!("a struct value of an enum type") };
            let tys: Vec<Ty> = fields.iter().map(|f| f.ty.substitute(args)).collect();
            record(type_name(*id), items, &tys, out);
        }
        (Value::Variant(n, items), Ty::Named(id, args)) => {
            let Body::Enum(variants) = &p.types[*id].body else { panic!("an enum value of a struct type") };
            let variant = &variants[*n];
            let tys: Vec<Ty> = variant.fields.iter().map(|t| t.substitute(args)).collect();
            if variant.shape == Shape::Tuple {
                out.push_str(&variant_name(*id, *n));
                out.push('(');
                list(items, &mut |i| tys[i].clone(), out);
                out.push(')');
            } else {
                record(variant_name(*id, *n), items, &tys, out);
            }
        }
        _ => out.push_str(&display(v)),
    }
}
