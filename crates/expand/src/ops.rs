use crate::compile::TyLite;
use crate::eval::{Evaluator, R};
use dream_base::written::{token_is, token_text};
use crate::value::*;
use crate::world::ItemRef;
use dream_ast::{BinOp, UnOp};
use dream_base::{Symbol, sym};
use std::cmp::Ordering;
use std::fmt::Write;
use std::rc::Rc;

fn differ(op: BinOp, a: i128, b: i128, r: i128) -> IntTys {
    let small = i8::MIN as i128..=i8::MAX as i128;
    let narrowest = IntTy::I8.bits() as i128;
    match op {
        BinOp::Shl | BinOp::WShl | BinOp::Shr | BinOp::WShr => {
            if a >= 0 && r <= *small.end() && (0..narrowest).contains(&b) {
                return IntTys::NONE;
            }
            IntTys::which(|t| {
                let by = b & (t.bits() as i128 - 1);
                let there = if matches!(op, BinOp::Shl | BinOp::WShl) { t.truncate(a << by) } else { a >> by };
                !t.holds(a) || matches!(op, BinOp::Shl | BinOp::Shr) && by != b || there != r
            })
        }
        BinOp::SAdd | BinOp::SSub => {
            let exact = if op == BinOp::SAdd { a + b } else { a - b };
            IntTys::which(|t| !t.holds(a) || !t.holds(b) || exact.clamp(t.min(), t.max()) != r)
        }
        _ => IntTys::too_small(a).and(IntTys::too_small(b)).and(IntTys::too_small(r)),
    }
}

impl Evaluator<'_> {
    pub fn unary(&mut self, op: UnOp, v: Value) -> R<Value> {
        Ok(match (op, v) {
            (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
            (UnOp::Neg, Value::Float(f)) => Value::Float(Float { v: -f.v, ..f }),
            (UnOp::Neg, Value::Int(i)) => {
                let r = -i.wide();
                if !i.ty.holds(r) {
                    return self.trapped(format!("-{} overflows {}", i.wide(), i.ty.name()));
                }
                if i.ty == IntTy::Lit { Value::open(r, i.differs_in) } else { Value::typed(r, i.ty) }
            }
            (UnOp::BitNot, Value::Int(i)) if i.ty == IntTy::Lit => Value::open(!i.wide(), i.differs_in.and(IntTys::which(|t| !t.signed() || !t.holds(i.wide())))),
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
        if let (Value::Float(x), Value::Float(y)) = (&a, &b) {
            return self.floats(op, *x, *y);
        }
        match op {
            BinOp::Eq => return Ok(Value::Bool(self.equal(&a, &b)?)),
            BinOp::Ne => return Ok(Value::Bool(!self.equal(&a, &b)?)),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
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
            (BinOp::BitAnd, Value::Bool(x), Value::Bool(y)) => Value::Bool(x & y),
            (BinOp::BitOr, Value::Bool(x), Value::Bool(y)) => Value::Bool(x | y),
            (BinOp::BitXor, Value::Bool(x), Value::Bool(y)) => Value::Bool(x ^ y),
            (BinOp::Add, Value::Code(mut x), b @ (Value::Code(_) | Value::Tokens(_) | Value::Token(_))) => {
                let y = self.to_code(&b)?;
                self.charge(24 + 24 * y.rc.len().min(FEW_PIECES))?;
                if !y.is_apart() {
                    self.burn(y.shape.tokens as usize)?;
                }
                if Rc::strong_count(&x.rc) > 1 {
                    self.burn(x.rc.len())?;
                }
                x.append(y);
                let x = self.within_limits(x)?;
                Value::Code(x)
            }
            (_, a, b) => {
                let plain = |v: &Value| matches!(v, Value::Int(_) | Value::Float(_) | Value::Bool(_) | Value::Char(_));
                if let Some(name) = operator_method(op)
                    && !(plain(&a) && plain(&b))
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

    fn floats(&mut self, op: BinOp, x: Float, y: Float) -> R<Value> {
        let ty = if x.ty == FloatTy::Lit { y.ty } else { x.ty };
        if x.ty != y.ty && x.ty != FloatTy::Lit && y.ty != FloatTy::Lit {
            return self.trapped(format!("`{}` needs two values of one type, found {} and {}", op.as_str(), x.ty.name(), y.ty.name()));
        }
        if x.differs_in(ty) || y.differs_in(ty) {
            return self.computed_otherwise(FloatTy::Lit.name(), ty.name());
        }
        let (a, b) = (Float::new(x.v, ty).v, Float::new(y.v, ty).v);
        if ty == FloatTy::Lit
            && let Some(of) = match op {
                BinOp::Add => Some((|a, b| a + b) as fn(f64, f64) -> f64),
                BinOp::Sub => Some((|a, b| a - b) as fn(f64, f64) -> f64),
                BinOp::Mul => Some((|a, b| a * b) as fn(f64, f64) -> f64),
                BinOp::Div => Some((|a, b| a / b) as fn(f64, f64) -> f64),
                BinOp::Rem => Some((|a, b| a % b) as fn(f64, f64) -> f64),
                _ => None,
            }
        {
            let wide = of(a, b);
            let differs = |t: FloatTy| x.differs_in(t) || y.differs_in(t) || !wide.is_nan() && t.nearest(wide).to_bits() != t.nearest(of(t.nearest(a), t.nearest(b))).to_bits();
            return Ok(Value::Float(Float { v: wide, ty, differs_in_f32: differs(FloatTy::F32), differs_in_f16: differs(FloatTy::F16) }));
        }
        Ok(match op {
            BinOp::Eq => Value::Bool(a == b),
            BinOp::Ne => Value::Bool(a != b),
            BinOp::Lt => Value::Bool(a < b),
            BinOp::Le => Value::Bool(a <= b),
            BinOp::Gt => Value::Bool(a > b),
            BinOp::Ge => Value::Bool(a >= b),
            BinOp::Add => Value::float(a + b, ty),
            BinOp::Sub => Value::float(a - b, ty),
            BinOp::Mul => Value::float(a * b, ty),
            BinOp::Div => Value::float(a / b, ty),
            BinOp::Rem => Value::float(a % b, ty),
            _ => return self.trapped(format!("`{}` does not apply to {}", op.as_str(), ty.name())),
        })
    }

    fn integers(&mut self, op: BinOp, x: Int, y: Int) -> R<Value> {
        let ty = if x.ty == IntTy::Lit { y.ty } else { x.ty };
        let shift = matches!(op, BinOp::Shl | BinOp::Shr | BinOp::WShl | BinOp::WShr);
        let ty = if shift { x.ty } else { ty };
        if !shift && x.ty != y.ty && x.ty != IntTy::Lit && y.ty != IntTy::Lit {
            return self.trapped(format!("`{}` needs two values of one type, found {} and {}", op.as_str(), x.ty.name(), y.ty.name()));
        }
        for one in [x, y] {
            if one.ty == IntTy::Lit && one.differs_in.has(ty) {
                return self.computed_otherwise(one.ty.name(), ty.name());
            }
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
            BinOp::Mul => match a.checked_mul(b) {
                Some(r) => r,
                None => return self.trapped(format!("{a} * {b} overflows {}", ty.name())),
            },
            BinOp::Div | BinOp::Rem => {
                if b == 0 {
                    return self.trapped("division by zero");
                }
                if b == -1 && a == ty.min() && ty.signed() {
                    return self.trapped(format!("{a} {} {b} overflows {}", op.as_str(), ty.name()));
                }
                if op == BinOp::Div { a / b } else { a % b }
            }
            BinOp::WAdd => ty.truncate(a + b),
            BinOp::WSub => ty.truncate(a - b),
            BinOp::WMul => ty.truncate(a.wrapping_mul(b)),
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
        Ok(if ty == IntTy::Lit { Value::open(r, if shift { x.differs_in } else { x.differs_in.and(y.differs_in) }.and(differ(op, a, b, r))) } else { Value::typed(r, ty) })
    }
    fn computed_otherwise<T>(&mut self, before: &str, now: &str) -> R<T> {
        self.trapped(format!("this number was computed as {before}, and only then was it known to be {now}, which gives another number: write the type where its variable begins, `var x: {now} = ..`"))
    }

    pub fn cast(&mut self, v: Value, t: &TyLite) -> R<Value> {
        Ok(match (v, t) {
            (Value::Int(i), TyLite::Int(to)) => Value::typed(to.truncate(i.wide()), *to),
            (Value::Int(i), TyLite::Float(to)) => Value::float(if *to == FloatTy::F32 { i.wide() as f32 as f64 } else { i.wide() as f64 }, *to),
            (Value::Float(f), TyLite::Int(to)) => Value::typed(if f.v.is_nan() { 0 } else { (f.v as i128).clamp(to.min(), to.max()) }, *to),
            (Value::Float(f), TyLite::Float(to)) => Value::float(f.v, *to),
            (Value::Char(c), TyLite::Int(to)) => Value::typed(to.truncate(c as i128), *to),
            (Value::Bool(b), TyLite::Int(to)) => Value::typed(b as i128, *to),
            (Value::Int(i), TyLite::Any) if i.wide() >= 0 && char::from_u32(i.wide() as u32).is_some() => Value::Char(i.wide() as u32),
            (Value::Enum(e), TyLite::Int(to)) if e.fields.is_none() && let Some(place) = self.world.adt(e.adt).variant(e.name) => Value::typed(place as i128, *to),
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
                if i.differs_in.has(*to) {
                    return self.computed_otherwise(i.ty.name(), to.name());
                }
                Value::typed(i.wide(), *to)
            }
            (Value::Int(i), TyLite::Float(to)) if i.ty == IntTy::Lit => Value::float(i.wide() as f64, *to),
            (Value::Float(f), TyLite::Float(to)) if f.ty == FloatTy::Lit && f.differs_in(*to) => return self.computed_otherwise(f.ty.name(), to.name()),
            (Value::Float(f), TyLite::Float(to)) if f.ty == FloatTy::Lit => Value::float(f.v, *to),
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

    fn own(&self, v: &Value, derived: Symbol, method: Symbol) -> Option<ItemRef> {
        let adt = match v {
            Value::Struct(r) => r.adt,
            Value::Enum(e) => e.adt,
            _ => return None,
        };
        if adt.0 <= AdtId::PASSING.0 || self.world.derives(adt, derived) { None } else { self.find_method(v, method) }
    }
    pub fn all_equal(&mut self, x: &[Value], y: &[Value]) -> R<bool> {
        if x.len() != y.len() {
            return Ok(false);
        }
        for (p, q) in x.iter().zip(y) {
            if !self.equal(p, q)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub fn equal(&mut self, a: &Value, b: &Value) -> R<bool> {
        if !Self::is_builtin(a)
            && let Some(m) = self.own(a, sym::EQ, sym::EQ_FN)
        {
            let f = self.function(m);
            return Ok(matches!(self.call(&f, vec![a.clone(), b.clone()])?, Value::Bool(true)));
        }
        self.burn(1 + if let Value::Str(s) = a { s.len() / 32 } else { 0 })?;
        Ok(match (a, b) {
            (Value::Int(x), Value::Int(y)) => x.wide() == y.wide(),
            (Value::Str(x), Value::Str(y)) => x.as_str() == y.as_str(),
            (Value::Char(x), Value::Char(y)) => x == y,
            (Value::Bool(x), Value::Bool(y)) => x == y,
            (Value::Float(_), Value::Float(_)) => matches!(self.binary(BinOp::Eq, a.clone(), b.clone())?, Value::Bool(true)),
            (Value::Unit, Value::Unit) => true,
            (Value::List(x), Value::List(y)) => self.all_equal(x.items(), y.items())?,
            (Value::Tuple(x), Value::Tuple(y)) => self.all_equal(x, y)?,
            (Value::Struct(x), Value::Struct(y)) => x.adt == y.adt && self.all_equal(&x.fields, &y.fields)?,
            (Value::Enum(x), Value::Enum(y)) => {
                x.name == y.name
                    && match (&x.fields, &y.fields) {
                        (Some(p), Some(q)) => self.all_equal(p, q)?,
                        (None, None) => true,
                        _ => false,
                    }
            }
            (Value::Map(x), Value::Map(y)) => {
                if x.live != y.live {
                    return Ok(false);
                }
                for (k, i) in &x.index {
                    let mine = x.entries[*i as usize].as_ref().unwrap();
                    match y.get(k) {
                        Some(theirs) if self.equal(theirs, &mine.1)? => {}
                        _ => return Ok(false),
                    }
                }
                true
            }
            (Value::Set(x), Value::Set(y)) => x.live == y.live && x.index.keys().all(|k| y.index.contains_key(k)),
            (Value::Span(x), Value::Span(y)) => x == y,
            (Value::Token(x), Value::Token(y)) => x.kind == y.kind && token_text(x) == token_text(y),
            (Value::Token(x), Value::Str(y)) | (Value::Str(y), Value::Token(x)) => token_is(x, y.as_str()),
            (Value::Type(x), Value::Type(y)) => self.type_text(x) == self.type_text(y),
            (Value::Type(x), Value::Str(y)) | (Value::Str(y), Value::Type(x)) => self.type_text(x) == y.as_str(),
            _ => false,
        })
    }
    pub fn without_repeats(&mut self, v: Vec<Value>) -> R<Vec<Value>> {
        let mut kept: Vec<Value> = Vec::with_capacity(v.len());
        for x in v {
            if match kept.last() {
                Some(last) => !self.equal(&x, last)?,
                None => true,
            } {
                kept.push(x);
            }
        }
        Ok(kept)
    }
    pub fn compare(&mut self, a: &Value, b: &Value) -> R<Ordering> {
        let lists = |s: &mut Self, x: &[Value], y: &[Value]| {
            for (p, q) in x.iter().zip(y) {
                s.burn(1)?;
                match s.compare(p, q)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            Ok(x.len().cmp(&y.len()))
        };
        if !Self::is_builtin(a)
            && let Some(m) = self.own(a, sym::ORD, sym::CMP)
        {
            let f = self.function(m);
            return Ok(match self.call(&f, vec![a.clone(), b.clone()])? {
                Value::Enum(e) if e.name == sym::LESS => Ordering::Less,
                Value::Enum(e) if e.name == sym::GREATER => Ordering::Greater,
                _ => Ordering::Equal,
            });
        }
        Ok(match (a, b) {
            (Value::Int(x), Value::Int(y)) => x.wide().cmp(&y.wide()),
            (Value::Char(x), Value::Char(y)) => x.cmp(y),
            (Value::Str(x), Value::Str(y)) => {
                self.burn(x.len().min(y.len()) / 32)?;
                x.as_str().cmp(y.as_str())
            }
            (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
            (Value::Float(x), Value::Float(y)) => x.v.partial_cmp(&y.v).unwrap_or_else(|| x.v.is_nan().cmp(&y.v.is_nan())),
            (Value::Unit, Value::Unit) => Ordering::Equal,
            (Value::List(x), Value::List(y)) => lists(self, x.items(), y.items())?,
            (Value::Tuple(x), Value::Tuple(y)) => lists(self, x, y)?,
            (Value::Struct(x), Value::Struct(y)) if x.adt == y.adt => {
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

    pub fn debug(&mut self, v: &Value) -> String {
        let mut s = String::new();
        let known = self.trap.take();
        if self.debug_to(&mut s, v, 0).is_err() {
            s.push_str("..");
        }
        self.trap = known;
        if s.len() > 400 {
            let cut = (0..=400).rev().find(|i| s.is_char_boundary(*i)).unwrap();
            s.truncate(cut);
            s.push_str("...");
        }
        s
    }
    fn debug_list(&mut self, o: &mut String, vs: &[Value], around: [&str; 2], depth: u32) -> R<()> {
        o.push_str(around[0]);
        for (i, x) in vs.iter().enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            self.debug_to(o, x, depth + 1)?;
        }
        o.push_str(around[1]);
        Ok(())
    }
    fn debug_record(&mut self, o: &mut String, names: &[Symbol], vs: &[Value], depth: u32) -> R<()> {
        for (i, (n, x)) in names.iter().zip(vs).enumerate() {
            o.push_str(if i > 0 { ", " } else { " { " });
            let _ = write!(o, "{n}: ");
            self.debug_to(o, x, depth + 1)?;
        }
        o.push_str(if names.is_empty() { "" } else { " }" });
        Ok(())
    }
    fn written_by(&mut self, o: &mut String, v: &Value, m: ItemRef) -> R<()> {
        let f = self.function(m);
        let mut args = vec![v.clone(), Value::str("")];
        self.call_value_back(&Value::Func(f), &mut args)?;
        if let Value::Str(s) = &args[1] {
            o.push_str(s.as_str());
        }
        Ok(())
    }
    pub fn debug_to(&mut self, o: &mut String, v: &Value, depth: u32) -> R<()> {
        if depth > 64 || o.len() as i64 > self.memory.max(400) {
            o.push_str("...");
            return Ok(());
        }
        if !Self::is_builtin(v)
            && let Some(m) = self.own(v, Symbol::intern("Debug"), sym::DEBUG_FN)
        {
            return self.written_by(o, v, m);
        }
        let world = self.world;
        match v {
            Value::Unit => o.push_str("()"),
            Value::Str(s) => {
                o.push('"');
                s.as_str().chars().for_each(|c| escaped(o, c, '"'));
                o.push('"');
            }
            Value::Char(c) => {
                o.push('\'');
                escaped(o, char::from_u32(*c).unwrap_or('?'), '\'');
                o.push('\'');
            }
            Value::List(l) => self.debug_list(o, l.items(), ["[", "]"], depth)?,
            Value::Tuple(l) => self.debug_list(o, l, ["(", if l.len() == 1 { ",)" } else { ")" }], depth)?,
            Value::Struct(r) if r.adt == AdtId::RANGE => {
                for (i, x) in r.fields[..2].iter().enumerate() {
                    if i > 0 {
                        o.push_str(if matches!(r.fields[2], Value::Bool(true)) { "..=" } else { ".." });
                    }
                    if !matches!(x, Value::Unit) {
                        self.debug_to(o, x, depth + 1)?;
                    }
                }
            }
            Value::Struct(r) => {
                let a = world.adt(r.adt);
                o.push_str(a.name.as_str());
                if a.variants[0].shape == dream_ast::VariantShape::Tuple { self.debug_list(o, &r.fields, ["(", ")"], depth)? } else { self.debug_record(o, &a.variants[0].names, &r.fields, depth)? }
            }
            Value::Enum(e) => {
                o.push_str(e.name.as_str());
                let a = world.adt(e.adt);
                let shape = a.variant(e.name).map(|i| &a.variants[i]);
                match (&e.fields, shape) {
                    (Some(f), Some(s)) if s.shape == dream_ast::VariantShape::Record => self.debug_record(o, &s.names, f, depth)?,
                    (Some(f), _) => self.debug_list(o, f, ["(", ")"], depth)?,
                    _ => {}
                }
            }
            Value::Map(m) => {
                o.push('{');
                for (i, (k, v)) in m.entries.iter().flatten().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    self.debug_to(o, k, depth + 1)?;
                    o.push_str(": ");
                    self.debug_to(o, v, depth + 1)?;
                }
                o.push('}');
            }
            Value::Set(m) => {
                let items: Vec<Value> = m.entries.iter().flatten().map(|e| e.0.clone()).collect();
                self.debug_list(o, &items, ["{", "}"], depth)?;
            }
            Value::Float(f) => o.push_str(&f.text(true)),
            v => {
                if !self.show(o, v) {
                    let _ = write!(o, "<{}>", v.describe());
                }
            }
        }
        Ok(())
    }
    pub fn show(&self, o: &mut String, v: &Value) -> bool {
        match v {
            Value::Str(s) => o.push_str(s.as_str()),
            Value::Int(i) => {
                let _ = write!(o, "{}", i.wide());
            }
            Value::Char(c) => o.push(char::from_u32(*c).unwrap_or('\u{fffd}')),
            Value::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
            Value::Float(f) => o.push_str(&f.text(false)),
            Value::Token(t) => o.push_str(token_text(t)),
            Value::Tokens(t) => o.push_str(&self.tokens_text(t)),
            Value::Type(t) => o.push_str(&self.type_text(t)),
            Value::Field(f) => o.push_str(f.name.as_str()),
            Value::VariantInfo(f) => o.push_str(f.name.as_str()),
            Value::Attr(f) => o.push_str(f.name.as_str()),
            Value::Item(i) => o.push_str(i.name()),
            Value::Param(p) => o.push_str(token_text(&p.name)),
            Value::Module(m) => o.push_str(&self.world.named(*m)),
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
                return self.written_by(o, v, m);
            }
        }
        self.debug_to(o, v, 0)
    }

    pub fn format(&mut self, o: &mut String, v: &Value, spec: &str) -> R<()> {
        if spec.is_empty() {
            return self.display(o, v);
        }
        let Some(s) = Spec::parse(spec) else { return self.trapped(format!("invalid format spec `{spec}`")) };
        let mut body = String::new();
        let mut number = false;
        match (v, s.kind) {
            (_, '?') => {
                number = matches!(v, Value::Int(_) | Value::Float(_));
                self.debug_to(&mut body, v, 0)?;
            }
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
                if s.plus && !f.v.is_nan() && f.v.is_sign_positive() {
                    body.push('+');
                }
                let _ = match (k, s.precision) {
                    _ if !f.v.is_finite() => write!(body, "{}", f.text(false)),
                    ('e', Some(p)) => write!(body, "{:.p$e}", f.v),
                    ('e', None) => write!(body, "{}", f.scientific()),
                    (_, Some(p)) => write!(body, "{:.p$}", f.v),
                    _ => write!(body, "{}", f.text(false)),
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
            let unsigned = body.trim_start_matches(['-', '+']);
            let prefix = if s.alternate && matches!(s.kind, 'x' | 'X' | 'b' | 'o') { 2 } else { 0 };
            let sign = body.len() - unsigned.len() + prefix;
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

fn escaped(o: &mut String, c: char, delimiter: char) {
    let invisible = |c: u32| {
        matches!(c, 0x7f..=0x9f | 0xad | 0x61c | 0x115f | 0x1160 | 0x180e | 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0x3164 | 0xe000..=0xf8ff | 0xfe00..=0xfe0f | 0xfeff | 0xfff0..=0xfffb | 0xe0000..)
    };
    match c {
        '\n' => o.push_str("\\n"),
        '\r' => o.push_str("\\r"),
        '\t' => o.push_str("\\t"),
        '\0' => o.push_str("\\0"),
        '\\' => o.push_str("\\\\"),
        c if c == delimiter => o.extend(['\\', c]),
        c if c < ' ' || invisible(c as u32) => {
            let _ = write!(o, "\\u{{{:x}}}", c as u32);
        }
        c => o.push(c),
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
