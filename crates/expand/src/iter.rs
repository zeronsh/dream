use crate::compile::Func;
use crate::eval::{Evaluator, R};
use crate::value::*;
use std::cell::RefCell;
use std::rc::Rc;

pub struct Generator {
    pub func: Rc<Func>,
    pub args: Vec<Value>,
    pub out: Vec<Value>,
    pub next: usize,
    pub limit: usize,
    pub done: bool,
}

type Shared = Rc<RefCell<IterState>>;

pub enum IterState {
    Empty,
    List(List, usize),
    Range { at: i128, end: Option<i128>, ty: IntTy, step: i128 },
    Chars(Str, usize, bool),
    Generator(Generator),
    Map(Shared, Value),
    Filter(Shared, Value),
    FilterMap(Shared, Value),
    FlatMap(Shared, Value, Option<Shared>),
    Take(Shared, usize),
    Skip(Shared, usize),
    TakeWhile(Shared, Value, bool),
    SkipWhile(Shared, Value, bool),
    StepBy(Shared, usize, bool),
    Enumerate(Shared, usize),
    Zip(Shared, Shared),
    Chain(Shared, Shared, bool),
    Peek(Shared, Option<Option<Value>>),
}

pub fn shared(s: IterState) -> Shared {
    Rc::new(RefCell::new(s))
}

impl Evaluator<'_> {
    pub fn iterate(&mut self, v: Value) -> R<Value> {
        let s = match v {
            Value::Iter(_) => return Ok(v),
            Value::List(l) => IterState::List(l, 0),
            Value::Struct(r) if r.adt == AdtId::RANGE => {
                let (Value::Int(lo), hi) = (&r.fields[0], &r.fields[1]) else {
                    if let (Value::Char(lo), Value::Char(hi)) = (&r.fields[0], &r.fields[1]) {
                        let last = *hi + matches!(r.fields[2], Value::Bool(true)) as u32;
                        return Ok(Value::Iter(shared(IterState::List(List::new((*lo..last).filter(|c| char::from_u32(*c).is_some()).map(Value::Char).collect()), 0))));
                    }
                    return self.trapped("only integer ranges with a start can be iterated");
                };
                let inclusive = matches!(r.fields[2], Value::Bool(true));
                let (end, ty) = match hi {
                    Value::Int(h) => (Some(h.wide() + inclusive as i128), if lo.ty == IntTy::Lit { h.ty } else { lo.ty }),
                    _ => (None, lo.ty),
                };
                IterState::Range { at: lo.wide(), end, ty, step: 1 }
            }
            Value::Map(m) => {
                self.burn(m.entries.len() * 8)?;
                let pairs = m.entries.iter().flatten().map(|(k, v)| Value::Tuple(Rc::new(vec![k.clone(), v.clone()]))).collect();
                IterState::List(List::new(pairs), 0)
            }
            Value::Set(m) => {
                self.burn(m.entries.len())?;
                IterState::List(List::new(m.entries.iter().flatten().map(|(k, _)| k.clone()).collect()), 0)
            }
            Value::Tokens(t) => IterState::List(List::new(t.items().iter().map(|t| Value::Token(Rc::new(*t))).collect()), 0),
            Value::Enum(e) if e.adt == AdtId::OPTION => IterState::List(List::new(e.fields.map(|f| f.to_vec()).unwrap_or_default()), 0),
            v => {
                let what = v.describe();
                return self.trapped(format!("{what} cannot be iterated"));
            }
        };
        Ok(Value::Iter(shared(s)))
    }
    pub fn iterator(&mut self, v: Value) -> R<Shared> {
        match self.iterate(v)? {
            Value::Iter(i) => Ok(i),
            _ => unreachable!(),
        }
    }
    pub fn advance(&mut self, i: &Shared) -> R<Option<Value>> {
        let mut s = i.replace(IterState::Empty);
        let r = self.step(&mut s);
        if !matches!(r, Ok(None)) {
            i.replace(s);
        }
        r
    }
    pub fn step(&mut self, s: &mut IterState) -> R<Option<Value>> {
        self.burn(2)?;
        Ok(match s {
            IterState::Empty => None,
            IterState::List(l, i) => {
                let v = l.items().get(*i).cloned();
                *i += 1;
                v
            }
            IterState::Range { at, end, ty, step } => {
                if end.is_some_and(|e| *at >= e) {
                    return Ok(None);
                }
                if !ty.holds(*at) {
                    return self.trapped("a range ran past the end of its type");
                }
                let v = Value::typed(*at, *ty);
                *at += *step;
                Some(v)
            }
            IterState::Chars(t, at, indices) => {
                let Some(c) = t.as_str()[*at..].chars().next() else { return Ok(None) };
                let i = *at;
                *at += c.len_utf8();
                Some(if *indices { Value::Tuple(Rc::new(vec![Value::usize(i), Value::Char(c as u32)])) } else { Value::Char(c as u32) })
            }
            IterState::Generator(g) => {
                while g.next >= g.out.len() && !g.done {
                    self.run_generator(g)?;
                }
                let v = g.out.get(g.next).cloned();
                g.next += 1;
                v
            }
            IterState::Map(i, f) => match self.advance(i)? {
                Some(v) => Some(self.call_value(f, vec![v])?),
                None => None,
            },
            IterState::Filter(i, f) => loop {
                let Some(v) = self.advance(i)? else { return Ok(None) };
                if self.test(f, &v)? {
                    return Ok(Some(v));
                }
            },
            IterState::FilterMap(i, f) => loop {
                let Some(v) = self.advance(i)? else { return Ok(None) };
                if let Value::Enum(Variant { fields: Some(p), .. }) = self.call_value(f, vec![v])? {
                    return Ok(Some(p[0].clone()));
                }
            },
            IterState::FlatMap(i, f, inner) => loop {
                if let Some(x) = inner
                    && let Some(v) = self.advance(x)?
                {
                    return Ok(Some(v));
                }
                let Some(v) = self.advance(i)? else { return Ok(None) };
                let v = self.call_value(f, vec![v])?;
                *inner = Some(self.iterator(v)?);
            },
            IterState::Take(i, n) => {
                if *n == 0 {
                    return Ok(None);
                }
                *n -= 1;
                self.advance(i)?
            }
            IterState::Skip(i, n) => {
                while *n > 0 {
                    *n -= 1;
                    if self.advance(i)?.is_none() {
                        return Ok(None);
                    }
                }
                self.advance(i)?
            }
            IterState::TakeWhile(i, f, done) => {
                if *done {
                    return Ok(None);
                }
                let Some(v) = self.advance(i)? else { return Ok(None) };
                if self.test(f, &v)? {
                    Some(v)
                } else {
                    *done = true;
                    None
                }
            }
            IterState::SkipWhile(i, f, started) => loop {
                let Some(v) = self.advance(i)? else { return Ok(None) };
                if *started || !self.test(f, &v)? {
                    *started = true;
                    return Ok(Some(v));
                }
            },
            IterState::StepBy(i, n, started) => {
                if *started {
                    for _ in 1..*n {
                        if self.advance(i)?.is_none() {
                            return Ok(None);
                        }
                    }
                }
                *started = true;
                self.advance(i)?
            }
            IterState::Enumerate(i, n) => {
                let Some(v) = self.advance(i)? else { return Ok(None) };
                *n += 1;
                Some(Value::Tuple(Rc::new(vec![Value::usize(*n - 1), v])))
            }
            IterState::Zip(a, b) => {
                let (Some(x), Some(y)) = (self.advance(a)?, self.advance(b)?) else { return Ok(None) };
                Some(Value::Tuple(Rc::new(vec![x, y])))
            }
            IterState::Chain(a, b, second) => {
                if !*second {
                    if let Some(v) = self.advance(a)? {
                        return Ok(Some(v));
                    }
                    *second = true;
                }
                self.advance(b)?
            }
            IterState::Peek(i, held) => match held.take() {
                Some(v) => v,
                None => self.advance(i)?,
            },
        })
    }
    pub fn test(&mut self, f: &Value, v: &Value) -> R<bool> {
        match self.call_value(f, vec![v.clone()])? {
            Value::Bool(b) => Ok(b),
            _ => self.trapped("this closure must return a bool"),
        }
    }
    pub fn collected(&mut self, i: &Shared) -> R<List> {
        let code = holds_code(i);
        Ok(List { code, ..List::new(self.drain(i)?) })
    }
    pub fn drain(&mut self, i: &Shared) -> R<Vec<Value>> {
        if let IterState::List(l, at) = &*i.borrow() {
            let left = &l.items()[(*at).min(l.len())..];
            self.burn(left.len() * 3)?;
            return Ok(left.to_vec());
        }
        let mut out = vec![];
        while let Some(v) = self.advance(i)? {
            self.charge(24)?;
            out.push(v);
        }
        Ok(out)
    }
}

fn holds_code(i: &Shared) -> bool {
    match &*i.borrow() {
        IterState::List(l, _) => l.code,
        IterState::Map(_, f) => match f {
            Value::Func(f) => f.makes_code,
            Value::Closure(c) => c.func.makes_code,
            _ => false,
        },
        IterState::Filter(i, _) | IterState::Take(i, _) | IterState::Skip(i, _) | IterState::TakeWhile(i, ..) | IterState::SkipWhile(i, ..) | IterState::StepBy(i, ..) | IterState::Peek(i, _) => holds_code(i),
        IterState::Chain(a, b, _) => holds_code(a) || holds_code(b),
        _ => false,
    }
}
