use super::tree::*;
use super::value::{self, ERR, OK, SOME, Value};
use crate::behaviour::{Behaviour, End};
use crate::helpers::helper;
use dream_ir::TrapCode;
use std::rc::Rc;

pub enum Ctl {
    Trap(TrapCode),
    Fail(Value),
    Return(Value),
    Break(Option<usize>),
    Give(Option<usize>, Value),
    Continue(Option<usize>),
    Done(usize),
    Stopped,
    TooLong,
}
pub type Res<T> = Result<T, Ctl>;

const LARGEST_VALUE: usize = 4000;
const MOST_OUTPUT: usize = 60_000;
const PARTS_FOR_A_STEP: usize = 16;
const DEEPEST: usize = 60;

pub struct Outcome {
    pub behaviour: Option<Behaviour>,
    pub trapped: Option<usize>,
}

struct Ready<'c> {
    source: ReadySource,
    adapters: Vec<(&'c Adapter, Given<'c>)>,
}
enum ReadySource {
    Range(i128, i128, bool),
    Items(Vec<Value>),
    Generator(usize, Vec<Value>),
}
enum Given<'c> {
    Nothing,
    Value(Value),
    Chain(Ready<'c>),
}

#[derive(Clone)]
enum Hop {
    Part(usize),
    Range(usize, usize),
}
#[derive(Clone)]
struct Place {
    frame: usize,
    local: usize,
    hops: Vec<Hop>,
}

#[derive(Clone, Default)]
struct Bound {
    args: Vec<Ty>,
    this: Option<Ty>,
}

struct Provided {
    service: usize,
    handler: usize,
    state: Value,
    horizon: usize,
}

pub struct Eval<'p> {
    p: &'p Program,
    frames: Vec<Vec<Value>>,
    bound: Vec<Bound>,
    frame: usize,
    handlers: Vec<Provided>,
    horizon: usize,
    stopped: Option<Ctl>,
    tokens: usize,
    consts: Vec<Value>,
    trapped: Option<usize>,
    unclear: bool,
    pub out: String,
    pub err: String,
    pub fuel: usize,
}

type Yield<'y, 'p> = &'y mut dyn FnMut(&mut Eval<'p>, Value) -> Res<()>;

fn trap<T>(code: TrapCode) -> Res<T> {
    Err(Ctl::Trap(code))
}

pub fn int_of(ty: &Ty) -> IntTy {
    if let Ty::Int(t) = ty { *t } else { panic!("the generator promised an integer type") }
}

pub fn arithmetic(op: BinOp, t: IntTy, a: i128, b: i128) -> Result<i128, TrapCode> {
    let checked = |x: i128| if t.holds(x) { Ok(x) } else { Err(TrapCode::Overflow) };
    let shift = |masked: bool| {
        let bits = t.bits() as i128;
        if masked { Ok((b & (bits - 1)) as u32) } else if (0..bits).contains(&b) { Ok(b as u32) } else { Err(TrapCode::Shift) }
    };
    match op {
        BinOp::Add => checked(a + b),
        BinOp::Sub => checked(a - b),
        BinOp::Mul => a.checked_mul(b).map_or(Err(TrapCode::Overflow), checked),
        BinOp::Div | BinOp::Rem if b == 0 => Err(TrapCode::DivZero),
        BinOp::Div => checked(a / b),
        BinOp::Rem if t.signed() && a == t.min() && b == -1 => Err(TrapCode::Overflow),
        BinOp::Rem => Ok(a % b),
        BinOp::And => Ok(a & b),
        BinOp::Or => Ok(a | b),
        BinOp::Xor => Ok(a ^ b),
        BinOp::Shl | BinOp::MaskShl => Ok(t.wrap(a << shift(op == BinOp::MaskShl)?)),
        BinOp::Shr | BinOp::MaskShr => Ok(a >> shift(op == BinOp::MaskShr)?),
        BinOp::WrapAdd => Ok(t.wrap(a + b)),
        BinOp::WrapSub => Ok(t.wrap(a - b)),
        BinOp::WrapMul => Ok(t.wrap(a.wrapping_mul(b))),
        BinOp::SatAdd => Ok((a + b).clamp(t.min(), t.max())),
        BinOp::SatSub => Ok((a - b).clamp(t.min(), t.max())),
        _ => panic!("not an arithmetic operator"),
    }
}

impl<'p> Eval<'p> {
    pub fn new(p: &'p Program, fuel: usize) -> Eval<'p> {
        Eval { p, frames: vec![], bound: vec![], frame: 0, handlers: vec![], horizon: 0, stopped: None, tokens: 0, consts: vec![], trapped: None, unclear: false, out: String::new(), err: String::new(), fuel }
    }

    pub fn constants(&mut self) -> Res<()> {
        for c in &self.p.consts[self.consts.len()..] {
            self.frames.push(vec![Value::Unit; c.locals]);
            self.bound.push(Bound::default());
            self.frame = self.frames.len() - 1;
            let v = self.expr(&c.value);
            self.frames.pop();
            self.bound.pop();
            self.consts.push(v?);
        }
        Ok(())
    }

    pub fn program(mut self) -> Outcome {
        let behaviour = self.behaviour();
        Outcome { behaviour, trapped: self.trapped }
    }

    fn behaviour(&mut self) -> Option<Behaviour> {
        if self.constants().is_err() {
            self.trapped = None;
            return None;
        }
        self.out.clear();
        let end = match self.invoke(self.p.main, Bound::default(), vec![], None) {
            Ok(_) => End::Exit(0),
            Err(Ctl::Trap(code)) => End::Trap(code),
            Err(Ctl::Fail(e)) => {
                let ty = Ty::Named(self.p.functions[self.p.main].effects.fails.expect("main fails with a declared error"), vec![]);
                self.err.push_str("error: ");
                value::debug(self.p, &e, &ty, &mut self.err);
                self.err.push('\n');
                End::Exit(1)
            }
            Err(Ctl::TooLong) => return None,
            Err(_) => panic!("control flow left the main function"),
        };
        if self.unclear {
            return None;
        }
        let (out, err) = (std::mem::take(&mut self.out), std::mem::take(&mut self.err));
        Some(Behaviour { stdout: out.into_bytes(), stderr: err.into_bytes(), end })
    }

    fn burn(&mut self) -> Res<()> {
        if self.fuel == 0 || self.out.len() > MOST_OUTPUT {
            return Err(Ctl::TooLong);
        }
        self.fuel -= 1;
        Ok(())
    }
    fn burn_for_parts(&mut self, parts: usize) -> Res<()> {
        self.fuel = self.fuel.checked_sub(parts / PARTS_FOR_A_STEP).ok_or(Ctl::TooLong)?;
        Ok(())
    }

    fn concrete(&self, ty: &Ty) -> Ty {
        let b = &self.bound[self.frame];
        ty.substitute(&b.args).with_this(b.this.as_ref())
    }

    fn local(&mut self, l: usize) -> &mut Value {
        &mut self.frames[self.frame][l]
    }

    fn function(&mut self, f: &'p Function, bound: Bound, args: Vec<Value>, sink: Option<Yield<'_, 'p>>) -> Res<(Value, Vec<Value>)> {
        self.burn()?;
        if self.frames.len() > DEEPEST {
            return Err(Ctl::TooLong);
        }
        let mut locals = vec![Value::Unit; f.locals];
        for (p, a) in f.params.iter().zip(args) {
            locals[p.local] = a;
        }
        let caller = self.frame;
        self.frames.push(locals);
        self.bound.push(bound);
        self.frame = self.frames.len() - 1;
        let mut nobody = |_: &mut Eval<'p>, _: Value| panic!("a function which is not a generator yields");
        let result = match f.requires.as_ref().map(|e| self.expr(e)) {
            Some(Ok(Value::Bool(false))) => trap(TrapCode::Panic),
            Some(Err(e)) => Err(e),
            _ => self.block(&f.body, sink.unwrap_or(&mut nobody)),
        };
        let locals = self.frames.pop().expect("the frame of this call");
        self.bound.pop();
        self.frame = caller;
        let written = f.params.iter().map(|p| locals[p.local].clone()).collect();
        match result {
            Ok(v) | Err(Ctl::Return(v)) => Ok((v, written)),
            Err(Ctl::Fail(e)) => Ok((Value::Variant(usize::MAX, vec![e]), written)),
            Err(e) => Err(e),
        }
    }

    fn invoke(&mut self, f: usize, bound: Bound, args: Vec<Value>, sink: Option<Yield<'_, 'p>>) -> Res<Value> {
        match self.function(&self.p.functions[f], bound, args, sink)?.0 {
            Value::Variant(usize::MAX, mut e) => Err(Ctl::Fail(e.remove(0))),
            v => Ok(v),
        }
    }

    fn lambda(&mut self, at: usize, l: &Lambda, args: Vec<Value>) -> Res<(Value, Vec<Value>)> {
        self.burn()?;
        let caller = std::mem::replace(&mut self.frame, at);
        for ((_, local, _), a) in l.params.iter().zip(args) {
            self.frames[at][*local] = a;
        }
        let mut nobody = |_: &mut Eval<'p>, _: Value| panic!("a closure yields");
        let result = self.block(unsafe { &*(&raw const l.body) }, &mut nobody);
        let written = l.params.iter().map(|p| self.frames[at][p.1].clone()).collect();
        self.frame = caller;
        match result {
            Ok(v) | Err(Ctl::Return(v)) => Ok((v, written)),
            Err(e) => Err(e),
        }
    }
    fn apply(&mut self, l: &Rc<Lambda>, args: Vec<Value>) -> Res<Value> {
        self.lambda(self.frame, l, args).map(|r| r.0)
    }

    fn block(&mut self, b: &Block, sink: Yield<'_, 'p>) -> Res<Value> {
        let handlers = self.handlers.len();
        let horizon = self.horizon;
        let mut defers: Vec<&Expr> = vec![];
        let mut borrowed: Vec<(usize, Place)> = vec![];
        let mut result = Ok(Value::Unit);
        for s in &b.stmts {
            let step = match s {
                Stmt::Defer(e) => {
                    defers.push(e);
                    Ok(())
                }
                Stmt::Provide { handler, fields, borrowed: place } => self.provide(*handler, fields, place.as_ref(), &mut borrowed),
                s => self.stmt(s, sink),
            };
            if let Err(e) = step {
                result = Err(e);
                break;
            }
        }
        if result.is_ok()
            && let Some(e) = &b.tail
        {
            result = self.expr(e);
        }
        let last = if matches!(result, Err(Ctl::Stopped)) { self.stopped.as_ref() } else { result.as_ref().err() };
        if !matches!(last, Some(Ctl::Trap(_) | Ctl::TooLong)) {
            for e in defers.into_iter().rev() {
                self.expr(e)?;
            }
        }
        while let Some((handler, place)) = borrowed.pop() {
            let last = self.handlers[handler].state.items_mut().pop().expect("the borrowed field is last");
            self.write(&place, last);
        }
        self.handlers.truncate(handlers);
        self.horizon = horizon;
        result
    }

    fn provide(&mut self, handler: usize, fields: &[Expr], place: Option<&Expr>, borrowed: &mut Vec<(usize, Place)>) -> Res<()> {
        let mut state = vec![];
        for f in fields {
            state.push(self.expr(f)?);
        }
        if let Some(e) = place {
            let place = self.place(e)?;
            state.push(self.read(&place));
            borrowed.push((self.handlers.len(), place));
        }
        self.handlers.push(Provided { service: self.p.handlers[handler].of, handler, state: Value::Tuple(state), horizon: self.horizon });
        self.horizon = self.handlers.len();
        Ok(())
    }

    fn plain_block(&mut self, b: &Block) -> Res<Value> {
        let mut nobody = |_: &mut Eval<'p>, _: Value| panic!("an expression yields");
        self.block(b, &mut nobody)
    }

    fn looped(result: Res<Value>, label: Option<usize>) -> Res<bool> {
        match result {
            Ok(_) => Ok(true),
            Err(Ctl::Break(None)) => Ok(false),
            Err(Ctl::Continue(None)) => Ok(true),
            Err(Ctl::Break(l)) if l == label => Ok(false),
            Err(Ctl::Continue(l)) if l == label => Ok(true),
            Err(e) => Err(e),
        }
    }

    fn located<T>(&mut self, at: usize, r: Res<T>) -> Res<T> {
        if let Err(Ctl::Trap(_)) = r {
            self.trapped.get_or_insert(at);
        }
        r
    }

    fn stmt(&mut self, s: &Stmt, sink: Yield<'_, 'p>) -> Res<()> {
        self.burn()?;
        let r = self.stmt_inside(s, sink);
        self.located(std::ptr::from_ref(s).addr(), r)
    }

    fn stmt_inside(&mut self, s: &Stmt, sink: Yield<'_, 'p>) -> Res<()> {
        match s {
            Stmt::Let { pat, init, otherwise, .. } => {
                let v = self.expr(init)?;
                if v.size() > LARGEST_VALUE {
                    return Err(Ctl::TooLong);
                }
                if !self.matches(pat, &v) {
                    let other = otherwise.as_ref().expect("a refutable `let` has an `else`");
                    self.block(other, sink)?;
                    panic!("the `else` of a `let` came back");
                }
            }
            Stmt::Assign { place, op, value } => {
                let (place, v) = match op {
                    None => {
                        let v = self.expr(value)?;
                        (self.place(place)?, v)
                    }
                    Some(op) => {
                        let place = self.place(place)?;
                        let v = self.expr(value)?;
                        let old = self.read(&place);
                        let v = self.binary(*op, &value_type(op, value, s), old, v)?;
                        (place, v)
                    }
                };
                if v.size() > LARGEST_VALUE {
                    return Err(Ctl::TooLong);
                }
                self.write(&place, v);
            }
            Stmt::Expr(e) => {
                self.expr(e)?;
            }
            Stmt::While { cond, body, label } => {
                while self.expr(cond)?.bool() {
                    self.burn()?;
                    let r = self.block(body, sink);
                    if !Self::looped(r, *label)? {
                        break;
                    }
                }
            }
            Stmt::Loop { body, label } => loop {
                self.burn()?;
                let r = self.block(body, sink);
                if !Self::looped(r, *label)? {
                    break;
                }
            },
            Stmt::For { pat, over, body, label } => self.for_loop(pat, over, body, *label, sink)?,
            Stmt::Return(e) => {
                let v = match e {
                    Some(e) => self.expr(e)?,
                    None => Value::Unit,
                };
                return Err(Ctl::Return(v));
            }
            Stmt::Break(l) => return Err(Ctl::Break(*l)),
            Stmt::Continue(l) => return Err(Ctl::Continue(*l)),
            Stmt::Give(l, e) => {
                let v = self.expr(e)?;
                return Err(Ctl::Give(*l, v));
            }
            Stmt::AssignParts(places, e) => {
                let v = self.expr(e)?;
                for (place, v) in places.iter().zip(v.items()) {
                    let place = self.place(place)?;
                    self.write(&place, v.clone());
                }
            }
            Stmt::Fail(e) => {
                let e = self.expr(e)?;
                return Err(Ctl::Fail(e));
            }
            Stmt::Yield(e) => {
                let v = self.expr(e)?;
                let home = self.frame;
                if let Err(e) = sink(self, v) {
                    self.frame = home;
                    self.stopped = Some(e);
                    return Err(Ctl::Stopped);
                }
            }
            Stmt::Assert(e) => {
                let holds = self.expr(e);
                self.unclear |= matches!(holds, Err(Ctl::Trap(_)));
                if !holds?.bool() {
                    return trap(TrapCode::Assert);
                }
            }
            Stmt::Print(pieces) => {
                let text = self.pieces(pieces)?;
                self.out.push_str(&text);
                self.out.push('\n');
            }
            Stmt::Scope(b) => {
                self.block(b, sink)?;
            }
            Stmt::ProvideMemory(_) | Stmt::Pause => {}
            Stmt::Defer(_) | Stmt::Provide { .. } => unreachable!("handled by the block"),
        }
        Ok(())
    }

    fn for_loop(&mut self, pat: &Pat, over: &Over, body: &Block, label: Option<usize>, sink: Yield<'_, 'p>) -> Res<()> {
        let mut each = |s: &mut Self, v: Value| -> Res<bool> {
            s.burn()?;
            assert!(s.matches(pat, &v), "the pattern of a `for` matches everything");
            let r = s.block(body, sink);
            Self::looped(r, label)
        };
        match over {
            Over::Range(a, b, inclusive) => {
                let a = self.expr(a)?.int();
                let b = self.expr(b)?.int();
                for x in a..b + *inclusive as i128 {
                    if !each(self, Value::Int(x))? {
                        break;
                    }
                }
            }
            Over::Elements(e) => {
                let v = self.expr(e)?;
                for x in v.items() {
                    if !each(self, x.clone())? {
                        break;
                    }
                }
            }
            Over::Exclusive(e) => {
                let place = self.place(e)?;
                let Pat::Bind(local) = pat else { panic!("exclusive elements are bound by name") };
                for i in 0..self.read(&place).items().len() {
                    let mut one = place.clone();
                    one.hops.push(Hop::Part(i));
                    let v = self.read(&one);
                    let more = each(self, v);
                    let v = self.local(*local).clone();
                    self.write(&one, v);
                    if !more? {
                        break;
                    }
                }
            }
            Over::Chain(c) | Over::Stepped(c) => {
                let home = self.frame;
                let token = self.token();
                let r = self.chain(c, &mut |s, v| {
                    let inner = std::mem::replace(&mut s.frame, home);
                    let more = each(s, v);
                    s.frame = inner;
                    if more? { Ok(()) } else { Err(Ctl::Done(token)) }
                });
                Self::until(r, token)?;
            }
        }
        Ok(())
    }

    fn token(&mut self) -> usize {
        self.tokens += 1;
        self.tokens
    }
    fn until(r: Res<()>, token: usize) -> Res<()> {
        match r {
            Err(Ctl::Done(t)) if t == token => Ok(()),
            r => r,
        }
    }

    fn place(&mut self, e: &Expr) -> Res<Place> {
        let r = self.place_inside(e);
        self.located(std::ptr::from_ref(e).addr(), r)
    }

    fn place_inside(&mut self, e: &Expr) -> Res<Place> {
        match &e.kind {
            Kind::Local(l) => Ok(Place { frame: self.frame, local: *l, hops: vec![] }),
            Kind::Field(base, i) => {
                let mut p = self.place(base)?;
                p.hops.push(Hop::Part(*i));
                Ok(p)
            }
            Kind::Index(base, i) => {
                let mut p = self.place(base)?;
                let i = self.expr(i)?.int();
                if i >= self.read(&p).items().len() as i128 {
                    return trap(TrapCode::Bounds);
                }
                p.hops.push(Hop::Part(i as usize));
                Ok(p)
            }
            Kind::Slice(base, a, b, inclusive) => {
                let mut p = self.place(base)?;
                let (a, b) = self.bounds(a, b, *inclusive, |s| s.read(&p).items().len())?;
                p.hops.push(Hop::Range(a, b));
                Ok(p)
            }
            _ => panic!("the generator made a place out of a value {}", crate::model::print::one(self.p, e)),
        }
    }

    fn bounds(&mut self, a: &Option<Box<Expr>>, b: &Option<Box<Expr>>, inclusive: bool, len: impl Fn(&Self) -> usize) -> Res<(usize, usize)> {
        let a = match a {
            Some(a) => self.expr(a)?.int(),
            None => 0,
        };
        let b = match b {
            Some(b) => Some(self.expr(b)?.int()),
            None => None,
        };
        let len = len(self) as i128;
        let b = b.unwrap_or(len);
        let end = b + inclusive as i128;
        if inclusive && b == IntTy::Usize.max() {
            return trap(TrapCode::Bounds);
        }
        if a > end || end > len { trap(TrapCode::Bounds) } else { Ok((a as usize, end as usize)) }
    }

    fn read(&self, p: &Place) -> Value {
        let mut v = std::borrow::Cow::Borrowed(&self.frames[p.frame][p.local]);
        for h in &p.hops {
            v = match (h, v) {
                (Hop::Part(i), std::borrow::Cow::Borrowed(v)) => std::borrow::Cow::Borrowed(&v.items()[*i]),
                (Hop::Part(i), std::borrow::Cow::Owned(v)) => std::borrow::Cow::Owned(v.items()[*i].clone()),
                (Hop::Range(a, b), v) => std::borrow::Cow::Owned(Value::List(v.items()[*a..*b].to_vec())),
            };
        }
        v.into_owned()
    }

    fn write(&mut self, p: &Place, new: Value) {
        let mut at = &mut self.frames[p.frame][p.local];
        let mut start = 0;
        let mut range = None;
        for h in &p.hops {
            match h {
                Hop::Part(i) => {
                    at = &mut at.items_mut()[start + i];
                    start = 0;
                    range = None;
                }
                Hop::Range(a, b) => {
                    range = Some((start + a, start + b));
                    start += a;
                }
            }
        }
        match range {
            Some((a, b)) => at.items_mut()[a..b].clone_from_slice(new.items()),
            None => *at = new,
        }
    }

    fn matches(&mut self, p: &Pat, v: &Value) -> bool {
        let all = |s: &mut Self, ps: &[Pat], vs: &[Value]| ps.iter().zip(vs).all(|(p, v)| s.matches(p, v));
        match p {
            Pat::Wild => true,
            Pat::Bind(l) | Pat::Mut(l) => {
                *self.local(*l) = v.clone();
                true
            }
            Pat::Int(x) => v.int() == *x,
            Pat::Range(a, b) => (*a..=*b).contains(&v.int()),
            Pat::Bool(b) => v.bool() == *b,
            Pat::Char(c) => matches!(v, Value::Char(x) if x == c),
            Pat::Str(s) => v.str() == s,
            Pat::Tuple(ps) => all(self, ps, v.items()),
            Pat::Struct(_, ps) => ps.iter().all(|(i, p)| self.matches(p, &v.items()[*i])),
            Pat::Variant(_, n, ps) => matches!(v, Value::Variant(m, items) if m == n && all(self, ps, items)),
            Pat::Some(p) => matches!(v, Value::Variant(SOME, items) if self.matches(p, &items[0])),
            Pat::None => matches!(v, Value::Variant(value::NONE, _)),
            Pat::Ok(p) => matches!(v, Value::Variant(OK, items) if self.matches(p, &items[0])),
            Pat::Err(p) => matches!(v, Value::Variant(ERR, items) if self.matches(p, &items[0])),
            Pat::Or(ps) => ps.iter().any(|p| self.matches(p, v)),
            Pat::At(l, p) => {
                let hit = self.matches(p, v);
                if hit {
                    *self.local(*l) = v.clone();
                }
                hit
            }
            Pat::Sequence(head, rest, tail) => {
                let items = v.items();
                let fixed = head.len() + tail.len();
                if items.len() < fixed || rest.is_none() && items.len() != fixed {
                    return false;
                }
                let end = items.len() - tail.len();
                if !all(self, head, items) || !all(self, tail, &items[end..]) {
                    return false;
                }
                if let Some(Some(l)) = rest {
                    *self.local(*l) = Value::List(items[head.len()..end].to_vec());
                }
                true
            }
        }
    }

    fn select(&mut self, arms: &[Arm], v: &Value) -> Res<Value> {
        for a in arms {
            if self.chosen(a, v)?.is_some() {
                return self.plain_block(&a.body);
            }
        }
        panic!("the generator made a match which is not exhaustive")
    }
    fn chosen(&mut self, a: &Arm, v: &Value) -> Res<Option<Pat>> {
        for way in ways(&a.pat) {
            if !self.matches(&way, v) {
                continue;
            }
            if let Some(g) = &a.guard
                && !self.expr(g)?.bool()
            {
                continue;
            }
            return Ok(Some(way));
        }
        Ok(None)
    }
    fn select_and_change(&mut self, place: &Expr, arms: &[Arm]) -> Res<Value> {
        let place = self.place(place)?;
        let v = self.read(&place);
        for a in arms {
            if let Some(way) = self.chosen(a, &v)? {
                let r = self.plain_block(&a.body);
                let mut new = v;
                self.put_back(&way, &mut new);
                self.write(&place, new);
                return r;
            }
        }
        panic!("the generator made a match which is not exhaustive")
    }
    fn put_back(&mut self, p: &Pat, v: &mut Value) {
        let mut all = |ps: &[Pat], vs: &mut [Value]| ps.iter().zip(vs).for_each(|(p, v)| self.put_back(p, v));
        match p {
            Pat::Mut(l) => *v = self.local(*l).clone(),
            Pat::Tuple(ps) | Pat::Variant(_, _, ps) => all(ps, v.items_mut()),
            Pat::Struct(_, ps) => ps.iter().for_each(|(i, p)| self.put_back(p, &mut v.items_mut()[*i])),
            Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) => self.put_back(p, &mut v.items_mut()[0]),
            Pat::Sequence(head, _, tail) => {
                let items = v.items_mut();
                let end = items.len() - tail.len();
                all(head, items);
                all(tail, &mut items[end..]);
            }
            _ => {}
        }
    }

    fn pieces(&mut self, pieces: &[Piece]) -> Res<String> {
        let mut out = String::new();
        for p in pieces {
            match p {
                Piece::Lit(s) => out.push_str(s),
                Piece::Show(e, spec) => {
                    let v = self.expr(e)?;
                    let shown = match spec {
                        Spec::Debug => {
                            let mut s = String::new();
                            value::debug(self.p, &v, &self.concrete(&e.ty), &mut s);
                            s
                        }
                        Spec::Hex => {
                            let x = v.int();
                            format!("{:x}", if x < 0 { x + (1 << int_of(&e.ty).bits()) } else { x })
                        }
                        _ => value::display(&v),
                    };
                    let missing = |w: u8| (w as usize).saturating_sub(shown.chars().count());
                    match spec {
                        Spec::Width(w, true) => out.push_str(&format!("{shown}{}", " ".repeat(missing(*w)))),
                        Spec::Width(w, false) => out.push_str(&format!("{}{shown}", " ".repeat(missing(*w)))),
                        Spec::ZeroWidth(w) => {
                            let (sign, digits) = shown.strip_prefix('-').map_or(("", &*shown), |d| ("-", d));
                            out.push_str(&format!("{sign}{}{digits}", "0".repeat(missing(*w))));
                        }
                        _ => out.push_str(&shown),
                    }
                }
            }
        }
        if out.len() > MOST_OUTPUT { Err(Ctl::TooLong) } else { Ok(out) }
    }

    fn binary(&mut self, op: BinOp, ty: &Ty, a: Value, b: Value) -> Res<Value> {
        use BinOp::*;
        Ok(match (op, &a, &b) {
            (Eq | Ne | Lt | Le | Gt | Ge, Value::Float(x), Value::Float(y)) => Value::Bool(match op {
                Eq => x == y,
                Ne => x != y,
                Lt => x < y,
                Le => x <= y,
                Gt => x > y,
                _ => x >= y,
            }),
            (Eq, ..) => Value::Bool(a.same(&b)),
            (Ne, ..) => Value::Bool(!a.same(&b)),
            (Lt, ..) => Value::Bool(a.compare(&b).is_lt()),
            (Le, ..) => Value::Bool(a.compare(&b).is_le()),
            (Gt, ..) => Value::Bool(a.compare(&b).is_gt()),
            (Ge, ..) => Value::Bool(a.compare(&b).is_ge()),
            (_, Value::Float(x), Value::Float(y)) => {
                let exact = match op {
                    Add => x + y,
                    Sub => x - y,
                    Mul => x * y,
                    _ => x / y,
                };
                fitted(ty, exact)
            }
            (And, Value::Bool(x), Value::Bool(y)) => Value::Bool(x & y),
            (Or, Value::Bool(x), Value::Bool(y)) => Value::Bool(x | y),
            (Xor, Value::Bool(x), Value::Bool(y)) => Value::Bool(x ^ y),
            _ => Value::Int(arithmetic(op, int_of(ty), a.int(), b.int()).map_err(Ctl::Trap)?),
        })
    }

    fn exprs(&mut self, es: &[Expr]) -> Res<Vec<Value>> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    pub fn expr(&mut self, e: &Expr) -> Res<Value> {
        self.burn()?;
        let r = self.expr_inside(e);
        if let Ok(v) = &r {
            self.burn_for_parts(v.parts())?;
        }
        self.located(std::ptr::from_ref(e).addr(), r)
    }

    fn expr_inside(&mut self, e: &Expr) -> Res<Value> {
        Ok(match &e.kind {
            Kind::Int(x, _) => Value::Int(*x),
            Kind::Bool(x) => Value::Bool(*x),
            Kind::Char(c) => Value::Char(*c),
            Kind::Float(bits) => Value::Float(f64::from_bits(*bits)),
            Kind::Str(s) => Value::text(s),
            Kind::Text(pieces) => Value::text(self.pieces(pieces)?),
            Kind::Unit => Value::Unit,
            Kind::Local(l) | Kind::Moved(l) => self.local(*l).clone(),
            Kind::Const(c) => self.consts[*c].clone(),
            Kind::Field(..) | Kind::Index(..) | Kind::Slice(..) => self.project(e)?,
            Kind::Unary(op, a) => {
                let v = self.expr(a)?;
                match (op, v) {
                    (UnOp::Neg, Value::Float(x)) => Value::Float(-x),
                    (UnOp::Neg, v) => {
                        if !int_of(&e.ty).holds(-v.int()) {
                            return trap(TrapCode::Overflow);
                        }
                        Value::Int(-v.int())
                    }
                    (UnOp::Not, v) => Value::Bool(!v.bool()),
                    (UnOp::BitNot, v) => Value::Int(int_of(&e.ty).wrap(!v.int())),
                }
            }
            Kind::Binary(BinOp::Both, a, b) => Value::Bool(self.expr(a)?.bool() && self.expr(b)?.bool()),
            Kind::Binary(BinOp::Either, a, b) => Value::Bool(self.expr(a)?.bool() || self.expr(b)?.bool()),
            Kind::Binary(op, a, b) => {
                let ty = a.ty.clone();
                let x = self.expr(a)?;
                let y = self.expr(b)?;
                self.binary(*op, &ty, x, y)?
            }
            Kind::Cast(a) => {
                let v = self.expr(a)?;
                let x = match v {
                    Value::Int(x) => x,
                    Value::Bool(b) => b as i128,
                    Value::Char(c) => c as i128,
                    Value::Float(f) if e.ty.floats() => return Ok(fitted(&e.ty, f)),
                    Value::Float(f) => {
                        let t = int_of(&e.ty);
                        return Ok(Value::Int((f as i128).clamp(t.min(), t.max())));
                    }
                    _ => panic!("the generator cast something which is not a number"),
                };
                match &e.ty {
                    Ty::Float => Value::Float(x as f64),
                    Ty::Single => Value::Float(x as f32 as f64),
                    Ty::Char => Value::Char(x as u32),
                    t => Value::Int(int_of(t).wrap(x)),
                }
            }
            Kind::If(c, a, b) => {
                if self.expr(c)?.bool() {
                    self.plain_block(a)?
                } else if let Some(b) = b {
                    self.plain_block(b)?
                } else {
                    Value::Unit
                }
            }
            Kind::Match(e, arms) => {
                let v = self.expr(e)?;
                self.select(arms, &v)?
            }
            Kind::MatchMut(e, arms) => self.select_and_change(e, arms)?,
            Kind::Block(b) => self.plain_block(b)?,
            Kind::Is(e, p) => {
                let v = self.expr(e)?;
                Value::Bool(self.matches(p, &v))
            }
            Kind::Tuple(es) => Value::Tuple(self.exprs(es)?),
            Kind::List(es) => Value::List(self.exprs(es)?),
            Kind::Repeated(e, n) => Value::List(vec![self.expr(e)?; *n]),
            Kind::VecRepeated(e, n) => {
                let v = self.expr(e)?;
                let n = self.expr(n)?.int() as usize;
                self.burn_for_parts(n.saturating_mul(1 + v.parts()))?;
                Value::List(vec![v; n])
            }
            Kind::LoopValue(b, label) => loop {
                self.burn()?;
                match self.plain_block(b) {
                    Err(Ctl::Give(l, v)) if l.is_none() || l == *label => break v,
                    r => assert!(Self::looped(r, *label)?, "only `break` with a value leaves this loop"),
                }
            },
            Kind::Items(c, items) => {
                let token = self.token();
                let mut found = vec![];
                let r = self.chain(c, &mut |_, v| {
                    found.push(v);
                    if found.len() > items.len() { Err(Ctl::Done(token)) } else { Ok(()) }
                });
                Self::until(r, token)?;
                Value::Bool(found.len() == items.len() && items.iter().zip(&found).all(|(p, v)| self.matches(p, v)))
            }
            Kind::Struct(given, base) => {
                let Ty::Named(id, _) = &e.ty else { panic!("a struct literal has a struct type") };
                let Body::Struct(fields) = &self.p.types[*id].body else { panic!("a struct literal has a struct type") };
                let mut parts: Vec<Option<Value>> = vec![None; fields.len()];
                for (i, e) in given {
                    parts[*i] = Some(self.expr(e)?);
                }
                let base = base.as_ref().map(|b| self.expr(b)).transpose()?;
                let mut all = vec![];
                for (i, part) in parts.into_iter().enumerate() {
                    all.push(match (part, &base) {
                        (Some(v), _) => v,
                        (None, Some(b)) => b.items()[i].clone(),
                        (None, None) => self.expr(fields[i].default.as_ref().expect("an omitted field has a default"))?,
                    });
                }
                Value::Tuple(all)
            }
            Kind::Variant(n, es) => Value::Variant(*n, self.exprs(es)?),
            Kind::Some(e) => Value::some(self.expr(e)?),
            Kind::None => Value::none(),
            Kind::Ok(e) => Value::Variant(OK, vec![self.expr(e)?]),
            Kind::Err(e) => Value::Variant(ERR, vec![self.expr(e)?]),
            Kind::EmptyMap => Value::Map(vec![]),
            Kind::Clone(e) => self.expr(e)?,
            Kind::Call(callee, args, handle) => self.call(callee, args, handle)?,
            Kind::Std(f, args) => self.std(*f, args, &e.ty)?,
            Kind::ElseValue(e, b) => match self.expr(e)? {
                Value::Variant(SOME, mut v) if matches!(e.ty, Ty::Option(_)) => v.remove(0),
                Value::Variant(OK, mut v) if matches!(e.ty, Ty::Result(..)) => v.remove(0),
                _ => self.plain_block(b)?,
            },
            Kind::Propagate(e) => match self.expr(e)? {
                Value::Variant(SOME, mut v) if matches!(e.ty, Ty::Option(_)) => v.remove(0),
                Value::Variant(OK, mut v) if matches!(e.ty, Ty::Result(..)) => v.remove(0),
                Value::Variant(_, mut v) if matches!(e.ty, Ty::Result(..)) => return Err(Ctl::Fail(v.remove(0))),
                _ => return Err(Ctl::Return(Value::none())),
            },
            Kind::Both(a, b) => {
                let a = self.beside(|s| s.apply(a, vec![]))?;
                Value::Tuple(vec![a, self.beside(|s| s.apply(b, vec![]))?])
            }
            Kind::Called { held, .. } => self.apply(held, vec![])?,
            Kind::Spawned(l, b) => {
                let v = self.beside(|s| s.apply(l, vec![]))?;
                self.beside(|s| s.plain_block(b))?;
                v
            }
            Kind::MapTasks(e, _, l) => {
                let all = self.expr(e)?;
                Value::List(all.items().iter().map(|x| self.beside(|s| s.apply(l, vec![x.clone()]))).collect::<Res<_>>()?)
            }
            Kind::Chain(c, sink) => self.consume(c, sink, &e.ty)?,
        })
    }

    fn beside(&mut self, run: impl FnOnce(&mut Self) -> Res<Value>) -> Res<Value> {
        let r = run(self);
        self.unclear |= matches!(r, Err(Ctl::Trap(_)));
        r
    }

    fn project(&mut self, e: &Expr) -> Res<Value> {
        fn is_place(e: &Expr) -> bool {
            match &e.kind {
                Kind::Local(_) => true,
                Kind::Field(b, _) | Kind::Index(b, _) | Kind::Slice(b, ..) => is_place(b),
                _ => false,
            }
        }
        if is_place(e) {
            let p = self.place(e)?;
            return Ok(self.read(&p));
        }
        match &e.kind {
            Kind::Field(b, i) => Ok(self.expr(b)?.items()[*i].clone()),
            Kind::Index(b, i) => {
                let b = self.expr(b)?;
                let i = self.expr(i)?.int();
                b.items().get(i as usize).cloned().ok_or(Ctl::Trap(TrapCode::Bounds))
            }
            Kind::Slice(b, from, to, inclusive) => {
                let b = self.expr(b)?;
                let (x, y) = self.bounds(from, to, *inclusive, |_| b.items().len())?;
                Ok(Value::List(b.items()[x..y].to_vec()))
            }
            _ => unreachable!("only projections come here"),
        }
    }

    fn call(&mut self, callee: &Callee, args: &[Arg], handle: &Handle) -> Res<Value> {
        let mut places = vec![];
        let mut values = vec![];
        for a in args {
            let mut place = None;
            values.push(match a {
                Arg::Read(e) | Arg::Move(e) => self.expr(e)?,
                Arg::Mut(e) => {
                    place = Some(self.place(e)?);
                    Value::Unit
                }
                Arg::Lambda(l) => Value::Lambda(self.frame, l.clone()),
            });
            places.push(place);
        }
        for (v, p) in values.iter_mut().zip(&places) {
            if let Some(p) = p {
                *v = self.read(p);
            }
        }
        let (result, written) = match callee {
            Callee::Function(f, args) => {
                let args = args.iter().map(|t| self.concrete(t)).collect();
                self.function(&self.p.functions[*f], Bound { args, this: None }, values, None)?
            }
            Callee::Operator(k) => self.function(&self.p.operators[*k].body, Bound::default(), values, None)?,
            Callee::Helper(h) => {
                let mut all = values;
                match (helper(*h).run)(&mut all) {
                    Ok(v) => (v, all),
                    Err(code) => return trap(code),
                }
            }
            Callee::Local(l) => {
                let Value::Lambda(at, lambda) = self.local(*l).clone() else { panic!("the generator promised a closure") };
                self.lambda(at, &lambda, values)?
            }
            Callee::Method(t, m) => {
                let Arg::Read(receiver) = &args[0] else { panic!("trait methods borrow their receiver") };
                let ty = self.concrete(&receiver.ty);
                self.function(self.method(*t, *m, &ty), Bound { args: vec![], this: Some(ty) }, values, None)?
            }
            Callee::Service(s, m) => {
                let k = (0..self.horizon).rev().find(|k| self.handlers[*k].service == *s).expect("the service is provided");
                let f = &self.p.handlers[self.handlers[k].handler].methods[*m];
                values.insert(0, self.handlers[k].state.clone());
                let horizon = std::mem::replace(&mut self.horizon, self.handlers[k].horizon);
                let r = self.function(f, Bound::default(), values, None);
                self.horizon = horizon;
                let (v, mut written) = r?;
                self.handlers[k].state = written.remove(0);
                (v, written)
            }
        };
        for (v, p) in written.into_iter().zip(&places) {
            if let Some(p) = p {
                self.write(p, v);
            }
        }
        let error = match result {
            Value::Variant(usize::MAX, mut e) => e.remove(0),
            v if matches!(handle, Handle::Try) => return Ok(Value::Variant(OK, vec![v])),
            v => return Ok(v),
        };
        match handle {
            Handle::Plain | Handle::Question => Err(Ctl::Fail(error)),
            Handle::Convert(f) => {
                let new = self.function(&self.p.froms[*f].body, Bound::default(), vec![error], None)?.0;
                Err(Ctl::Fail(new))
            }
            Handle::Else(b) => self.plain_block(b),
            Handle::Catch(arms) => self.select(arms, &error),
            Handle::CatchAll(l, b) => {
                *self.local(*l) = error;
                self.plain_block(b)
            }
            Handle::Try => Ok(Value::Variant(ERR, vec![error])),
        }
    }

    fn method(&self, t: usize, m: usize, ty: &Ty) -> &'p Function {
        let of = |i: &&ImplDef| i.of == t && head(&i.ty) == head(ty);
        let chosen = self.p.impls.iter().find(of).expect("the type implements the trait");
        chosen.methods[m].as_ref().unwrap_or_else(|| self.p.traits[t].methods[m].default.as_ref().expect("a method without an impl has a default"))
    }

    fn eager(&mut self, c: Ready<'_>) -> (std::collections::VecDeque<Value>, Option<Ctl>) {
        let mut items = std::collections::VecDeque::new();
        let end = self.run(c, &mut |_, v| {
            items.push_back(v);
            Ok(())
        });
        (items, end.err())
    }

    fn prepared<'c>(&mut self, c: &'c Chain) -> Res<Ready<'c>> {
        let source = match &c.source {
            Source::Range(a, b, inclusive) => {
                let a = self.expr(a)?.int();
                ReadySource::Range(a, self.expr(b)?.int() + *inclusive as i128, false)
            }
            Source::Reversed(a, b) => {
                let a = self.expr(a)?.int();
                ReadySource::Range(a, self.expr(b)?.int(), true)
            }
            Source::Elements(e) => ReadySource::Items(self.expr(e)?.items().to_vec()),
            Source::Backwards(e) => ReadySource::Items(self.expr(e)?.items().iter().rev().cloned().collect()),
            Source::Windows(e, n) => ReadySource::Items(self.expr(e)?.items().windows(*n).map(|w| Value::List(w.to_vec())).collect()),
            Source::Characters(e) => ReadySource::Items(self.expr(e)?.str().chars().map(|c| Value::Char(c as u32)).collect()),
            Source::Bytes(e) => ReadySource::Items(self.expr(e)?.str().bytes().map(|b| Value::Int(b as i128)).collect()),
            Source::Generator(e) => {
                let Kind::Call(Callee::Function(f, _), args, _) = &e.kind else { panic!("generators are called directly") };
                let mut values = vec![];
                for a in args {
                    let (Arg::Read(e) | Arg::Move(e)) = a else { panic!("generators take values") };
                    values.push(self.expr(e)?);
                }
                ReadySource::Generator(*f, values)
            }
        };
        let mut adapters = vec![];
        for a in &c.adapters {
            let given = match a {
                Adapter::Take(e) | Adapter::Skip(e) | Adapter::Scan(e, _) => Given::Value(self.expr(e)?),
                Adapter::Append(c) | Adapter::Zip(c) => Given::Chain(self.prepared(c)?),
                _ => Given::Nothing,
            };
            adapters.push((a, given));
        }
        Ok(Ready { source, adapters })
    }

    fn chain(&mut self, c: &Chain, sink: Yield<'_, 'p>) -> Res<()> {
        let ready = self.prepared(c)?;
        self.run(ready, sink)
    }

    fn run(&mut self, mut c: Ready<'_>, sink: Yield<'_, 'p>) -> Res<()> {
        let Some((adapter, given)) = c.adapters.pop() else { return self.source(c.source, sink) };
        let home = self.frame;
        macro_rules! here {
            ($s:ident, $e:expr) => {{
                let inner = std::mem::replace(&mut $s.frame, home);
                let r = $e;
                $s.frame = inner;
                r?
            }};
        }
        let token = self.token();
        let r = match adapter {
            Adapter::Map(l) => self.run(c, &mut |s, v| {
                let v = here!(s, s.apply(l, vec![v]));
                sink(s, v)
            }),
            Adapter::Filter(l) => self.run(c, &mut |s, v| if here!(s, s.apply(l, vec![v.clone()])).bool() { sink(s, v) } else { Ok(()) }),
            Adapter::FilterMap(l) => self.run(c, &mut |s, v| match here!(s, s.apply(l, vec![v])) {
                Value::Variant(SOME, mut v) => sink(s, v.remove(0)),
                _ => Ok(()),
            }),
            Adapter::FlatMap(l, inner) => self.run(c, &mut |s, v| {
                let frame = std::mem::replace(&mut s.frame, home);
                *s.local(l.params[0].1) = v;
                let r = s.chain(inner, sink);
                s.frame = frame;
                r
            }),
            Adapter::TakeWhile(l) => self.run(c, &mut |s, v| if here!(s, s.apply(l, vec![v.clone()])).bool() { sink(s, v) } else { Err(Ctl::Done(token)) }),
            Adapter::SkipWhile(l) => {
                let mut dropping = true;
                self.run(c, &mut |s, v| {
                    if dropping && here!(s, s.apply(l, vec![v.clone()])).bool() {
                        return Ok(());
                    }
                    dropping = false;
                    sink(s, v)
                })
            }
            Adapter::Take(_) => {
                let Given::Value(left) = given else { unreachable!("a count was prepared") };
                let mut left = left.int();
                if left == 0 {
                    return Ok(());
                }
                self.run(c, &mut |s, v| {
                    sink(s, v)?;
                    left -= 1;
                    if left == 0 { Err(Ctl::Done(token)) } else { Ok(()) }
                })
            }
            Adapter::Skip(_) => {
                let Given::Value(left) = given else { unreachable!("a count was prepared") };
                let mut left = left.int();
                self.run(c, &mut |s, v| {
                    if left == 0 {
                        return sink(s, v);
                    }
                    left -= 1;
                    Ok(())
                })
            }
            Adapter::StepBy(step) => {
                let mut i = 0;
                self.run(c, &mut |s, v| {
                    i += 1;
                    if (i - 1) % step == 0 { sink(s, v) } else { Ok(()) }
                })
            }
            Adapter::Enumerate => {
                let mut i = 0;
                self.run(c, &mut |s, v| {
                    i += 1;
                    sink(s, Value::Tuple(vec![Value::Int(i - 1), v]))
                })
            }
            Adapter::Append(_) => {
                let Given::Chain(other) = given else { unreachable!("the second chain was prepared") };
                self.run(c, sink)?;
                self.run(other, sink)
            }
            Adapter::Zip(_) => {
                let Given::Chain(other) = given else { unreachable!("the second chain was prepared") };
                let (mut items, mut last) = self.eager(other);
                self.run(c, &mut |s, v| match items.pop_front() {
                    Some(w) => sink(s, Value::Tuple(vec![v, w])),
                    None => Err(last.take().unwrap_or(Ctl::Done(token))),
                })
            }
            Adapter::Dedup => {
                let mut last: Option<Value> = None;
                self.run(c, &mut |s, v| {
                    if last.as_ref().is_some_and(|l| l.same(&v)) {
                        return Ok(());
                    }
                    last = Some(v.clone());
                    sink(s, v)
                })
            }
            Adapter::Scan(_, l) => {
                let Given::Value(mut state) = given else { unreachable!("a state was prepared") };
                self.run(c, &mut |s, v| {
                    let (r, mut written) = here!(s, s.lambda(home, l, vec![state.clone(), v]));
                    state = written.remove(0);
                    match r {
                        Value::Variant(SOME, mut v) => sink(s, v.remove(0)),
                        _ => Err(Ctl::Done(token)),
                    }
                })
            }
        };
        Self::until(r, token)
    }

    fn source(&mut self, source: ReadySource, sink: Yield<'_, 'p>) -> Res<()> {
        match source {
            ReadySource::Range(a, b, backwards) => {
                for k in 0..(b - a).max(0) {
                    self.burn()?;
                    sink(self, Value::Int(if backwards { b - 1 - k } else { a + k }))?;
                }
                Ok(())
            }
            ReadySource::Items(items) => {
                for v in items {
                    self.burn()?;
                    sink(self, v)?;
                }
                Ok(())
            }
            ReadySource::Generator(f, values) => match self.invoke(f, Bound::default(), values, Some(sink)) {
                Err(Ctl::Stopped) => Err(self.stopped.take().expect("whoever stopped a generator said why")),
                r => r.map(|_| ()),
            },
        }
    }

    fn consume(&mut self, c: &Chain, sink: &Sink, ty: &Ty) -> Res<Value> {
        let home = self.frame;
        let token = self.token();
        let ready = self.prepared(c)?;
        let mut held: Option<Value> = None;
        let mut count = 0i128;
        let mut list = vec![];
        match sink {
            Sink::Sum => held = Some(Value::Int(0)),
            Sink::Product => held = Some(Value::Int(1)),
            Sink::Any(_) => held = Some(Value::Bool(false)),
            Sink::All(_) => held = Some(Value::Bool(true)),
            Sink::Fold(start, _) => held = Some(self.expr(start)?),
            Sink::Nth(n) => count = self.expr(n)?.int(),
            _ => {}
        }
        let done = Err(Ctl::Done(token));
        let mut done = Some(done);
        let r = self.run(ready, &mut |s, v| {
            let inner = std::mem::replace(&mut s.frame, home);
            let mut stop = false;
            let test = |s: &mut Self, l: &Rc<Lambda>, v: &Value| s.apply(l, vec![v.clone()]).map(|r| r.bool());
            match sink {
                Sink::Count => count += 1,
                Sink::Sum | Sink::Product => {
                    let op = if matches!(sink, Sink::Sum) { BinOp::Add } else { BinOp::Mul };
                    held = Some(s.binary(op, ty, held.take().expect("a running total"), v)?);
                }
                Sink::Min => held = Some(held.take().filter(|h| !v.compare(h).is_lt()).unwrap_or(v)),
                Sink::Max => held = Some(held.take().filter(|h| !v.compare(h).is_gt()).unwrap_or(v)),
                Sink::First => {
                    held = Some(v);
                    stop = true;
                }
                Sink::Last => held = Some(v),
                Sink::Nth(_) => {
                    if count == 0 {
                        held = Some(v);
                        stop = true;
                    }
                    count -= 1;
                }
                Sink::Any(l) => {
                    if test(s, l, &v)? {
                        held = Some(Value::Bool(true));
                        stop = true;
                    }
                }
                Sink::All(l) => {
                    if !test(s, l, &v)? {
                        held = Some(Value::Bool(false));
                        stop = true;
                    }
                }
                Sink::Find(l) => {
                    if test(s, l, &v)? {
                        held = Some(v);
                        stop = true;
                    }
                }
                Sink::Position(l) => {
                    if test(s, l, &v)? {
                        held = Some(Value::Int(count));
                        stop = true;
                    }
                    count += 1;
                }
                Sink::Fold(_, l) => held = Some(s.apply(l, vec![held.take().expect("a running value"), v])?),
                Sink::Collect => {
                    list.push(v);
                    if list.len() > LARGEST_VALUE {
                        return Err(Ctl::TooLong);
                    }
                }
                Sink::Each(l) => {
                    s.apply(l, vec![v])?;
                }
            }
            s.frame = inner;
            if stop { done.take().expect("a consumer stops once") } else { Ok(()) }
        });
        self.frame = home;
        Self::until(r, token)?;
        Ok(match sink {
            Sink::Count => Value::Int(count),
            Sink::Sum | Sink::Product | Sink::Any(_) | Sink::All(_) | Sink::Fold(..) => held.expect("a running value"),
            Sink::Collect => Value::List(list),
            Sink::Each(_) => Value::Unit,
            _ => Value::option(held),
        })
    }

    fn std(&mut self, f: Std, args: &[Arg], ty: &Ty) -> Res<Value> {
        let mut place = None;
        let mut v = vec![];
        for a in args {
            v.push(match a {
                Arg::Read(e) | Arg::Move(e) => self.expr(e)?,
                Arg::Mut(e) => {
                    place = Some(self.place(e)?);
                    Value::Unit
                }
                Arg::Lambda(_) => panic!("closures go to chains"),
            });
        }
        if let Some(p) = &place {
            v[0] = self.read(p);
        }
        let first = match &args[0] {
            Arg::Read(e) | Arg::Move(e) | Arg::Mut(e) => e.ty.clone(),
            Arg::Lambda(_) => unreachable!(),
        };
        let result = super::super::library::run(f, &mut v, &first, ty).map_err(Ctl::Trap)?;
        if let Some(p) = &place {
            let new = v.swap_remove(0);
            if new.size() > LARGEST_VALUE {
                return Err(Ctl::TooLong);
            }
            self.write(p, new);
        }
        Ok(result)
    }
}

pub fn fitted(ty: &Ty, x: f64) -> Value {
    Value::Float(if *ty == Ty::Single { x as f32 as f64 } else { x })
}
fn value_type(op: &BinOp, value: &Expr, s: &Stmt) -> Ty {
    let Stmt::Assign { place, .. } = s else { unreachable!("only assignments ask") };
    if matches!(op, BinOp::Shl | BinOp::Shr) { place.ty.clone() } else { value.ty.clone() }
}

pub fn head(ty: &Ty) -> Ty {
    match ty {
        Ty::Named(n, _) => Ty::Named(*n, vec![]),
        t => t.clone(),
    }
}

fn ways(p: &Pat) -> Vec<Pat> {
    let each = |ps: &[Pat]| {
        ps.iter().fold(vec![vec![]], |all: Vec<Vec<Pat>>, p| {
            let last = ways(p);
            all.iter().flat_map(|front| last.iter().map(|p| front.iter().chain([p]).cloned().collect())).collect()
        })
    };
    let boxed = |p: &Pat, wrap: fn(Box<Pat>) -> Pat| ways(p).into_iter().map(|p| wrap(Box::new(p))).collect();
    match p {
        Pat::Or(ps) => ps.iter().flat_map(ways).collect(),
        Pat::Tuple(ps) => each(ps).into_iter().map(Pat::Tuple).collect(),
        Pat::Variant(id, n, ps) => each(ps).into_iter().map(|ps| Pat::Variant(*id, *n, ps)).collect(),
        Pat::Struct(id, ps) => {
            let (at, ps): (Vec<usize>, Vec<Pat>) = ps.iter().cloned().unzip();
            each(&ps).into_iter().map(|ps| Pat::Struct(*id, at.iter().copied().zip(ps).collect())).collect()
        }
        Pat::Some(p) => boxed(p, Pat::Some),
        Pat::Ok(p) => boxed(p, Pat::Ok),
        Pat::Err(p) => boxed(p, Pat::Err),
        Pat::At(l, p) => ways(p).into_iter().map(|p| Pat::At(*l, Box::new(p))).collect(),
        Pat::Sequence(head, rest, tail) => {
            let all: Vec<Pat> = head.iter().chain(tail).cloned().collect();
            each(&all).into_iter().map(|ps| Pat::Sequence(ps[..head.len()].to_vec(), *rest, ps[head.len()..].to_vec())).collect()
        }
        _ => vec![p.clone()],
    }
}
