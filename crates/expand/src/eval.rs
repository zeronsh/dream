use crate::compile::*;
use crate::formats::Written;
use crate::iter::{Generator, IterState};
use crate::native::{Nat, StaticTy};
use crate::settle::MarkMap;
use crate::value::*;
use crate::world::{Head, InVain, ItemRef, ModId, World};
use dream_ast::{BinOp, Mode};
use dream_base::{Diag, FxHashMap, Span, Symbol, sym, vocabulary};
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ctl {
    Break(u32),
    Continue(u32),
    Return,
    Fail,
    Trap,
    Enough,
    Later,
    Unknown,
}
pub type R<T> = Result<T, Ctl>;

struct Frame {
    base: usize,
    parent: u32,
    serial: u64,
}

pub struct Sink {
    pub out: Vec<Value>,
    pub limit: usize,
}

#[derive(Clone, Copy)]
pub struct Limits {
    pub fuel: i64,
    pub memory: i64,
}

pub struct Evaluator<'w> {
    pub world: &'w World<'w>,
    funcs: FxHashMap<ItemRef, Rc<Func>>,
    constants: FxHashMap<ItemRef, Value>,
    computing: Vec<ItemRef>,
    defaults: FxHashMap<(AdtId, u32, u32), Rc<Func>>,
    field_types: FxHashMap<AdtId, Rc<Vec<Vec<TyLite>>>>,
    stack: Vec<Value>,
    frames: Vec<Frame>,
    serial: u64,
    pub fuel: i64,
    pub memory: i64,
    copies_before: i64,
    carry: Value,
    pub fallible: bool,
    services: Vec<(ItemRef, Value)>,
    pub sinks: Vec<Sink>,
    pub trap: Option<Diag>,
    found_none: Cell<Option<InVain>>,
    pub where_: Span,
    stack_floor: usize,
    pub nesting: u32,
    pub compiling: Vec<ItemRef>,
    limits: Limits,
    unit: Mark,
    pub marks: MarkMap,
    pub inside: MarkMap,
    pub subject: Option<ItemRef>,
    pub mark_cache: FxHashMap<(Symbol, ModId), Symbol>,
    pub mark: Mark,
    pub parts: FxHashMap<(ItemRef, Symbol), Value>,
    bytes: [(Weak<Held<String>>, Rc<Held<Vec<Value>>>); 4],
    next_bytes: usize,
    pub here: ModId,
    pub running: Option<ModId>,
    pub maker: u32,
    pub site: Span,
    pub wants_a_text: bool,
    pub written: Option<Written<'w>>,
}

#[derive(Clone)]
pub enum Step {
    Field(Symbol, Nat),
    Index(Value),
    Part(u32),
}
#[derive(Clone)]
pub struct Place {
    root: usize,
    path: Vec<Step>,
}
fn range_between(from: usize, to: usize) -> Value {
    Value::Struct(Rc::new(Record { adt: AdtId::RANGE, fields: vec![Value::usize(from), Value::usize(to), Value::Bool(false)] }))
}
impl Place {
    fn step(&self, s: Step) -> Place {
        let mut p = self.clone();
        p.path.push(s);
        p
    }
    fn part(&self, i: usize) -> Place {
        self.step(Step::Part(i as u32))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark {
    Site(u32),
    Inside { file: u32, item: u32, part: u32, nth: u32 },
}
impl std::fmt::Display for Mark {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Mark::Site(n) => write!(f, "{n}"),
            Mark::Inside { file, item, part, nth } => write!(f, "{file}.{item}.{part}.{nth}"),
        }
    }
}

pub const STACK_SIZE: usize = 1 << 30;
const STACK_ROOM: usize = 256 << 20;
const MARGIN: usize = 256 << 10;
const SHORT_TEXT: usize = 64;

fn stack_pointer() -> usize {
    let x = 0u8;
    std::hint::black_box(&x) as *const u8 as usize
}

impl<'w> Evaluator<'w> {
    pub fn new(world: &'w World<'w>) -> Evaluator<'w> {
        Evaluator {
            world,
            funcs: Default::default(),
            constants: Default::default(),
            computing: vec![],
            defaults: Default::default(),
            field_types: Default::default(),
            stack: Vec::with_capacity(1024),
            frames: vec![],
            serial: 0,
            fuel: 0,
            memory: 0,
            copies_before: 0,
            carry: Value::Unit,
            fallible: false,
            services: vec![],
            sinks: vec![],
            trap: None,
            found_none: Cell::new(None),
            where_: Span::NONE,
            stack_floor: 0,
            nesting: 0,
            compiling: vec![],
            limits: Limits { fuel: 0, memory: 0 },
            unit: Mark::Site(0),
            marks: Default::default(),
            inside: Default::default(),
            subject: None,
            mark_cache: Default::default(),
            mark: Mark::Site(0),
            parts: Default::default(),
            bytes: Default::default(),
            next_bytes: 0,
            here: ModId(0),
            running: None,
            maker: 0,
            site: Span::NONE,
            wants_a_text: false,
            written: None,
        }
    }
    pub fn begin(&mut self, limits: &Limits, mark: u32, here: ModId, site: Span) {
        self.here = here;
        self.site = site;
        self.limits = *limits;
        self.mark = Mark::Site(mark);
        self.mark_cache.clear();
        self.marks.clear();
        self.stack.clear();
        self.frames.clear();
        self.services.clear();
        self.sinks.clear();
        self.bytes = Default::default();
        self.next_bytes = 0;
        self.trap = None;
        self.fuel = limits.fuel;
        self.memory = limits.memory;
        self.copies_before = live_copies();
        self.stack_floor = stack_pointer().saturating_sub(STACK_ROOM - MARGIN);
    }

    pub fn bytes_of(&mut self, s: &Str) -> R<List> {
        let list = |t: &str| t.bytes().map(|b| Value::typed(b as i128, IntTy::U8)).collect::<Vec<_>>();
        if s.rc.len() < SHORT_TEXT {
            self.charge(s.len() * 24)?;
            return Ok(List::new(list(s.as_str())));
        }
        let known = self.bytes.iter().find(|k| std::ptr::eq(k.0.as_ptr(), Rc::as_ptr(&s.rc)) && k.0.strong_count() > 0);
        let rc = match known {
            Some(k) => k.1.clone(),
            None => {
                self.charge(s.rc.len() * 24)?;
                self.burn(s.rc.len() / 32)?;
                let all = Held::new(list(&s.rc));
                self.bytes[self.next_bytes] = (Rc::downgrade(&s.rc), all.clone());
                self.next_bytes = (self.next_bytes + 1) % self.bytes.len();
                all
            }
        };
        Ok(List { rc, lo: s.lo, hi: s.hi, code: false })
    }

    pub fn function(&mut self, r: ItemRef) -> Rc<Func> {
        if let Some(f) = self.funcs.get(&r) {
            return f.clone();
        }
        self.compiling.push(r);
        let f = self.compiled(r, 0, |ev| Compiler::function(ev, r));
        self.compiling.pop();
        self.funcs.insert(r, f.clone());
        f
    }
    fn compiled<T>(&mut self, of: ItemRef, part: u32, compile: impl FnOnce(&mut Self) -> T) -> T {
        self.world.look_into(of);
        let unit = std::mem::replace(&mut self.unit, Mark::Inside { file: of.file, item: of.item.0, part, nth: 0 });
        let r = compile(self);
        self.unit = unit;
        r
    }
    pub fn next_inside(&mut self) -> Mark {
        if let Mark::Inside { nth, .. } = &mut self.unit {
            *nth += 1;
        }
        self.unit
    }
    pub fn on_its_own<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let left = (self.fuel, self.memory, self.copies_before);
        (self.fuel, self.memory, self.copies_before) = (self.limits.fuel, self.limits.memory, live_copies());
        let r = run(self);
        self.copies_before = left.2 + live_copies() - self.copies_before;
        (self.fuel, self.memory) = (left.0, left.1);
        r
    }
    pub fn constant(&mut self, r: ItemRef) -> R<Value> {
        if let Some(v) = self.constants.get(&r) {
            return Ok(v.clone());
        }
        let f = self.function(r);
        if self.computing.contains(&r) {
            return self.trapped(format!("the constant `{}` depends on itself", self.world.item(r).name.sym));
        }
        self.computing.push(r);
        let here = std::mem::replace(&mut self.here, ModId(r.file));
        let v = self.on_its_own(|ev| ev.call(&f, vec![]));
        self.here = here;
        self.computing.pop();
        let v = v?;
        self.constants.insert(r, v.clone());
        Ok(v)
    }
    fn default_of(&mut self, adt: AdtId, variant: u32, field: u32) -> R<Value> {
        let f = match self.defaults.get(&(adt, variant, field)) {
            Some(f) => f.clone(),
            None => {
                let make = |ev: &mut Self| Compiler::field_default(ev, adt, variant as usize, field as usize);
                let f = match self.world.adt(adt).item {
                    Some(of) => self.compiled(of, 1 + (variant << 16 | field), make),
                    None => make(self),
                };
                self.defaults.insert((adt, variant, field), f.clone());
                f
            }
        };
        self.call(&f, vec![])
    }
    fn types_of(&mut self, adt: AdtId) -> Rc<Vec<Vec<TyLite>>> {
        if let Some(t) = self.field_types.get(&adt) {
            return t.clone();
        }
        let shape: Vec<usize> = self.world.adt(adt).variants.iter().map(|v| v.names.len()).collect();
        let types: Vec<Vec<TyLite>> = shape.iter().enumerate().map(|(v, n)| (0..*n).map(|f| Compiler::field_type(self, adt, v, f)).collect()).collect();
        let t = Rc::new(types);
        self.field_types.insert(adt, t.clone());
        t
    }

    #[cold]
    pub fn trapped<T>(&mut self, msg: impl Into<String>) -> R<T> {
        if self.trap.is_none() {
            self.trap = Some(Diag::error("E0310", self.where_, msg));
        }
        Err(Ctl::Trap)
    }
    pub fn charge(&mut self, bytes: usize) -> R<()> {
        self.memory -= bytes as i64;
        if self.memory < 0 {
            return self.trapped("this macro used more memory than an expansion may use");
        }
        Ok(())
    }
    pub fn burn(&mut self, n: usize) -> R<()> {
        self.fuel -= n as i64;
        if self.fuel < 0 {
            return self.trapped("this macro ran longer than an expansion may run");
        }
        if live_copies() - self.copies_before > self.limits.memory {
            return self.trapped("this macro used more memory than an expansion may use");
        }
        Ok(())
    }
    pub fn is_exhausted(&self) -> bool {
        self.fuel < 0
    }
    pub fn within_limits(&mut self, c: Code) -> R<Code> {
        if c.shape.tokens as usize > crate::MAX_TOKENS {
            return self.trapped(format!("this macro makes more than {} tokens of code", crate::MAX_TOKENS));
        }
        Ok(c)
    }
    pub fn fail_with<T>(&mut self, v: Value) -> R<T> {
        self.carry = v;
        Err(Ctl::Fail)
    }
    pub fn failure(&mut self, msg: impl Into<String>, span: Span) -> Value {
        Value::Struct(Rc::new(Record { adt: AdtId::ERROR, fields: vec![Value::str(msg), Value::Span(span)] }))
    }
    pub fn take_carry(&mut self) -> Value {
        std::mem::replace(&mut self.carry, Value::Unit)
    }

    #[inline]
    fn base(&self) -> usize {
        self.frames.last().map_or(0, |f| f.base)
    }
    fn up(&self, depth: u32) -> usize {
        let mut f = self.frames.last().unwrap();
        for _ in 0..depth {
            f = &self.frames[f.parent as usize];
        }
        f.base
    }

    pub fn call(&mut self, func: &Rc<Func>, args: Vec<Value>) -> R<Value> {
        let base = self.stack.len();
        let missing = args.len();
        self.stack.extend(args);
        let r = self.invoke(func, u32::MAX, base, missing);
        self.stack.truncate(base);
        r
    }
    pub fn call_value(&mut self, f: &Value, args: Vec<Value>) -> R<Value> {
        let mut args = args;
        self.call_value_back(f, &mut args)
    }
    pub fn call_value_back(&mut self, f: &Value, args: &mut Vec<Value>) -> R<Value> {
        let base = self.stack.len();
        let given = args.len();
        self.stack.append(args);
        let r = match f {
            Value::Func(func) => self.invoke(func, u32::MAX, base, given),
            Value::Closure(c) => self.invoke_closure(c, base, given),
            _ => {
                let what = f.describe();
                self.trapped(format!("{what} cannot be called"))
            }
        };
        args.extend(self.stack.drain(base..).take(given));
        r
    }
    fn invoke_closure(&mut self, c: &Rc<Closure>, base: usize, given: usize) -> R<Value> {
        let wanted = c.func.params.len();
        if given < wanted {
            return self.trapped(format!("this closure takes {wanted} arguments, but {given} were given"));
        }
        self.stack.truncate(base + wanted);
        self.stack.resize(base + c.func.slots as usize, Value::Unit);
        for (slot, v) in &c.captured {
            self.stack[base + *slot as usize] = v.clone();
        }
        if c.serial != 0 && self.frames.get(c.frame as usize).is_none_or(|f| f.serial != c.serial) {
            return self.trapped("this closure outlived the function that made it; use `move`");
        }
        self.invoke(&c.func, c.frame, base, wanted)
    }

    fn invoke(&mut self, func: &Rc<Func>, parent: u32, base: usize, given: usize) -> R<Value> {
        self.burn(4)?;
        if stack_pointer() < self.stack_floor {
            return self.trapped("this macro recursed too deeply");
        }
        self.fallible = func.fails;
        if given > func.params.len() {
            return self.trapped(format!("`{}` takes {} arguments, but {given} were given", func.name, func.params.len()));
        }
        if self.stack.len() < base + func.slots as usize {
            self.stack.resize(base + func.slots as usize, Value::Unit);
        }
        self.serial += 1;
        self.frames.push(Frame { base, parent, serial: self.serial });
        let saved = self.where_;
        let caller = self.running.replace(func.module);
        let r = self.run(func, base, given);
        self.running = caller;
        self.frames.pop();
        if self.trap.is_none() {
            self.where_ = saved;
        }
        self.fallible = func.fails;
        r
    }
    fn run(&mut self, func: &Rc<Func>, base: usize, given: usize) -> R<Value> {
        for (i, p) in func.params.iter().enumerate() {
            if i >= given {
                let Some(d) = p.default else {
                    return self.trapped(format!("`{}` needs an argument for `{}`", func.name, p.name));
                };
                self.stack[base + i] = self.eval(func, d)?;
            } else if p.ty.matters() {
                let v = std::mem::replace(&mut self.stack[base + i], Value::Unit);
                self.stack[base + i] = self.coerce(v, &p.ty)?;
            }
            if let Some(pat) = &p.pat {
                let v = self.stack[base + i].clone();
                if !self.bind(pat, v)? {
                    return self.trapped("the argument does not match the closure's pattern");
                }
            }
        }
        if func.generator {
            let args = self.stack[base..base + func.params.len()].to_vec();
            let it = IterState::Generator(Generator { func: func.clone(), args, out: vec![], next: 0, limit: 256, done: false });
            return Ok(Value::Iter(Rc::new(RefCell::new(it))));
        }
        match self.eval(func, func.body) {
            Err(Ctl::Return) => Ok(self.take_carry()),
            r => r,
        }
    }
    pub fn run_generator(&mut self, g: &mut Generator) -> R<()> {
        self.sinks.push(Sink { out: vec![], limit: g.limit });
        let base = self.stack.len();
        self.stack.extend(g.args.iter().cloned());
        self.stack.resize(base + g.func.slots as usize, Value::Unit);
        self.serial += 1;
        self.frames.push(Frame { base, parent: u32::MAX, serial: self.serial });
        let r = self.eval(&g.func.clone(), g.func.body);
        self.frames.pop();
        self.stack.truncate(base);
        g.out = self.sinks.pop().unwrap().out;
        match r {
            Ok(_) | Err(Ctl::Return) => g.done = true,
            Err(Ctl::Enough) => g.limit *= 8,
            Err(c) => return Err(c),
        }
        Ok(())
    }

    fn arguments(&mut self, f: &Rc<Func>, args: &[ArgN]) -> R<Vec<Value>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(self.eval(f, a.node)?);
        }
        Ok(out)
    }
    fn call_nodes(&mut self, f: &Rc<Func>, target: &Value, recv: Option<(Value, Option<Place>)>, args: &[ArgN]) -> R<Value> {
        let base = self.stack.len();
        let (func, closure) = match target {
            Value::Func(func) => (func.clone(), None),
            Value::Closure(c) => (c.func.clone(), Some(c.clone())),
            _ => {
                let what = target.describe();
                return self.trapped(format!("{what} cannot be called"));
            }
        };
        let mut places: Vec<(usize, Place)> = vec![];
        if let Some((v, place)) = recv {
            self.stack.push(v);
            if let Some(p) = place {
                places.push((0, p));
            }
        }
        let first = self.stack.len() - base;
        let named = args.iter().any(|a| a.name != sym::EMPTY);
        let mut given = first + args.len();
        for (i, a) in args.iter().enumerate() {
            let index = if a.name == sym::EMPTY {
                first + i
            } else {
                match func.params.iter().position(|p| p.name == a.name) {
                    Some(i) => i,
                    None => return self.trapped(format!("`{}` has no parameter `{}`", func.name, a.name)),
                }
            };
            let v = if a.mode == Mode::Mut {
                match self.place(f, a.node)? {
                    Some(p) => {
                        places.push((index, p));
                        Value::Unit
                    }
                    None => self.eval(f, a.node)?,
                }
            } else {
                self.eval(f, a.node)?
            };
            if named {
                while self.stack.len() <= base + index {
                    self.stack.push(Value::Unit);
                }
                self.stack[base + index] = v;
            } else {
                self.stack.push(v);
            }
        }
        if named {
            given = args.iter().rposition(|a| a.name == sym::EMPTY).map_or(first, |i| first + i + 1);
            let set: Vec<usize> = args.iter().filter(|a| a.name != sym::EMPTY).filter_map(|a| func.params.iter().position(|p| p.name == a.name)).collect();
            for (i, p) in func.params.iter().enumerate().skip(given) {
                if set.contains(&i) {
                    continue;
                }
                let Some(d) = p.default else {
                    return self.trapped(format!("`{}` needs an argument for `{}`", func.name, p.name));
                };
                let v = match &func.nodes[d as usize] {
                    Node::Const(v) => v.clone(),
                    _ => self.eval(&func, d)?,
                };
                while self.stack.len() <= base + i {
                    self.stack.push(Value::Unit);
                }
                self.stack[base + i] = v;
            }
            given = func.params.len();
        }
        for (i, p) in &places {
            self.stack[base + i] = self.lift(p)?;
        }
        let r = match closure {
            Some(c) => self.invoke_closure(&c, base, given),
            None => self.invoke(&func, u32::MAX, base, given),
        };
        for (i, p) in places {
            let v = std::mem::replace(&mut self.stack[base + i], Value::Unit);
            self.put(&p, v)?;
        }
        self.stack.truncate(base);
        r
    }

    fn place(&mut self, f: &Rc<Func>, n: N) -> R<Option<Place>> {
        Ok(match &f.nodes[n as usize] {
            Node::Local(s) => Some(self.named_place(self.base() + *s as usize)),
            Node::Up(d, s) => Some(self.named_place(self.up(*d) + *s as usize)),
            Node::Field(b, name, nat) => match self.place(f, *b)? {
                Some(mut p) => {
                    p.path.push(Step::Field(*name, *nat));
                    Some(p)
                }
                None => None,
            },
            Node::Index(b, i) => match self.place(f, *b)? {
                Some(mut p) => {
                    let i = self.eval(f, *i)?;
                    let i = self.within_a_slice(&mut p, i)?;
                    p.path.push(Step::Index(i));
                    Some(p)
                }
                None => None,
            },
            _ => None,
        })
    }
    fn within_a_slice(&mut self, p: &mut Place, i: Value) -> R<Value> {
        let Some(r) = Self::split_range(p) else { return Ok(i) };
        let Value::List(whole) = self.peek(p, 1)? else { return self.trapped("only lists have mutable slices") };
        let Some((lo, hi)) = self.range_of(&r, whole.len()) else { return self.trapped("this slice is out of bounds") };
        p.path.pop();
        Ok(match &i {
            Value::Int(k) if k.wide() >= 0 && k.wide() < (hi - lo) as i128 => Value::usize(lo + k.wide() as usize),
            Value::Struct(part) => {
                let Some((from, to)) = self.range_of(part, hi - lo) else { return self.trapped("this slice is out of bounds") };
                range_between(lo + from, lo + to)
            }
            _ => return self.trapped(format!("this index is out of bounds for a slice of {}", hi - lo)),
        })
    }
    pub fn range_of(&mut self, r: &Record, len: usize) -> Option<(usize, usize)> {
        let at = |v: &Value| match v {
            Value::Int(i) if i.wide() >= 0 && i.wide() <= len as i128 => Some(Some(i.bits as usize)),
            Value::Unit => Some(None),
            _ => None,
        };
        let lo = at(&r.fields[0])?.unwrap_or(0);
        let hi = at(&r.fields[1])?;
        let inclusive = matches!(r.fields.get(2), Some(Value::Bool(true)));
        let hi = hi.map_or(len, |h| h + inclusive as usize);
        (lo <= hi && hi <= len).then_some((lo, hi))
    }
    fn read(&mut self, f: &Rc<Func>, p: &Place) -> R<(Value, bool)> {
        let mut v = self.stack[p.root].clone();
        let mut inside = true;
        for s in &p.path {
            inside &= matches!(v, Value::Struct(_) | Value::Tuple(_) | Value::List(_) | Value::Map(_));
            v = match s {
                Step::Field(n, nat) => self.field(f, v, *n, *nat)?,
                Step::Index(i) => self.index(v, i.clone())?,
                Step::Part(i) => match v {
                    Value::Struct(r) => r.fields[*i as usize].clone(),
                    Value::Tuple(l) => l[*i as usize].clone(),
                    Value::List(l) => l.items()[*i as usize].clone(),
                    Value::Enum(Variant { fields: Some(l), .. }) => l[*i as usize].clone(),
                    v => return self.trapped(format!("{} has no such place", v.describe())),
                },
            };
        }
        Ok((v, inside))
    }
    fn named_place(&self, root: usize) -> Place {
        if let Value::At(p) = &self.stack[root] { (**p).clone() } else { Place { root, path: vec![] } }
    }
    fn held(&mut self, root: usize) -> R<Value> {
        let Value::At(p) = &self.stack[root] else { return Ok(self.stack[root].clone()) };
        let p = p.clone();
        self.seen(&p)
    }
    fn seen(&mut self, p: &Place) -> R<Value> {
        if let Some(r) = Self::split_range(p) {
            let whole = self.peek(p, 1)?;
            return self.index(whole, Value::Struct(r));
        }
        Ok(self.walk(p)?.clone())
    }
    fn walk(&mut self, p: &Place) -> R<&mut Value> {
        let world = self.world;
        let mut cur: *mut Value = &mut self.stack[p.root];
        for s in &p.path {
            let v = unsafe { &mut *cur };
            let what = v.describe();
            self.burn(v.copied())?;
            let next = match (v, s) {
                (Value::Struct(r), Step::Field(n, _)) => match world.adt(r.adt).field_index(*n) {
                    Some(i) => Some(&mut Rc::make_mut(r).fields[i]),
                    None => return self.trapped(format!("there is no field `{n}` here")),
                },
                (Value::Tuple(l), Step::Field(n, _)) => n.as_str().parse::<usize>().ok().and_then(|i| Rc::make_mut(l).get_mut(i)),
                (Value::List(l), Step::Index(Value::Int(i))) => {
                    let len = l.len();
                    let i = i.wide();
                    if i < 0 || i >= len as i128 {
                        return self.trapped(format!("index {i} is out of bounds for a list of {len}"));
                    }
                    l.owned().get_mut(i as usize)
                }
                (Value::Struct(r), Step::Part(i)) => Rc::make_mut(r).fields.get_mut(*i as usize),
                (Value::Tuple(l), Step::Part(i)) => Rc::make_mut(l).get_mut(*i as usize),
                (Value::List(l), Step::Part(i)) => l.owned().get_mut(*i as usize),
                (Value::Enum(e), Step::Part(i)) => e.fields.as_mut().and_then(|f| Rc::make_mut(f).get_mut(*i as usize)),
                (Value::Map(m), Step::Index(k)) => key_of(k).and_then(|k| Rc::make_mut(m).get_mut(&k)),
                _ => return self.trapped(format!("{what} has no such place")),
            };
            match next {
                Some(v) => cur = v,
                None => return self.trapped(format!("{what} has no such element")),
            }
        }
        Ok(unsafe { &mut *cur })
    }
    fn split_range(p: &Place) -> Option<Rc<Record>> {
        match p.path.last() {
            Some(Step::Index(Value::Struct(r))) => Some(r.clone()),
            _ => None,
        }
    }
    fn lift(&mut self, p: &Place) -> R<Value> {
        if let Some(r) = Self::split_range(p) {
            let whole = self.peek(p, 1)?;
            return self.index(whole, Value::Struct(r));
        }
        Ok(std::mem::replace(self.walk(p)?, Value::Unit))
    }
    fn peek(&mut self, p: &Place, drop: usize) -> R<Value> {
        let q = Place { root: p.root, path: p.path[..p.path.len() - drop].to_vec() };
        Ok(self.walk(&q)?.clone())
    }
    fn put(&mut self, p: &Place, v: Value) -> R<()> {
        if let Some(r) = Self::split_range(p) {
            let Value::List(mut whole) = self.peek(p, 1)? else { return self.trapped("only lists have mutable slices") };
            let (Some((lo, hi)), Value::List(part)) = (self.range_of(&r, whole.len()), v) else { return self.trapped("this slice changed its size") };
            whole.edit(|w| {
                w.splice(lo..hi, part.items().iter().cloned());
            });
            let q = Place { root: p.root, path: p.path[..p.path.len() - 1].to_vec() };
            *self.walk(&q)? = Value::List(whole);
            return Ok(());
        }
        *self.walk(p)? = v;
        Ok(())
    }

    pub fn eval(&mut self, f: &Rc<Func>, n: N) -> R<Value> {
        self.fuel -= 1;
        if self.fuel < 0 {
            self.burn(0)?;
        }
        match &f.nodes[n as usize] {
            Node::Const(v) => Ok(v.clone()),
            Node::Local(s) => {
                let b = self.base();
                self.held(b + *s as usize)
            }
            Node::Up(d, s) => {
                let b = self.up(*d);
                self.held(b + *s as usize)
            }
            node => {
                self.where_ = f.spans[n as usize];
                self.eval_node(f, n, node)
            }
        }
    }
    #[inline]
    fn truth(&mut self, f: &Rc<Func>, n: N) -> R<bool> {
        match self.eval(f, n)? {
            Value::Bool(b) => Ok(b),
            v => {
                let what = v.describe();
                self.trapped(format!("expected a bool, found {what}"))
            }
        }
    }

    fn eval_node(&mut self, f: &Rc<Func>, n: N, node: &Node) -> R<Value> {
        match node {
            Node::Const(_) | Node::Local(_) | Node::Up(..) => unreachable!(),
            Node::Unary(op, x) => {
                let v = self.eval(f, *x)?;
                self.unary(*op, v)
            }
            Node::Binary(op, a, b) => match op {
                BinOp::And => Ok(Value::Bool(self.truth(f, *a)? && self.truth(f, *b)?)),
                BinOp::Or => Ok(Value::Bool(self.truth(f, *a)? || self.truth(f, *b)?)),
                BinOp::Implies => Ok(Value::Bool(!self.truth(f, *a)? || self.truth(f, *b)?)),
                _ => {
                    let x = self.eval(f, *a)?;
                    let y = self.eval(f, *b)?;
                    self.where_ = f.spans[n as usize];
                    self.binary(*op, x, y)
                }
            },
            Node::Interp(parts) => {
                let mut s = String::new();
                for p in parts {
                    match p {
                        InterpN::Lit(t) => s.push_str(t.as_str()),
                        InterpN::Expr(e, spec) => {
                            let v = self.eval(f, *e)?;
                            self.format(&mut s, &v, spec.as_str())?;
                        }
                    }
                }
                self.charge(s.len() + 32)?;
                Ok(Value::str(s))
            }
            Node::List(l) => {
                let mut out = Vec::with_capacity(l.len());
                for x in l {
                    out.push(self.eval(f, *x)?);
                }
                self.charge(out.len() * 24 + 48)?;
                if let Some(t) = out.first().map(kind_of)
                    && out.iter().skip(1).any(|x| kind_of(x) != t)
                {
                    let t = out.iter().skip(1).fold(t, |t, x| both(t, kind_of(x)));
                    out = out.into_iter().map(|x| self.coerce(x, &t)).collect::<R<_>>()?;
                }
                Ok(Value::list(out))
            }
            Node::Repeat(v, n) => {
                let v = self.eval(f, *v)?;
                let n = self.eval(f, *n)?;
                let n = self.size(&n)?;
                self.charge(n.saturating_mul(24))?;
                Ok(Value::list(vec![v; n]))
            }
            Node::Tuple(l) => {
                let mut out = Vec::with_capacity(l.len());
                for x in l {
                    out.push(self.eval(f, *x)?);
                }
                self.charge(out.len() * 24 + 40)?;
                Ok(Value::Tuple(Rc::new(out)))
            }
            Node::Struct { adt, fields, base } => {
                let count = self.world.adt(*adt).variants[0].names.len();
                let mut out = vec![None; count];
                for (i, x) in fields {
                    if *i as usize >= count {
                        return self.trapped("too many values for this struct");
                    }
                    out[*i as usize] = Some(self.eval(f, *x)?);
                }
                let base = match base {
                    Some(b) => match self.eval(f, *b)? {
                        Value::Struct(r) if r.adt == *adt => Some(r),
                        _ => return self.trapped("the base of a struct literal must be the same struct"),
                    },
                    None => None,
                };
                let mut done = Vec::with_capacity(count);
                for (i, v) in out.into_iter().enumerate() {
                    done.push(match (v, &base) {
                        (Some(v), _) => v,
                        (None, Some(b)) => b.fields[i].clone(),
                        (None, None) => self.default_of(*adt, 0, i as u32)?,
                    });
                }
                self.charge(count * 24 + 48)?;
                Ok(Value::Struct(Rc::new(Record { adt: *adt, fields: done })))
            }
            Node::Variant { adt, name, args } => {
                let mut out = Vec::with_capacity(args.len());
                let types = if self.world.adt(*adt).item.is_some() && *adt != AdtId::OPTION && *adt != AdtId::RESULT { Some(self.types_of(*adt)) } else { None };
                let index = self.world.adt(*adt).variant(*name).unwrap_or(0);
                for (i, x) in args.iter().enumerate() {
                    let mut v = self.eval(f, *x)?;
                    if let Some(t) = types.as_ref().and_then(|t| t[index].get(i)) {
                        v = self.coerce(v, t)?;
                    }
                    out.push(v);
                }
                self.charge(out.len() * 24 + 40)?;
                Ok(Value::Enum(Variant { adt: *adt, name: *name, fields: Some(Rc::new(out)) }))
            }
            Node::RecordVariant { adt, variant, fields } => {
                let info = &self.world.adt(*adt).variants[*variant as usize];
                let mut out = vec![None; info.names.len()];
                for (i, x) in fields {
                    out[*i as usize] = Some(self.eval(f, *x)?);
                }
                let mut done = Vec::with_capacity(out.len());
                for (i, v) in out.into_iter().enumerate() {
                    done.push(match v {
                        Some(v) => v,
                        None => self.default_of(*adt, *variant, i as u32)?,
                    });
                }
                Ok(Value::Enum(Variant { adt: *adt, name: info.name, fields: Some(Rc::new(done)) }))
            }
            Node::Field(b, name, nat) => {
                if let Some(v) = self.quick_field(f, *b, *name) {
                    return Ok(v);
                }
                let v = self.eval(f, *b)?;
                self.where_ = f.spans[n as usize];
                self.field(f, v, *name, *nat)
            }
            Node::Index(b, i) => {
                if let Some(v) = self.quick_index(f, *b, *i)? {
                    return Ok(v);
                }
                let b = self.eval(f, *b)?;
                let i = self.eval(f, *i)?;
                self.where_ = f.spans[n as usize];
                self.index(b, i)
            }
            Node::Range(lo, hi, inclusive) => {
                let lo = lo.map_or(Ok(Value::Unit), |x| self.eval(f, x))?;
                let hi = hi.map_or(Ok(Value::Unit), |x| self.eval(f, x))?;
                Ok(Value::Struct(Rc::new(Record { adt: AdtId::RANGE, fields: vec![lo, hi, Value::Bool(*inclusive)] })))
            }
            Node::Function(lazy) => {
                let g = match lazy.func.get() {
                    Some(f) => f.clone(),
                    None => self.function(lazy.item),
                };
                Ok(Value::Func(lazy.func.get_or_init(|| g).clone()))
            }
            Node::Call(lazy, args) => {
                let func = match lazy.func.get() {
                    Some(f) => f.clone(),
                    None => {
                        if self.is_constant(lazy.item) {
                            return self.constant(lazy.item);
                        }
                        let g = self.function(lazy.item);
                        lazy.func.get_or_init(|| g).clone()
                    }
                };
                self.call_nodes(f, &Value::Func(func), None, args)
            }
            Node::CallValue(c, args) => {
                let c = self.eval(f, *c)?;
                self.call_nodes(f, &c, None, args)
            }
            Node::Method { recv, name, nat, args } => self.method(f, n, *recv, *name, *nat, args),
            Node::Static { ty, name, nat, args } => self.static_method(f, n, *ty, *name, *nat, args),
            Node::Service { item, name, args } => {
                let Some(at) = self.services.iter().rposition(|s| s.0 == *item) else {
                    let service = self.world.item(*item).name.sym;
                    return self.trapped(format!("macros are pure: the service `{service}` is not available"));
                };
                let handler = std::mem::replace(&mut self.services[at].1, Value::Unit);
                let func = match self.find_method(&handler, *name) {
                    Some(m) => m,
                    None => match self.world.trait_method(*item, *name, 0) {
                        Some(m) => m,
                        None => return self.trapped(format!("the handler has no method `{name}`")),
                    },
                };
                let func = self.function(func);
                let base = self.stack.len();
                self.stack.push(handler);
                let vals = self.arguments(f, args)?;
                let given = vals.len() + 1;
                self.stack.extend(vals);
                let r = self.invoke(&func, u32::MAX, base, given);
                self.services[at].1 = std::mem::replace(&mut self.stack[base], Value::Unit);
                self.stack.truncate(base);
                r
            }
            Node::Block { stmts, tail, scoped } => {
                if *scoped {
                    return self.scoped_block(f, stmts, *tail);
                }
                for s in stmts {
                    self.stmt(f, s, &mut vec![])?;
                }
                tail.map_or(Ok(Value::Unit), |t| self.eval(f, t))
            }
            Node::If(c, t, e) => {
                if self.truth(f, *c)? {
                    let v = self.eval(f, *t)?;
                    Ok(if e.is_some() { v } else { Value::Unit })
                } else {
                    e.map_or(Ok(Value::Unit), |e| self.eval(f, e))
                }
            }
            Node::Match(s, arms, lends) => {
                let place = if *lends { self.place(f, *s)? } else { None };
                let v = match &place {
                    Some(p) => self.seen(p)?,
                    None => self.eval(f, *s)?,
                };
                match self.select(f, &v, arms, place.as_ref())? {
                    Some(v) => Ok(v),
                    None => {
                        self.where_ = f.spans[n as usize];
                        let shown = self.debug(&v);
                        self.trapped(format!("no arm matches {shown}"))
                    }
                }
            }
            Node::Loop(l, b) => loop {
                match self.eval(f, *b) {
                    Ok(_) => {}
                    Err(Ctl::Continue(x)) if x == *l => {}
                    Err(Ctl::Break(x)) if x == *l => return Ok(self.take_carry()),
                    Err(c) => return Err(c),
                }
            },
            Node::While(l, c, b) => {
                while self.truth(f, *c)? {
                    match self.eval(f, *b) {
                        Ok(_) => {}
                        Err(Ctl::Continue(x)) if x == *l => {}
                        Err(Ctl::Break(x)) if x == *l => {
                            self.carry = Value::Unit;
                            break;
                        }
                        Err(c) => return Err(c),
                    }
                }
                Ok(Value::Unit)
            }
            Node::ForMut(l, p, it, b) => self.for_each_place(f, *l, p, *it, *b),
            Node::For(l, p, it, b) => self.for_loop(f, *l, p, *it, *b),
            Node::Break(l, v) => {
                self.carry = v.map_or(Ok(Value::Unit), |v| self.eval(f, v))?;
                Err(Ctl::Break(*l))
            }
            Node::Continue(l) => Err(Ctl::Continue(*l)),
            Node::Return(v) => {
                self.carry = v.map_or(Ok(Value::Unit), |v| self.eval(f, v))?;
                Err(Ctl::Return)
            }
            Node::Fail(v) => {
                self.carry = self.eval(f, *v)?;
                Err(Ctl::Fail)
            }
            Node::Yield(v) => {
                let v = self.eval(f, *v)?;
                self.charge(24)?;
                let Some(s) = self.sinks.last_mut() else { return self.trapped("`yield` outside of a generator") };
                s.out.push(v);
                if s.out.len() >= s.limit { Err(Ctl::Enough) } else { Ok(Value::Unit) }
            }
            Node::Propagate(x) => {
                self.fallible = false;
                let v = self.eval(f, *x)?;
                if self.fallible && self.is_call(f, *x) {
                    return Ok(v);
                }
                match self.unwrap(v) {
                    Ok(v) => Ok(v),
                    Err(Some(e)) if f.fails => self.fail_with(e),
                    Err(Some(e)) => {
                        self.carry = Value::Enum(Variant { adt: AdtId::RESULT, name: Symbol::intern("Err"), fields: Some(Rc::new(vec![e])) });
                        Err(Ctl::Return)
                    }
                    Err(None) => {
                        self.carry = Value::none();
                        Err(Ctl::Return)
                    }
                }
            }
            Node::ToResult(x) => {
                let (name, v) = match self.eval(f, *x) {
                    Ok(v) => (sym::OK, v),
                    Err(Ctl::Fail) => (Symbol::intern("Err"), self.take_carry()),
                    Err(c) => return Err(c),
                };
                Ok(Value::Enum(Variant { adt: AdtId::RESULT, name, fields: Some(Rc::new(vec![v])) }))
            }
            Node::Catch(x, arms) => {
                self.fallible = false;
                let error = match self.eval(f, *x) {
                    Ok(v) if self.fallible && self.is_call(f, *x) => return Ok(v),
                    Ok(v) => match self.unwrap(v) {
                        Ok(v) => return Ok(v),
                        Err(e) => e.unwrap_or(Value::Unit),
                    },
                    Err(Ctl::Fail) => self.take_carry(),
                    Err(c) => return Err(c),
                };
                match self.select(f, &error, arms, None)? {
                    Some(v) => Ok(v),
                    None => {
                        let shown = self.debug(&error);
                        self.trapped(format!("no `catch` arm matches {shown}"))
                    }
                }
            }
            Node::Else(x, b) => {
                self.fallible = false;
                match self.eval(f, *x) {
                    Ok(v) if self.fallible && self.is_call(f, *x) => Ok(v),
                    Ok(v) => match self.unwrap(v) {
                        Ok(v) => Ok(v),
                        Err(_) => self.eval(f, *b),
                    },
                    Err(Ctl::Fail) => {
                        self.carry = Value::Unit;
                        self.eval(f, *b)
                    }
                    Err(c) => Err(c),
                }
            }
            Node::Is(x, p, lends) => {
                let place = if *lends { self.place(f, *x)? } else { None };
                let v = match &place {
                    Some(p) => self.seen(p)?,
                    None => self.eval(f, *x)?,
                };
                Ok(Value::Bool(self.bind_at(p, v, place.as_ref())?))
            }
            Node::Cast(x, t) => {
                let v = self.eval(f, *x)?;
                self.cast(v, t)
            }
            Node::Coerce(x, t) => {
                let v = self.eval(f, *x)?;
                self.where_ = f.spans[n as usize];
                self.coerce(v, t)
            }
            Node::Assign(op, p, v) => {
                let v = match (&f.nodes[*p as usize], &f.nodes[*v as usize]) {
                    (Node::Local(s), Node::Binary(BinOp::Add, a, b)) if op.is_none() && matches!(f.nodes[*a as usize], Node::Local(x) if x == *s) => {
                        let x = self.eval(f, *a)?;
                        let y = self.eval(f, *b)?;
                        self.where_ = f.spans[*v as usize];
                        self.extended(*s, x, y)?
                    }
                    _ => self.eval(f, *v)?,
                };
                self.where_ = f.spans[n as usize];
                self.assign(f, *op, *p, v)?;
                Ok(Value::Unit)
            }
            Node::Closure { func, captures, owned } => {
                let mut captured = Vec::with_capacity(captures.len());
                for (n, slot) in captures {
                    captured.push((*slot, self.eval(f, *n)?));
                }
                let (frame, serial) = if *owned { (u32::MAX, 0) } else { (self.frames.len() as u32 - 1, self.frames.last().unwrap().serial) };
                Ok(Value::Closure(Rc::new(Closure { func: func.clone(), frame, serial, captured })))
            }
            Node::Quote(ops) => {
                let mut out = vec![];
                self.quote(f, ops, &mut out)?;
                self.charge(out.len() * 24 + 24)?;
                let c = self.within_limits(Code::new(out))?;
                Ok(Value::Code(c))
            }
            Node::Assert(c, text) => {
                if self.truth(f, *c)? {
                    return Ok(Value::Unit);
                }
                self.where_ = f.spans[n as usize];
                self.trapped(format!("assertion failed: {text}"))
            }
            Node::Trap(m) => self.trapped(m.clone()),
            Node::Unknown(m) => self.trapped(m.clone()).map_err(|_: Ctl| Ctl::Unknown),
            Node::Nowhere => self.trapped("`_` has no value"),
        }
    }

    fn is_call(&self, f: &Rc<Func>, n: N) -> bool {
        matches!(f.nodes[n as usize], Node::Call(..) | Node::CallValue(..) | Node::Method { .. } | Node::Static { .. } | Node::Service { .. })
    }
    fn is_constant(&self, r: ItemRef) -> bool {
        matches!(self.world.item(r).kind, dream_ast::ItemKind::Const { .. })
    }
    fn unwrap(&mut self, v: Value) -> Result<Value, Option<Value>> {
        match v {
            Value::Enum(e) if e.adt == AdtId::OPTION => match e.fields {
                Some(p) => Ok(p[0].clone()),
                None => Err(None),
            },
            Value::Enum(e) if e.adt == AdtId::RESULT => {
                let p = e.fields.map_or(Value::Unit, |p| p[0].clone());
                if e.name == sym::OK { Ok(p) } else { Err(Some(p)) }
            }
            v => Ok(v),
        }
    }
    fn bind_all(&mut self, ps: &[Pt], fields: &[Value], at: Option<&Place>) -> R<bool> {
        let Some(order) = bind_order(ps, fields.len()) else { return Ok(false) };
        for (i, p) in order {
            if !self.bind_at(p, fields[i].clone(), at.map(|p| p.part(i)).as_ref())? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn select(&mut self, f: &Rc<Func>, v: &Value, arms: &[ArmN], place: Option<&Place>) -> R<Option<Value>> {
        for a in arms {
            if self.bind_at(&a.pat, v.clone(), place)? {
                if let Some(g) = a.guard
                    && !self.truth(f, g)?
                {
                    continue;
                }
                return self.eval(f, a.body).map(Some);
            }
        }
        Ok(None)
    }
    fn scoped_block(&mut self, f: &Rc<Func>, stmts: &[Stm], tail: Option<N>) -> R<Value> {
        let mut defers = vec![];
        let depth = self.services.len();
        let mut r = Ok(Value::Unit);
        for s in stmts {
            if let Err(c) = self.stmt(f, s, &mut defers) {
                r = Err(c);
                break;
            }
        }
        if let (Ok(_), Some(t)) = (&r, tail) {
            r = self.eval(f, t);
        }
        for d in defers.into_iter().rev() {
            if matches!(r, Err(Ctl::Trap | Ctl::Enough | Ctl::Unknown)) {
                break;
            }
            let carry = self.take_carry();
            self.eval(f, d)?;
            self.carry = carry;
        }
        self.services.truncate(depth);
        r
    }
    fn stmt(&mut self, f: &Rc<Func>, s: &Stm, defers: &mut Vec<N>) -> R<()> {
        match s {
            Stm::Local(slot, init) => {
                let v = self.eval(f, *init)?;
                let b = self.base();
                self.stack[b + *slot as usize] = v;
            }
            Stm::Let { pat, init, els, lends } => {
                let Some(init) = init else { return Ok(()) };
                let place = if *lends { self.place(f, *init)? } else { None };
                if place.is_none() && *lends && matches!(pat, Pt::Bind(..)) {
                    return self.trapped("`mut` lends a place that exists, and this is a value of its own");
                }
                let first = match &place {
                    Some(p) => self.seen(p),
                    None => self.eval(f, *init),
                };
                let v = match first {
                    Err(Ctl::Fail) if els.is_some() => {
                        self.carry = Value::Unit;
                        self.eval(f, els.unwrap())?;
                        return self.trapped("the `else` of a `let` must leave the block");
                    }
                    v => v?,
                };
                let v = match v {
                    Value::Enum(e) if els.is_some() && place.is_none() && e.adt == AdtId::OPTION && !names_option(pat) => e.fields.as_ref().map(|p| p[0].clone()),
                    v => Some(v),
                };
                if !v.map_or(Ok(false), |v| self.bind_at(pat, v, place.as_ref()))? {
                    match els {
                        Some(e) => {
                            self.eval(f, *e)?;
                            return self.trapped("the `else` of a `let` must leave the block");
                        }
                        None => return self.trapped("the value does not match this pattern"),
                    }
                }
            }
            Stm::Expr(e) => {
                self.eval(f, *e)?;
            }
            Stm::Provide(item, v) => {
                let v = self.eval(f, *v)?;
                self.services.push((*item, v));
            }
            Stm::Defer(e) => defers.push(*e),
        }
        Ok(())
    }
    fn for_loop(&mut self, f: &Rc<Func>, l: u32, p: &Pt, it: N, b: N) -> R<Value> {
        let source = self.eval(f, it)?;
        let it = match source {
            Value::List(l) => IterState::List(l, 0),
            Value::Iter(i) => {
                loop {
                    let Some(v) = self.advance(&i)? else { return Ok(Value::Unit) };
                    if !self.iteration(f, l, p, v, b)? {
                        return Ok(Value::Unit);
                    }
                }
            }
            v => match self.iterate(v)? {
                Value::Iter(i) => Rc::try_unwrap(i).map(RefCell::into_inner).unwrap_or(IterState::Empty),
                _ => unreachable!(),
            },
        };
        let mut it = it;
        while let Some(v) = self.step(&mut it)? {
            if !self.iteration(f, l, p, v, b)? {
                break;
            }
        }
        Ok(Value::Unit)
    }
    fn for_each_place(&mut self, f: &Rc<Func>, l: u32, p: &Pt, list: N, b: N) -> R<Value> {
        let (Some(at), Pt::Bind(slot, None)) = (self.place(f, list)?, p) else {
            return self.trapped("`for .. in mut` needs a variable and a list it can change at compile time");
        };
        let whole = self.lift(&at)?;
        let Value::List(mut items) = whole else {
            let what = whole.describe();
            return self.trapped(format!("`for .. in mut` works on lists at compile time, not on {what}"));
        };
        let slot = self.base() + *slot as usize;
        let mut result = Ok(());
        for i in 0..items.len() {
            let v = std::mem::replace(&mut items.owned()[i], Value::Unit);
            let more = self.iteration(f, l, p, v, b);
            items.owned()[i] = std::mem::replace(&mut self.stack[slot], Value::Unit);
            match more {
                Ok(true) => {}
                Ok(false) => break,
                Err(c) => {
                    result = Err(c);
                    break;
                }
            }
        }
        self.put(&at, Value::List(items))?;
        result.map(|()| Value::Unit)
    }
    fn iteration(&mut self, f: &Rc<Func>, l: u32, p: &Pt, v: Value, b: N) -> R<bool> {
        if let Pt::Bind(s, None) = p {
            let base = self.base();
            self.stack[base + *s as usize] = v;
        } else if !self.bind(p, v)? {
            return self.trapped("the element does not match the loop's pattern");
        }
        match self.eval(f, b) {
            Ok(_) => Ok(true),
            Err(Ctl::Continue(x)) if x == l => Ok(true),
            Err(Ctl::Break(x)) if x == l => {
                self.carry = Value::Unit;
                Ok(false)
            }
            Err(c) => Err(c),
        }
    }

    pub fn bind(&mut self, p: &Pt, v: Value) -> R<bool> {
        self.bind_at(p, v, None)
    }
    fn bind_at(&mut self, p: &Pt, v: Value, at: Option<&Place>) -> R<bool> {
        let part = |i: usize| at.map(|p| p.part(i));
        Ok(match p {
            Pt::Wild => true,
            Pt::Bind(s, sub) => {
                let b = self.base();
                let named = |v: Value| at.map_or(v, |p| Value::At(Rc::new(p.clone())));
                match sub {
                    None => {
                        self.stack[b + *s as usize] = named(v);
                        true
                    }
                    Some(q) => {
                        self.stack[b + *s as usize] = named(v.clone());
                        self.bind_at(q, v, at)?
                    }
                }
            }
            Pt::Const(c) => self.equal(c, &v)?,
            Pt::Range(lo, hi, inclusive) => {
                let above = match lo {
                    Some(l) => self.compare(&v, l)? != std::cmp::Ordering::Less,
                    None => true,
                };
                above
                    && match hi {
                        Some(h) => match self.compare(&v, h)? {
                            std::cmp::Ordering::Less => true,
                            std::cmp::Ordering::Equal => *inclusive,
                            _ => false,
                        },
                        None => true,
                    }
            }
            Pt::Tuple(ps) => {
                let Value::Tuple(vs) = &v else { return Ok(false) };
                let vs = vs.clone();
                self.bind_all(ps, &vs, at)?
            }
            Pt::Seq(before, rest, after) => {
                let tokens = if let Value::Tokens(t) = &v { Some(t.clone()) } else { None };
                let l = match v {
                    Value::Tokens(t) => List::new(t.items().iter().map(|t| Value::Token(Rc::new(*t))).collect()),
                    Value::List(l) => l,
                    Value::Iter(i) => {
                        let mut out = vec![];
                        while out.len() <= before.len() + after.len() || rest.is_some() {
                            match self.advance(&i)? {
                                Some(v) => out.push(v),
                                None => break,
                            }
                        }
                        List::new(out)
                    }
                    _ => return Ok(false),
                };
                let n = l.len();
                if n < before.len() + after.len() || rest.is_none() && n != before.len() {
                    return Ok(false);
                }
                for (i, p) in before.iter().enumerate() {
                    if !self.bind_at(p, l.items()[i].clone(), part(i).as_ref())? {
                        return Ok(false);
                    }
                }
                for (i, p) in after.iter().enumerate() {
                    if !self.bind_at(p, l.items()[n - after.len() + i].clone(), part(n - after.len() + i).as_ref())? {
                        return Ok(false);
                    }
                }
                match rest {
                    Some(p) => {
                        let (from, to) = (before.len(), n - after.len());
                        let within = at.map(|p| p.step(Step::Index(range_between(from, to))));
                        self.bind_at(p, tokens.map_or_else(|| Value::List(l.sub(from, to)), |t| Value::Tokens(t.sub(from, to))), within.as_ref())?
                    }
                    None => true,
                }
            }
            Pt::Name(name, ps) => {
                let fields = match &v {
                    Value::Enum(e) if e.name == *name => e.fields.clone(),
                    Value::Struct(r) if self.world.adt(r.adt).name == *name => {
                        let r = r.clone();
                        return if ps.is_empty() { Ok(true) } else { self.bind_all(ps, &r.fields, at) };
                    }
                    _ => return Ok(false),
                };
                if ps.is_empty() {
                    return Ok(true);
                }
                let Some(fields) = fields else { return Ok(false) };
                self.bind_all(ps, &fields, at)?
            }
            Pt::Record(name, ps) => {
                let (names, fields) = match &v {
                    Value::Enum(e) if e.name == *name => {
                        let a = self.world.adt(e.adt);
                        let Some(i) = a.variant(e.name) else { return Ok(false) };
                        (&a.variants[i].names, e.fields.as_ref().map(|f| f[..].to_vec()).unwrap_or_default())
                    }
                    Value::Struct(r) if self.world.adt(r.adt).name == *name || *name == sym::SELF_TYPE => (&self.world.adt(r.adt).variants[0].names, r.fields.clone()),
                    _ => return Ok(false),
                };
                for (n, p) in ps {
                    let Some(i) = names.iter().position(|x| x == n) else {
                        return self.trapped(format!("`{name}` has no field `{n}`"));
                    };
                    if !self.bind_at(p, fields[i].clone(), part(i).as_ref())? {
                        return Ok(false);
                    }
                }
                true
            }
            Pt::Or(ps) => {
                for p in ps {
                    if self.bind_at(p, v.clone(), at)? {
                        return Ok(true);
                    }
                }
                false
            }
        })
    }

    fn assign(&mut self, f: &Rc<Func>, op: Option<BinOp>, p: N, v: Value) -> R<()> {
        if let Node::Local(s) = f.nodes[p as usize]
            && let at = self.base() + s as usize
            && !matches!(self.stack[at], Value::At(_))
        {
            let new = match op {
                None => self.retype(at, v)?,
                Some(op) => {
                    let old = std::mem::replace(&mut self.stack[at], Value::Unit);
                    self.binary(op, old, v)?
                }
            };
            self.stack[at] = new;
            return Ok(());
        }
        if let (Node::Nowhere, None) = (&f.nodes[p as usize], op) {
            return Ok(());
        }
        if let (Node::Tuple(parts), Value::Tuple(values), None) = (&f.nodes[p as usize], &v, op)
            && parts.len() == values.len()
        {
            for (p, v) in parts.iter().zip(values.iter()) {
                self.assign(f, None, *p, v.clone())?;
            }
            return Ok(());
        }
        let Some(place) = self.place(f, p)? else { return self.trapped("this cannot be assigned to") };
        if let (Some(Step::Index(k)), None) = (place.path.last(), op)
            && !matches!(k, Value::Struct(_))
        {
            let k = k.clone();
            let holder = self.peek(&place, 1)?;
            if matches!(holder, Value::Map(_)) {
                drop(holder);
                let key = self.key(&k)?;
                self.charge(MAP_ENTRY)?;
                let q = Place { root: place.root, path: place.path.into_iter().rev().skip(1).collect::<Vec<_>>().into_iter().rev().collect() };
                if let Value::Map(m) = self.walk(&q)? {
                    Rc::make_mut(m).insert(key, k, v);
                }
                return Ok(());
            }
        }
        let new = match op {
            None => {
                let old = if Self::split_range(&place).is_some() { Value::Unit } else { self.walk(&place)?.clone() };
                match (&old, &v) {
                    (Value::Int(a), Value::Int(b)) if b.ty == IntTy::Lit && a.ty != IntTy::Lit => self.coerce(v, &TyLite::Int(a.ty))?,
                    _ => v,
                }
            }
            Some(op) => {
                let old = self.lift(&place)?;
                self.binary(op, old, v)?
            }
        };
        self.put(&place, new)
    }
    fn extended(&mut self, slot: u32, x: Value, y: Value) -> R<Value> {
        let at = self.base() + slot as usize;
        if let (Value::Code(x), Value::Code(kept)) = (&x, &mut self.stack[at])
            && Rc::ptr_eq(&x.rc, &kept.rc)
        {
            *kept = Code::default();
        }
        self.binary(BinOp::Add, x, y)
    }
    fn retype(&mut self, at: usize, v: Value) -> R<Value> {
        match (&self.stack[at], &v) {
            (Value::Int(a), Value::Int(b)) if b.ty == IntTy::Lit && a.ty != IntTy::Lit => {
                let t = a.ty;
                self.coerce(v, &TyLite::Int(t))
            }
            _ => Ok(v),
        }
    }

    fn quick_field(&self, f: &Rc<Func>, b: N, name: Symbol) -> Option<Value> {
        let v = match f.nodes[b as usize] {
            Node::Local(s) => &self.stack[self.base() + s as usize],
            Node::Up(d, s) => &self.stack[self.up(d) + s as usize],
            _ => return None,
        };
        match v {
            Value::Struct(r) => self.world.adt(r.adt).field_index(name).map(|i| r.fields[i].clone()),
            _ => None,
        }
    }
    fn quick_index(&mut self, f: &Rc<Func>, b: N, i: N) -> R<Option<Value>> {
        let at = match f.nodes[b as usize] {
            Node::Local(s) => self.base() + s as usize,
            Node::Up(d, s) => self.up(d) + s as usize,
            _ => return Ok(None),
        };
        let i = self.eval(f, i)?;
        self.where_ = f.spans[b as usize];
        if let (Value::List(l), Value::Int(k)) = (&self.stack[at], &i) {
            let k = k.wide();
            if k >= 0 && k < l.len() as i128 {
                return Ok(Some(l.items()[k as usize].clone()));
            }
        }
        let v = self.stack[at].clone();
        self.index(v, i).map(Some)
    }

    fn heads_of(&self, v: &Value) -> impl Iterator<Item = Head> + use<> {
        let known = &self.world.heads();
        let heads: [Option<Head>; 2] = match v {
            Value::Struct(r) => [Some(Head::Adt(r.adt)), None],
            Value::Enum(e) => [Some(Head::Adt(e.adt)), None],
            Value::Int(i) => [Some(Head::Prim(i.ty.symbol())), None],
            Value::Float(f) => [Some(Head::Prim(f.ty.symbol())), None],
            Value::Bool(_) => [Some(Head::Prim(sym::BOOL)), None],
            Value::Char(_) => [Some(Head::Prim(sym::CHAR)), None],
            Value::Str(_) => [Some(Head::Prim(sym::STR)), Some(known.string)],
            Value::List(_) | Value::Tokens(_) => [Some(Head::Slice), Some(known.vec)],
            Value::Map(_) => [Some(known.map), None],
            Value::Set(_) => [Some(known.set), None],
            Value::Tuple(_) | Value::Unit => [Some(Head::Tuple), None],
            Value::Code(_) => [Some(known.code), None],
            Value::Token(_) => [Some(known.token), None],
            Value::Parser(_) => [Some(known.parser), None],
            Value::Type(_) => [Some(known.ty), None],
            Value::Field(_) => [Some(known.field), None],
            Value::VariantInfo(_) => [Some(known.variant), None],
            Value::Attr(_) => [Some(known.attr), None],
            Value::Item(_) => [Some(known.item), None],
            Value::Param(_) => [Some(known.param), None],
            Value::Module(_) => [Some(known.module), None],
            Value::Span(_) => [Some(known.span), None],
            Value::Func(_) | Value::Closure(_) | Value::Iter(_) | Value::At(_) => [None, None],
        };
        heads.into_iter().flatten().chain([Head::Any])
    }
    pub fn find_method(&self, v: &Value, name: Symbol) -> Option<ItemRef> {
        let runs = |r: &ItemRef| matches!(self.world.item(*r).kind, dream_ast::ItemKind::Fn(f) if !f.body_tokens.is_empty());
        for h in self.heads_of(v) {
            if let Some(m) = self.world.find_methods(h, name).iter().copied().find(runs) {
                return Some(m);
            }
        }
        let found = self.heads_of(v).find_map(|h| self.world.trait_default(h, name));
        if found.is_none() {
            self.heads_of(v).for_each(|h| self.note_in_vain(h, name));
        }
        found
    }
    fn note_in_vain(&self, head: Head, method: Symbol) {
        let Some(of) = self.world.named_head(head).map(|of| InVain { method, of }) else { return };
        if self.found_none.replace(Some(of)) != Some(of) {
            self.world.found_none(of);
        }
    }
    pub fn is_builtin(v: &Value) -> bool {
        match v {
            Value::Struct(r) => r.adt == AdtId::RANGE,
            Value::Enum(e) => e.adt == AdtId::OPTION || e.adt == AdtId::RESULT || e.adt == AdtId::ORDERING,
            _ => true,
        }
    }

    fn method(&mut self, f: &Rc<Func>, n: N, recv: N, name: Symbol, nat: Nat, args: &[ArgN]) -> R<Value> {
        let span = f.spans[n as usize];
        let (v, place) = match self.place(f, recv)? {
            Some(p) => {
                let (v, inside) = self.read(f, &p)?;
                (v, inside.then_some(p))
            }
            None => (self.eval(f, recv)?, None),
        };
        self.where_ = span;
        if matches!(name, sym::FMT | sym::DEBUG_FN)
            && args.len() == 1
            && Self::is_builtin(&v)
        {
            let mut vals = self.arguments(f, args)?;
            self.where_ = span;
            if let Value::Str(out) = &mut vals[0] {
                let mut text = String::new();
                self.format(&mut text, &v, if name == sym::FMT { "" } else { "?" })?;
                self.charge(text.len())?;
                out.edit(|x| x.push_str(&text));
                self.write_back(f, args, vals)?;
                return Ok(Value::Unit);
            }
        }
        if nat.known() && Self::is_builtin(&v) {
            if nat.mutates() && let Some(p) = &place {
                let mut vals = self.arguments(f, args)?;
                drop(v);
                self.where_ = span;
                let mut v = self.lift(p)?;
                self.fallible = false;
                let r = self.native_mut(nat, &mut v, &mut vals);
                self.put(p, v)?;
                let r = r?;
                if r.is_none() {
                    let v = self.read(f, p)?.0;
                    if let Some(r) = self.native(nat, &v, &mut vals)? {
                        return Ok(r);
                    }
                    return self.by_its_body(f, v, place, name, args, vals);
                }
                self.write_back(f, args, vals)?;
                return Ok(r.unwrap_or(Value::Unit));
            }
            let mut vals = self.arguments(f, args)?;
            self.where_ = span;
            self.fallible = false;
            if let Some(r) = self.native(nat, &v, &mut vals)? {
                return Ok(r);
            }
            if self.find_method(&v, name).is_some() {
                return self.by_its_body(f, v, place, name, args, vals);
            }
            let mut tmp = v;
            if let Some(r) = self.native_mut(nat, &mut tmp, &mut vals)? {
                return Ok(r);
            }
            return self.no_method(&tmp, name);
        }
        if let Some(m) = self.find_method(&v, name) {
            let func = self.function(m);
            if func.params.first().is_none_or(|p| p.name != sym::SELF_VALUE) {
                return self.trapped(format!("`{name}` is not a method: call it on the type"));
            }
            let mutable = func.params[0].mode == Mode::Mut;
            let recv = match place {
                Some(p) if mutable => {
                    drop(v);
                    (Value::Unit, Some(p))
                }
                _ => (v, None),
            };
            return self.call_nodes(f, &Value::Func(func), Some(recv), args);
        }
        if let Value::Struct(r) = &v
            && let Some(i) = self.world.adt(r.adt).field_index(name)
        {
            let callee = r.fields[i].clone();
            return self.call_nodes(f, &callee, None, args);
        }
        let mut vals = self.arguments(f, args)?;
        self.where_ = span;
        self.fallible = false;
        match self.native(nat, &v, &mut vals)? {
            Some(r) => Ok(r),
            None => self.no_method(&v, name),
        }
    }
    fn by_its_body(&mut self, f: &Rc<Func>, v: Value, place: Option<Place>, name: Symbol, args: &[ArgN], mut vals: Vec<Value>) -> R<Value> {
        let Some(m) = self.find_method(&v, name) else { return self.no_method(&v, name) };
        let func = self.function(m);
        let changes = func.params.first().is_some_and(|p| p.mode == Mode::Mut);
        vals.insert(0, v);
        vals.truncate(func.params.len().max(1));
        for (i, p) in func.params.iter().enumerate().take(vals.len()) {
            let given = std::mem::replace(&mut vals[i], Value::Unit);
            vals[i] = self.coerce(given, &p.ty)?;
        }
        let r = self.call_value_back(&Value::Func(func), &mut vals)?;
        let v = vals.remove(0);
        if let Some(p) = place.filter(|_| changes) {
            self.put(&p, v)?;
        }
        self.write_back(f, args, vals)?;
        Ok(r)
    }
    fn no_method<T>(&mut self, v: &Value, name: Symbol) -> R<T> {
        let what = match v {
            Value::Struct(r) => format!("`{}`", self.world.adt(r.adt).name),
            Value::Enum(e) => format!("`{}`", self.world.adt(e.adt).name),
            v => v.describe().to_owned(),
        };
        let of = match v {
            Value::Int(i) => i.ty.name(),
            Value::Char(_) => "char",
            Value::Str(_) => "str",
            Value::List(_) => "Vec",
            Value::Map(_) => "Map",
            Value::Enum(e) if e.adt == AdtId::OPTION => "Option",
            _ => "",
        };
        let is_there = |m: &str| self.heads_of(v).any(|h| !self.world.find_methods(h, Symbol::intern(m)).is_empty());
        let word = vocabulary::member(of, name.as_str(), false).filter(|_| !of.is_empty());
        let instead = match word {
            Some((advice, _)) if !advice.is_empty() => format!(": {advice}"),
            Some((_, Some(m))) if m == "len" || is_there(m) => format!(": write `{m}`"),
            _ => String::new(),
        };
        self.trapped(format!("{what} has no `{name}` at compile time{instead}"))
    }
    fn write_back(&mut self, f: &Rc<Func>, args: &[ArgN], vals: Vec<Value>) -> R<()> {
        for (a, v) in args.iter().zip(vals) {
            if a.mode == Mode::Mut
                && let Some(p) = self.place(f, a.node)?
            {
                self.put(&p, v)?;
            }
        }
        Ok(())
    }
    fn static_method(&mut self, f: &Rc<Func>, n: N, ty: StaticTy, name: Symbol, nat: Nat, args: &[ArgN]) -> R<Value> {
        let head = ty.head(self.world);
        let runs = |r: &ItemRef| matches!(self.world.item(*r).kind, dream_ast::ItemKind::Fn(f) if !f.body_tokens.is_empty());
        if let StaticTy::Adt(a) = ty
            && !(a.0 <= 2)
            && let Some(m) = self.world.find_methods(Head::Adt(a), name).iter().copied().find(runs)
        {
            let func = self.function(m);
            return self.call_nodes(f, &Value::Func(func), None, args);
        }
        head.into_iter().for_each(|h| self.note_in_vain(h, name));
        let mut vals = self.arguments(f, args)?;
        self.where_ = f.spans[n as usize];
        self.fallible = false;
        if let Some(r) = self.native_static(ty, nat, &mut vals)? {
            self.write_back(f, args, vals)?;
            return Ok(r);
        }
        let found = head.and_then(|h| self.world.find_methods(h, name).iter().copied().find(runs).or_else(|| self.world.trait_default(h, name)));
        if let Some(m) = found {
            let func = self.function(m);
            return self.call(&func, vals);
        }
        if let Some(h) = head
            && let Some(c) = self.world.find_methods(h, name).iter().copied().find(|r| self.is_constant(*r))
        {
            return self.constant(c);
        }
        if !vals.is_empty() && ty != StaticTy::None {
            let v = vals.remove(0);
            if let Some(r) = self.native(nat, &v, &mut vals)? {
                return Ok(r);
            }
        }
        self.trapped(format!("`{}{name}` is not available at compile time", ty.prefix(self.world)))
    }

    pub fn field(&mut self, _f: &Rc<Func>, v: Value, name: Symbol, nat: Nat) -> R<Value> {
        match &v {
            Value::Struct(r) => {
                if let Some(i) = self.world.adt(r.adt).field_index(name) {
                    return Ok(r.fields[i].clone());
                }
            }
            Value::Tuple(l) => {
                if let Some(v) = name.as_str().parse::<usize>().ok().and_then(|i| l.get(i)) {
                    return Ok(v.clone());
                }
            }
            _ => {}
        }
        if let Some(v) = self.reflected(&v, name) {
            return Ok(v);
        }
        self.fallible = false;
        if !Self::is_builtin(&v)
            && let Some(m) = self.find_method(&v, name)
        {
            let func = self.function(m);
            return self.call(&func, vec![v]);
        }
        if let Some(r) = self.native(nat, &v, &mut vec![])? {
            return Ok(r);
        }
        if let Some(m) = self.find_method(&v, name) {
            let func = self.function(m);
            return self.call(&func, vec![v]);
        }
        self.no_method(&v, name)
    }

    pub fn size(&mut self, v: &Value) -> R<usize> {
        match v {
            Value::Int(i) if i.wide() >= 0 && i.wide() < 1 << 40 => Ok(i.bits as usize),
            v => {
                let shown = self.debug(v);
                self.trapped(format!("{shown} is not a valid size or index"))
            }
        }
    }
    pub fn index(&mut self, v: Value, i: Value) -> R<Value> {
        if let Value::Struct(r) = &i
            && r.adt == AdtId::RANGE
        {
            let len = match &v {
                Value::List(l) => l.len(),
                Value::Str(s) => s.len(),
                Value::Tokens(t) => t.items().len(),
                _ => return self.trapped(format!("{} cannot be sliced", v.describe())),
            };
            let Some((lo, hi)) = self.range_of(r, len) else {
                let shown = self.debug(&i);
                return self.trapped(format!("the range {shown} is out of bounds for a length of {len}"));
            };
            return Ok(match v {
                Value::List(l) => Value::List(l.sub(lo, hi)),
                Value::Str(s) => {
                    if !s.as_str().is_char_boundary(lo) || !s.as_str().is_char_boundary(hi) {
                        return self.trapped("this slice cuts a character in two");
                    }
                    Value::Str(s.sub(lo, hi))
                }
                Value::Tokens(t) => Value::Tokens(t.sub(lo, hi)),
                _ => unreachable!(),
            });
        }
        if let Value::Map(m) = &v {
            let k = self.key(&i)?;
            return match m.get(&k) {
                Some(v) => Ok(v.clone()),
                None => {
                    let shown = self.debug(&i);
                    self.trapped(format!("the map has no key {shown}"))
                }
            };
        }
        let at = self.size(&i)?;
        let found = match &v {
            Value::List(l) => l.items().get(at).cloned(),
            Value::Str(s) => s.as_str().as_bytes().get(at).map(|b| Value::typed(*b as i128, IntTy::U8)),
            Value::Tokens(t) => t.items().get(at).map(|t| Value::Token(Rc::new(*t))),
            _ => return self.trapped(format!("{} cannot be indexed", v.describe())),
        };
        match found {
            Some(v) => Ok(v),
            None => self.trapped(format!("index {at} is out of bounds")),
        }
    }
}

fn kind_of(v: &Value) -> TyLite {
    match v {
        Value::Int(i) if i.ty != IntTy::Lit => TyLite::Int(i.ty),
        Value::Float(f) if f.ty != FloatTy::Lit => TyLite::Float(f.ty),
        Value::Tuple(vs) => TyLite::Tuple(Rc::new(vs.iter().map(kind_of).collect())),
        Value::List(l) => l.items().first().map_or(TyLite::Any, |x| TyLite::List(Rc::new(kind_of(x)))),
        _ => TyLite::Any,
    }
}
fn both(a: TyLite, b: TyLite) -> TyLite {
    match (a, b) {
        (TyLite::Any, t) | (t, TyLite::Any) => t,
        (TyLite::List(x), TyLite::List(y)) => TyLite::List(Rc::new(both(TyLite::clone(&x), TyLite::clone(&y)))),
        (TyLite::Tuple(x), TyLite::Tuple(y)) if x.len() == y.len() => TyLite::Tuple(Rc::new(x.iter().zip(y.iter()).map(|(p, q)| both(p.clone(), q.clone())).collect())),
        (t, _) => t,
    }
}

fn bind_order(ps: &[Pt], fields: usize) -> Option<impl Iterator<Item = (usize, &Pt)>> {
    let rest = ps.iter().position(|p| matches!(p, Pt::Range(None, None, _)));
    let fits = if rest.is_some() { ps.len() <= fields + 1 } else { ps.len() == fields };
    let shift = (fields + 1).wrapping_sub(ps.len());
    fits.then(|| ps.iter().enumerate().filter(move |(i, _)| Some(*i) != rest).map(move |(i, p)| (if rest.is_some_and(|r| i > r) { i + shift - 1 } else { i }, p)))
}

fn names_option(p: &Pt) -> bool {
    match p {
        Pt::Name(n, _) => matches!(*n, sym::SOME | sym::NONE),
        Pt::Bind(_, Some(p)) => names_option(p),
        Pt::Or(ps) => ps.iter().any(names_option),
        _ => false,
    }
}
