use crate::bits::{Bits, signed, whole};
use dream_base::FxHashMap;

pub type Kind = u32;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Shape {
    Void,
    Real,
    Int(u32),
    Pointer(Kind, u32),
    Vector(u32, Kind),
    List(u32, Kind),
    Struct(String, Vec<Kind>),
    Function(Kind, Vec<Kind>),
    Metadata,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum V {
    Global(u32),
    Func(u32),
    Const(u32),
    Made(u32),
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Known {
    Undef,
    Null,
    Int(i64),
    Real(u32),
    List(Vec<V>),
}

#[derive(Clone, Copy)]
pub enum Does {
    Nothing,
    Reads,
    Any,
    Meets,
}

struct Declared {
    name: String,
    of: Kind,
    does: Option<Does>,
}

struct Global {
    name: String,
    of: Kind,
    space: u32,
    first: Option<V>,
}

#[derive(Clone, Copy)]
pub enum O {
    Is(u64),
    Rel(V),
    Whole(V),
    Fixed(V),
    Turned(V),
}

pub struct Order {
    code: u64,
    all: Vec<O>,
    gives: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Note {
    Text(String),
    Value(Kind, V),
    Either(Kind, V, V, u32),
    List(Vec<Option<u32>>),
}

#[derive(Default)]
pub struct Turns {
    pub places: Vec<(u32, u32)>,
    pub by: u32,
}

#[derive(Default)]
pub struct Module {
    shapes: Vec<Shape>,
    shape_of: FxHashMap<Shape, Kind>,
    globals: Vec<Global>,
    functions: Vec<Declared>,
    function_of: FxHashMap<String, u32>,
    known: Vec<(Kind, Known)>,
    known_as: FxHashMap<(Kind, Known), u32>,
    kinds: Vec<Kind>,
    notes: Vec<Note>,
    note_of: FxHashMap<Note, u32>,
    named: Vec<(String, u32)>,
    pub blocks: Vec<Vec<Order>>,
}

const TRIPLE: &str = "dxil-ms-dx";
const LAYOUT: &str = "e-m:e-p:32:32-i1:32-i8:32-i16:32-i32:32-i64:64-f16:32-f32:32-f64:64-n8:16:32:64";

const PARAMETER_ATTRIBUTES: u64 = 9;
const ATTRIBUTE_GROUPS: u64 = 10;
const NODUPLICATE: u64 = 12;
const NOUNWIND: u64 = 18;
const READNONE: u64 = 20;
const READONLY: u64 = 21;

impl Module {
    pub fn kind(&mut self, s: Shape) -> Kind {
        if let Some(k) = self.shape_of.get(&s) {
            return *k;
        }
        self.shapes.push(s.clone());
        let k = self.shapes.len() as u32 - 1;
        self.shape_of.insert(s, k);
        k
    }
    pub fn int(&mut self, bits: u32) -> Kind {
        self.kind(Shape::Int(bits))
    }
    pub fn real(&mut self) -> Kind {
        self.kind(Shape::Real)
    }
    pub fn pointer(&mut self, to: Kind, space: u32) -> Kind {
        self.kind(Shape::Pointer(to, space))
    }
    pub fn record(&mut self, name: &str, all: Vec<Kind>) -> Kind {
        self.kind(Shape::Struct(name.into(), all))
    }
    pub fn global(&mut self, name: &str, of: Kind, space: u32, first: Option<V>) -> V {
        self.globals.push(Global { name: name.into(), of, space, first });
        V::Global(self.globals.len() as u32 - 1)
    }
    pub fn function(&mut self, name: &str, of: Kind, does: Option<Does>) -> V {
        if let Some(k) = self.function_of.get(name) {
            return V::Func(*k);
        }
        self.functions.push(Declared { name: name.into(), of, does });
        let k = self.functions.len() as u32 - 1;
        self.function_of.insert(name.into(), k);
        V::Func(k)
    }
    fn constant(&mut self, kind: Kind, k: Known) -> V {
        let key = (kind, k);
        if let Some(at) = self.known_as.get(&key) {
            return V::Const(*at);
        }
        self.known.push(key.clone());
        let at = self.known.len() as u32 - 1;
        self.known_as.insert(key, at);
        V::Const(at)
    }
    pub fn undef(&mut self, kind: Kind) -> V {
        self.constant(kind, Known::Undef)
    }
    pub fn whole(&mut self, bits: u32, k: i64) -> V {
        let kind = self.int(bits);
        self.constant(kind, if k == 0 { Known::Null } else { Known::Int(k) })
    }
    pub fn word(&mut self, k: u32) -> V {
        self.whole(32, k as i32 as i64)
    }
    pub fn number(&mut self, bits: u32) -> V {
        let kind = self.real();
        self.constant(kind, if bits == 0 { Known::Null } else { Known::Real(bits) })
    }
    pub fn list(&mut self, kind: Kind, all: Vec<V>) -> V {
        self.constant(kind, Known::List(all))
    }
    pub fn note(&mut self, n: Note) -> u32 {
        if let Some(k) = self.note_of.get(&n) {
            return *k;
        }
        self.notes.push(n.clone());
        let k = self.notes.len() as u32 - 1;
        self.note_of.insert(n, k);
        k
    }
    pub fn text(&mut self, s: &str) -> u32 {
        self.note(Note::Text(s.into()))
    }
    pub fn note_of(&mut self, bits: u32, k: i64) -> u32 {
        let v = self.whole(bits, k);
        let kind = self.int(bits);
        self.note(Note::Value(kind, v))
    }
    pub fn notes(&mut self, all: &[u32]) -> u32 {
        self.note(Note::List(all.iter().map(|k| Some(*k)).collect()))
    }
    pub fn name(&mut self, name: &str, node: u32) {
        self.named.push((name.into(), node));
    }
    pub fn order(&mut self, block: usize, code: u64, all: Vec<O>, gives: Option<Kind>) -> Option<V> {
        self.blocks[block].push(Order { code, all, gives: gives.is_some() });
        gives.map(|k| {
            self.kinds.push(k);
            V::Made(self.kinds.len() as u32 - 1)
        })
    }
    pub fn fill(&mut self, block: usize, at: usize, order: Vec<O>) {
        self.blocks[block][at].all = order;
    }
    pub fn kind_of(&mut self, v: V) -> Kind {
        match v {
            V::Global(k) => {
                let (of, space) = (self.globals[k as usize].of, self.globals[k as usize].space);
                self.pointer(of, space)
            }
            V::Func(k) => {
                let of = self.functions[k as usize].of;
                self.pointer(of, 0)
            }
            V::Const(k) => self.known[k as usize].0,
            V::Made(k) => self.kinds[k as usize],
        }
    }

    fn ready(&mut self) {
        for k in 0..self.globals.len() {
            self.kind_of(V::Global(k as u32));
        }
        for k in 0..self.functions.len() {
            self.kind_of(V::Func(k as u32));
        }
        self.kind(Shape::Metadata);
    }

    pub fn print(mut self) -> (Vec<u8>, Turns) {
        self.ready();
        let mut made = vec![0u32; self.kinds.len()];
        let mut next = 0;
        let mut own = vec![];
        for b in &self.blocks {
            for o in b {
                own.push((o.gives, next));
                next += o.gives as u32;
            }
        }
        debug_assert_eq!(next as usize, self.kinds.len());
        let mut order: Vec<u32> = (0..self.known.len() as u32).collect();
        order.sort_by_key(|k| (matches!(self.known[*k as usize].1, Known::List(_)), self.known[*k as usize].0));
        let mut place = vec![0u32; order.len()];
        order.iter().enumerate().for_each(|(at, k)| place[*k as usize] = at as u32);
        let functions = self.globals.len() as u32;
        let constants = functions + self.functions.len() as u32;
        let first = constants + self.known.len() as u32;
        made.iter_mut().enumerate().for_each(|(k, m)| *m = first + k as u32);
        let id = |v: V| -> u32 {
            match v {
                V::Global(k) => k,
                V::Func(k) => functions + k,
                V::Const(k) => constants + place[k as usize],
                V::Made(k) => made[k as usize],
            }
        };
        let mut b = Bits::start();
        b.enter(8, 3);
        b.record(1, &[1]);
        self.attributes(&mut b);
        self.print_shapes(&mut b);
        let letters = |s: &str| s.bytes().map(|c| c as u64).collect::<Vec<_>>();
        b.record(2, &letters(TRIPLE));
        b.record(3, &letters(LAYOUT));
        for g in &self.globals {
            let is_fixed = g.first.is_some() as u64;
            b.record(7, &[g.of as u64, (g.space as u64) << 2 | 2 | is_fixed, g.first.map_or(0, |v| id(v) as u64 + 1), if is_fixed != 0 { 3 } else { 0 }, 3, 0, 0, 0, is_fixed, 0, 0, 0]);
        }
        for f in &self.functions {
            let attributes = f.does.map_or(0, |d| d as u64 + 1);
            b.record(8, &[f.of as u64, 0, f.does.is_some() as u64, 0, attributes, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        }
        self.print_known(&mut b, &order, &id);
        let turns = self.print_notes(&mut b, &id);
        b.enter(14, 4);
        let names = self.globals.iter().map(|g| &g.name).chain(self.functions.iter().map(|f| &f.name));
        for (k, name) in names.enumerate() {
            let mut all = vec![k as u64];
            all.extend(letters(name));
            b.record(1, &all);
        }
        b.leave();
        b.enter(12, 4);
        b.record(1, &[self.blocks.len() as u64]);
        let mut at = own.iter();
        for block in &self.blocks {
            for o in block {
                let now = first + at.next().unwrap().1;
                let mut all = Vec::with_capacity(o.all.len());
                for x in &o.all {
                    match *x {
                        O::Is(k) => all.push(k),
                        O::Rel(v) => all.push(now.wrapping_sub(id(v)) as u64),
                        O::Whole(v) => {
                            debug_assert!(id(v) < now);
                            all.push((now - id(v)) as u64)
                        }
                        O::Fixed(v) => all.push(id(v) as u64),
                        O::Turned(v) => all.push(signed(now as i64 - id(v) as i64)),
                    }
                }
                b.record(o.code, &all);
            }
        }
        b.leave();
        b.leave();
        (b.done(), turns)
    }
    fn attributes(&self, b: &mut Bits) {
        const EACH: [&[u64]; 4] = [&[NOUNWIND, READNONE], &[NOUNWIND, READONLY], &[NOUNWIND], &[NODUPLICATE, NOUNWIND]];
        b.enter(ATTRIBUTE_GROUPS, 3);
        for (k, all) in EACH.iter().enumerate() {
            let mut own = vec![k as u64 + 1, u32::MAX as u64];
            all.iter().for_each(|a| own.extend([0, *a]));
            b.record(3, &own);
        }
        b.leave();
        b.enter(PARAMETER_ATTRIBUTES, 3);
        (1..=EACH.len() as u64).for_each(|k| b.record(2, &[k]));
        b.leave();
    }
    fn print_shapes(&self, b: &mut Bits) {
        b.enter(17, 4);
        b.record(1, &[self.shapes.len() as u64]);
        for s in &self.shapes {
            match s {
                Shape::Void => b.record(2, &[]),
                Shape::Real => b.record(3, &[]),
                Shape::Int(n) => b.record(7, &[*n as u64]),
                Shape::Pointer(to, space) => b.record(8, &[*to as u64, *space as u64]),
                Shape::Vector(n, of) => b.record(12, &[*n as u64, *of as u64]),
                Shape::List(n, of) => b.record(11, &[*n as u64, *of as u64]),
                Shape::Struct(name, all) => {
                    if !name.is_empty() {
                        b.record(19, &name.bytes().map(|c| c as u64).collect::<Vec<_>>());
                    }
                    let mut own = vec![0];
                    own.extend(all.iter().map(|k| *k as u64));
                    b.record(if name.is_empty() { 18 } else { 20 }, &own);
                }
                Shape::Function(gives, all) => {
                    let mut own = vec![0, *gives as u64];
                    own.extend(all.iter().map(|k| *k as u64));
                    b.record(21, &own);
                }
                Shape::Metadata => b.record(16, &[]),
            }
        }
        b.leave();
    }
    fn print_known(&self, b: &mut Bits, order: &[u32], id: &dyn Fn(V) -> u32) {
        if order.is_empty() {
            return;
        }
        b.enter(11, 4);
        let mut last = u32::MAX;
        for k in order {
            let (kind, known) = &self.known[*k as usize];
            if *kind != last {
                last = *kind;
                b.record(1, &[last as u64]);
            }
            match known {
                Known::Undef => b.record(3, &[]),
                Known::Null => b.record(2, &[]),
                Known::Int(k) => b.record(4, &[signed(*k)]),
                Known::Real(k) => b.record(6, &[*k as u64]),
                Known::List(all) => b.record(7, &all.iter().map(|v| id(*v) as u64).collect::<Vec<_>>()),
            }
        }
        b.leave();
    }
    fn print_notes(&self, b: &mut Bits, id: &dyn Fn(V) -> u32) -> Turns {
        let mut turns = Turns::default();
        b.enter(15, 3);
        for n in &self.notes {
            match n {
                Note::Text(s) => b.record(1, &s.bytes().map(|c| c as u64).collect::<Vec<_>>()),
                Note::Value(kind, v) => b.record(2, &[*kind as u64, id(*v) as u64]),
                Note::Either(kind, v, other, location) => {
                    turns.places.push((*location, b.record_with_a_place(2, *kind as u64, id(*v) as u64)));
                    turns.by = whole(id(*v)) ^ whole(id(*other));
                }
                Note::List(all) => b.record(3, &all.iter().map(|k| k.map_or(0, |k| k as u64 + 1)).collect::<Vec<_>>()),
            }
        }
        for (name, node) in &self.named {
            b.record(4, &name.bytes().map(|c| c as u64).collect::<Vec<_>>());
            b.record(10, &[*node as u64]);
        }
        b.leave();
        turns
    }
}
