use crate::legal::Refusal;
use crate::near::{Join, Near};
use crate::module::{Does, Kind, Module, Note, O, Shape as Of, V};
use crate::sealed::{Part, container};
use crate::shader::{Access, GIVEN_FAR, Home, How, Input, Output, Seat, Shader, Stage, no_such};
use crate::shapes::At;
use crate::needs::Unfit;
use crate::sure::{self, Fit, Whole};
use dream_base::{FxHashMap, Span};
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Fcc, Function, Inst, InstId, RmwOp, Term, Type, UnOp, Value};

mod op {
    pub const LOAD_INPUT: u32 = 4;
    pub const STORE_OUTPUT: u32 = 5;
    pub const FABS: u32 = 6;
    pub const COS: u32 = 12;
    pub const SIN: u32 = 13;
    pub const TAN: u32 = 14;
    pub const ACOS: u32 = 15;
    pub const ASIN: u32 = 16;
    pub const ATAN: u32 = 17;
    pub const COSH: u32 = 18;
    pub const SINH: u32 = 19;
    pub const TANH: u32 = 20;
    pub const EXP2: u32 = 21;
    pub const LOG2: u32 = 23;
    pub const SQRT: u32 = 24;
    pub const ROUND_EVEN: u32 = 26;
    pub const FLOOR: u32 = 27;
    pub const CEIL: u32 = 28;
    pub const TRUNC: u32 = 29;
    pub const BIT_REVERSE: u32 = 30;
    pub const COUNT_BITS: u32 = 31;
    pub const FIRST_LOW: u32 = 32;
    pub const FIRST_HIGH: u32 = 33;
    pub const FMAX: u32 = 35;
    pub const FMIN: u32 = 36;
    pub const SMAX: u32 = 37;
    pub const SMIN: u32 = 38;
    pub const UMAX: u32 = 39;
    pub const UMIN: u32 = 40;
    pub const SMUL: u32 = 41;
    pub const UMUL: u32 = 42;
    pub const FMAD: u32 = 46;
    pub const UBFE: u32 = 52;
    pub const CREATE_HANDLE: u32 = 57;
    pub const CONSTANT_LOAD: u32 = 59;
    pub const SAMPLE_LEVEL: u32 = 62;
    pub const COMPARE_LEVEL: u32 = 65;
    pub const TEXTURE_LOAD: u32 = 66;
    pub const TEXTURE_STORE: u32 = 67;
    pub const BUFFER_LOAD: u32 = 68;
    pub const BUFFER_STORE: u32 = 69;
    pub const GATHER: u32 = 73;
    pub const ATOMIC: u32 = 78;
    pub const COMPARE_EXCHANGE: u32 = 79;
    pub const BARRIER: u32 = 80;
    pub const DISCARD: u32 = 82;
    pub const DDX: u32 = 83;
    pub const DDY: u32 = 84;
    pub const THREAD_ID: u32 = 93;
    pub const GROUP_ID: u32 = 94;
    pub const LANE_ID: u32 = 96;
    pub const NEAR_LANE: u32 = 111;
    pub const NEAR_MANY: u32 = 112;
    pub const NEAR_ALL: u32 = 114;
    pub const NEAR_BALLOT: u32 = 116;
    pub const NEAR_FROM_FIRST: u32 = 118;
    pub const NEAR_FOLD: u32 = 119;
    pub const NEAR_FOLD_BITS: u32 = 120;
    pub const NEAR_BEFORE: u32 = 121;
    pub const NEAR_COUNT: u32 = 135;
}

const FAST: u64 = 31;

mod code {
    pub const BINARY: u64 = 2;
    pub const CAST: u64 = 3;
    pub const RET: u64 = 10;
    pub const BR: u64 = 11;
    pub const PHI: u64 = 16;
    pub const ALLOCA: u64 = 19;
    pub const LOAD: u64 = 20;
    pub const EXTRACT: u64 = 26;
    pub const COMPARE: u64 = 28;
    pub const SELECT: u64 = 29;
    pub const CALL: u64 = 34;
    pub const RMW: u64 = 38;
    pub const PLACE: u64 = 43;
    pub const STORE: u64 = 44;
    pub const EXCHANGE: u64 = 46;
}

const SHARED: u32 = 3;
const CLASS_SRV: usize = 0;
const CLASS_UAV: usize = 1;
const CLASS_CBV: usize = 2;
const CLASS_SAMPLER: usize = 3;
pub const PICTURES: u32 = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Bound {
    class: usize,
    space: u32,
    register: u32,
    shape: u32,
}

struct Element {
    name: &'static str,
    index: u32,
    kind: u32,
    ty: Type,
    row: u32,
    parts: u8,
    mode: u32,
    used: u8,
}

struct Writer<'a> {
    s: &'a Shader<'a>,
    fits: Whole,
    exact: bool,
    m: Module,
    ids: Vec<Option<V>>,
    near: Option<[V; 3]>,
    at: usize,
    homes_of: Vec<Option<Block>>,
    bound: Vec<Bound>,
    handles: FxHashMap<Bound, V>,
    places: FxHashMap<Home, (V, Kind)>,
    wholes: FxHashMap<usize, V>,
    rows: FxHashMap<(u32, usize), V>,
    taken: Vec<Element>,
    given: Vec<Element>,
}

pub fn repeats(_: &Inst) -> bool {
    false
}

const RAW: u32 = 11;
const PICTURE: u32 = 2;
const NUMBERS: u32 = 1 << 16 | 2;
const COMPARES: u32 = 2;
const NO_ROW: u32 = u32::MAX;
const FIRST_COPY: &str = "FIRST_COPY";
const LEVEL: u32 = 1;
const BETWEEN: u32 = 2;
const MODE_OF_ELEMENT: usize = 13;
const HEAD_OF_CODE: usize = 24;
const PARTS: usize = 5;

pub fn print(s: &Shader, exact: bool) -> Result<(Vec<u8>, Vec<u32>), Refusal> {
    let mut w = Writer { s, fits: sure::whole(s.m, s.f, Unfit::IsSomething), exact, m: Module::default(), ids: vec![None; s.f.values.len()], at: 0, homes_of: vec![None; s.f.values.len()], bound: vec![], handles: Default::default(), places: Default::default(), wholes: Default::default(), rows: Default::default(), taken: vec![], given: vec![], near: None };
    for b in s.f.blocks.ids() {
        for i in &s.f.blocks[b].insts {
            s.f.insts[*i].results().for_each(|v| w.homes_of[v.0 as usize] = Some(b));
        }
    }
    w.faces();
    let void = w.m.kind(Of::Void);
    let shape = w.m.kind(Of::Function(void, vec![]));
    let main = w.m.function("main", shape, None);
    w.body()?;
    Ok(w.sealed(main))
}

impl Writer<'_> {
    fn kind(&mut self, ty: Type) -> Kind {
        match ty {
            Type::F32 => self.m.real(),
            Type::B1 => self.m.int(1),
            _ => self.m.int(32),
        }
    }
    fn faces(&mut self) {
        let s = self.s;
        let seat = |l: &Seat| Element { name: "TEXCOORD", index: l.location, kind: 0, ty: l.ty, row: l.location + 1, parts: l.parts, mode: if l.ty == Type::F32 { BETWEEN } else { LEVEL }, used: 0 };
        let one = |name, kind, ty, row, parts, mode| Element { name, index: 0, kind, ty, row, parts, mode, used: 0 };
        match s.face.stage {
            Stage::Kernel(_) | Stage::Own => {}
            Stage::Vertex => {
                if s.takes(Input::Vertex) {
                    self.taken.push(one("SV_VertexID", 1, Type::I32, 0, 1, 0));
                }
                if s.takes(Input::Instance) {
                    let row = self.taken.len() as u32;
                    self.taken.push(one("SV_InstanceID", 2, Type::I32, row, 1, 0));
                    self.taken.push(one(FIRST_COPY, 0, Type::I32, row + 1, 1, 0));
                }
                self.given.push(one("SV_Position", 3, Type::F32, 0, 4, 4));
                self.given.extend(s.seen_out.iter().map(seat));
            }
            Stage::Fragment => {
                if (0..4).any(|k| s.takes(Input::Pixel(k))) {
                    self.taken.push(one("SV_Position", 3, Type::F32, 0, 4, 4));
                }
                self.taken.extend(s.seen_in.iter().map(seat));
                if s.takes(Input::Front) {
                    let row = s.seen_in.iter().map(|l| l.location + 2).max().unwrap_or(1);
                    self.taken.push(one("SV_IsFrontFace", 13, Type::I32, row, 1, 1));
                }
                self.given.extend(s.targets.iter().map(|l| Element { index: l.location, ..one("SV_Target", 16, l.ty, l.location, 4, 0) }));
                if s.sets_depth() {
                    self.given.push(one("SV_Depth", 17, Type::F32, NO_ROW, 1, 0));
                }
            }
        }
    }

    fn order(&mut self, code: u64, all: Vec<O>, gives: Kind) -> V {
        self.m.order(self.at, code, all, Some(gives)).unwrap()
    }
    fn act(&mut self, code: u64, all: Vec<O>) {
        self.m.order(self.at, code, all, None);
    }
    fn call(&mut self, name: &str, does: Does, gives: Kind, args: &[V]) -> Option<V> {
        let kinds: Vec<Kind> = args.iter().map(|a| self.m.kind_of(*a)).collect();
        let of = self.m.kind(Of::Function(gives, kinds));
        let f = self.m.function(name, of, Some(does));
        let mut all = vec![O::Is(does as u64 + 1), O::Is(1 << 15), O::Is(of as u64), O::Whole(f)];
        all.extend(args.iter().map(|a| O::Rel(*a)));
        let void = self.m.kind(Of::Void);
        self.m.order(self.at, code::CALL, all, (gives != void).then_some(gives))
    }
    fn ask(&mut self, name: &str, does: Does, gives: Kind, op: u32, args: &[V]) -> V {
        let mut all = vec![self.m.word(op)];
        all.extend(args);
        self.call(name, does, gives, &all).unwrap()
    }
    fn tell(&mut self, name: &str, does: Does, op: u32, args: &[V]) {
        let mut all = vec![self.m.word(op)];
        all.extend(args);
        let void = self.m.kind(Of::Void);
        self.call(name, does, void, &all);
    }
    fn unary(&mut self, op: u32, x: V) -> V {
        let real = self.m.real();
        self.ask("dx.op.unary.f32", Does::Nothing, real, op, &[x])
    }
    fn bits(&mut self, op: u32, x: V) -> V {
        let word = self.m.int(32);
        self.ask(if op == op::BIT_REVERSE { "dx.op.unary.i32" } else { "dx.op.unaryBits.i32" }, Does::Nothing, word, op, &[x])
    }
    fn either(&mut self, op: u32, x: V, y: V) -> V {
        let is_real = matches!(op, op::FMAX | op::FMIN);
        let kind = if is_real { self.m.real() } else { self.m.int(32) };
        self.ask(if is_real { "dx.op.binary.f32" } else { "dx.op.binary.i32" }, Does::Nothing, kind, op, &[x, y])
    }
    fn binary(&mut self, op: u64, x: V, y: V) -> V {
        let kind = self.m.kind_of(x);
        let mut all = vec![O::Whole(x), O::Rel(y), O::Is(op)];
        if !self.exact && kind == self.m.real() {
            all.push(O::Is(FAST));
        }
        self.order(code::BINARY, all, kind)
    }
    fn compare(&mut self, how: u64, x: V, y: V) -> V {
        let bit = self.m.int(1);
        self.order(code::COMPARE, vec![O::Whole(x), O::Rel(y), O::Is(how)], bit)
    }
    fn told_from_least(&mut self, c: V, otherwise: V) -> V {
        let is = self.is_number(otherwise, true);
        self.binary(10, c, is)
    }
    fn choose(&mut self, c: V, x: V, y: V) -> V {
        let kind = self.m.kind_of(x);
        self.order(code::SELECT, vec![O::Whole(x), O::Rel(y), O::Whole(c)], kind)
    }
    fn cast(&mut self, how: u64, x: V, to: Type) -> V {
        let to = self.kind(to);
        self.order(code::CAST, vec![O::Whole(x), O::Is(to as u64), O::Is(how)], to)
    }
    fn part(&mut self, x: V, k: u32, kind: Kind) -> V {
        self.order(code::EXTRACT, vec![O::Whole(x), O::Is(k as u64)], kind)
    }
    fn seen_as(&mut self, x: V, from: Type, to: Type) -> V {
        if from == to { x } else { self.cast(11, x, to) }
    }
    fn word_type() -> Type {
        Type::I32
    }

    fn handle(&mut self, b: Bound) -> V {
        self.handles[&b]
    }
    fn bind(&mut self, b: Bound) {
        if self.bound.contains(&b) {
            return;
        }
        let id = self.bound.iter().filter(|x| x.class == b.class).count();
        self.bound.push(b);
        let byte = self.m.int(8);
        let at = self.m.pointer(byte, 0);
        let kind = self.m.record("dx.types.Handle", vec![at]);
        let args = [self.m.whole(8, b.class as i64), self.m.word(id as u32), self.m.word(b.register), self.m.whole(1, 0)];
        let h = self.ask("dx.op.createHandle", Does::Reads, kind, op::CREATE_HANDLE, &args);
        self.handles.insert(b, h);
    }
    fn home(&self, h: Home) -> Bound {
        match h {
            Home::Buffer(place) => {
                let reads = self.s.face.inputs.iter().any(|i| matches!(i, Input::Buffer { place: p, access: Access::Reads, .. } if *p == place));
                Bound { class: if reads { CLASS_SRV } else { CLASS_UAV }, space: 0, register: place, shape: RAW }
            }
            _ => Bound { class: CLASS_CBV, space: 0, register: if self.s.face.given_at == GIVEN_FAR { GIVEN_FAR } else { matches!(self.s.face.stage, Stage::Fragment) as u32 }, shape: 13 },
        }
    }

    fn body(&mut self) -> Result<(), Refusal> {
        let s = self.s;
        let cfg = dream_ir::cfg::Cfg::compute(s.f);
        let mut number: FxHashMap<Block, usize> = FxHashMap::default();
        cfg.rpo.iter().enumerate().for_each(|(k, b)| _ = number.insert(*b, k));
        self.m.blocks = cfg.rpo.iter().map(|_| vec![]).collect();
        self.prologue()?;
        let mut waiting = vec![];
        for (k, &b) in cfg.rpo.iter().enumerate() {
            self.at = k;
            self.rows.clear();
            if b != Function::ENTRY {
                for (n, &v) in s.f.blocks[b].params.iter().enumerate() {
                    if s.how[v] == How::Unused {
                        continue;
                    }
                    let kind = self.kind(s.f.ty(v));
                    waiting.push((k, self.m.blocks[k].len(), b, n, kind));
                    self.ids[v.0 as usize] = Some(self.order(code::PHI, vec![], kind));
                }
            }
            for &i in &s.f.blocks[b].insts {
                self.inst(i)?;
            }
            match s.f.blocks[b].term {
                Term::Jump(t) => self.act(code::BR, vec![O::Is(number[&t.block] as u64)]),
                Term::Br { cond, then, els, .. } => {
                    let c = self.value(cond)?;
                    self.act(code::BR, vec![O::Is(number[&then.block] as u64), O::Is(number[&els.block] as u64), O::Rel(c)]);
                }
                Term::Ret(_) => self.back(Some(b))?,
                _ => self.back(None)?,
            }
        }
        for (k, at, b, n, kind) in waiting {
            let mut all = vec![O::Is(kind as u64)];
            let mut from: Vec<Block> = cfg.preds[b].to_vec();
            from.sort_unstable_by_key(|p| p.0);
            from.dedup();
            for p in from {
                let ways = match s.f.blocks[p].term {
                    Term::Jump(t) => [Some(t), None],
                    Term::Br { then, els, .. } => [Some(then), Some(els)],
                    _ => [None, None],
                };
                for t in ways.into_iter().flatten().filter(|t| t.block == b) {
                    let v = self.value(s.f.vals[t.args][n])?;
                    all.push(O::Turned(v));
                    all.push(O::Is(number[&p] as u64));
                }
            }
            self.m.fill(k, at, all);
        }
        Ok(())
    }

    fn prologue(&mut self) -> Result<(), Refusal> {
        let s = self.s;
        let word = self.m.int(32);
        for h in s.homes.iter().map(|h| h.0).filter(|h| matches!(h, Home::Buffer(_) | Home::Given)) {
            let b = self.home(h);
            self.bind(b);
        }
        if let Some(place) = s.face.trouble {
            self.bind(Bound { class: CLASS_UAV, space: 0, register: place, shape: RAW });
        }
        if s.asks_near() {
            self.near = Some(self.near_ids());
        }
        let mut pictures = vec![];
        let mut samplers = vec![];
        for i in s.f.blocks.iter().flat_map(|b| &b.insts) {
            let op = s.f.insts[*i].op;
            let Some(name) = s.called(&op).filter(|n| matches!(*n, "sample" | "fetch" | "size" | "gather" | "compare" | "depth" | "paint")) else { continue };
            let mut args = vec![];
            s.f.operands(&op, |v| args.push(v));
            if name == "paint" {
                let canvas = self.canvas(args[0], &op)?;
                self.bind(canvas);
                continue;
            }
            if let Def::Param(_, k) = s.f.values[args[0]].def
                && let i @ (Input::Picture { place } | Input::Shadow { place } | Input::Numbers { place }) = s.face.inputs[k as usize]
            {
                pictures.push((place, if matches!(i, Input::Numbers { .. }) { NUMBERS } else { PICTURE }));
            }
            match name {
                "sample" => samplers.push(s.f.as_iconst(args[3]).is_some_and(|k| k & 1 != 0) as u32),
                "gather" => samplers.push(0),
                "compare" => samplers.push(COMPARES),
                _ => {}
            }
        }
        pictures.sort_unstable();
        samplers.sort_unstable();
        pictures.into_iter().for_each(|(place, shape)| self.bind(Bound { class: CLASS_SRV, space: PICTURES, register: place, shape }));
        samplers.into_iter().for_each(|k| self.bind(Bound { class: CLASS_SAMPLER, space: 0, register: k, shape: 14 }));
        for (h, shape) in &s.homes {
            let ty = shape.parts[0].ty;
            match *h {
                Home::Shared(place) => {
                    let list = self.m.kind(Of::List(s.shared_words(place), word));
                    let g = self.m.global(&format!("w{place}"), list, SHARED, None);
                    self.places.insert(*h, (g, list));
                }
                Home::Global(k) => {
                    let table = s.table(k);
                    let own = self.kind(ty);
                    let list = self.m.kind(Of::List(table.len() as u32, own));
                    let all: Vec<V> = table.iter().map(|x| if ty == Type::F32 { self.m.number(*x) } else { self.m.word(*x) }).collect();
                    let first = self.m.list(list, all);
                    let g = self.m.global(&format!("t{}", k.0), list, 0, Some(first));
                    self.places.insert(*h, (g, list));
                }
                Home::Slot(slot) => {
                    let own = self.kind(ty);
                    let list = self.m.kind(Of::List(s.slot_words(slot), own));
                    let to = self.m.pointer(list, 0);
                    let one = self.m.word(1);
                    let at = self.order(code::ALLOCA, vec![O::Is(list as u64), O::Is(word as u64), O::Fixed(one), O::Is(1 << 6 | 3)], to);
                    self.places.insert(*h, (at, list));
                }
                _ => {}
            }
        }
        for (v, i) in s.f.blocks[Function::ENTRY].params.iter().zip(&s.face.inputs) {
            if s.how[*v] != How::Input {
                continue;
            }
            let row = |w: &mut Self, name: &str, op: u32, each: u32| {
                let (x, y) = (w.m.word(0), w.m.word(1));
                let x = w.ask(name, Does::Nothing, word, op, &[x]);
                let y = w.ask(name, Does::Nothing, word, op, &[y]);
                let k = w.m.word(each);
                let down = w.binary(2, y, k);
                w.binary(0, x, down)
            };
            let id = match *i {
                Input::Index => {
                    let Stage::Kernel(n) = s.face.stage else { continue };
                    row(self, "dx.op.threadId.i32", op::THREAD_ID, n * crate::text::groups_of_a_row(n))
                }
                Input::Group => {
                    let Stage::Kernel(n) = s.face.stage else { continue };
                    row(self, "dx.op.groupId.i32", op::GROUP_ID, crate::text::groups_of_a_row(n))
                }
                Input::Lane => self.ask("dx.op.flattenedThreadIdInGroup.i32", Does::Nothing, word, op::LANE_ID, &[]),
                Input::Vertex => self.taken("SV_VertexID", 0, 0),
                Input::Instance => {
                    let (own, first) = (self.taken("SV_InstanceID", 0, 0), self.taken(FIRST_COPY, 0, 0));
                    self.binary(0, own, first)
                }
                Input::Front => {
                    let x = self.taken("SV_IsFrontFace", 0, 0);
                    let none = self.m.word(0);
                    self.compare(33, x, none)
                }
                Input::Pixel(k) => self.taken("SV_Position", 0, k),
                Input::Column | Input::Row => {
                    let part = self.m.word(matches!(i, Input::Row) as u32);
                    self.ask("dx.op.threadId.i32", Does::Nothing, word, op::THREAD_ID, &[part])
                }
                Input::Seen { location, part } => self.taken("TEXCOORD", location, part),
                Input::Buffer { .. } | Input::Shared { .. } | Input::Given | Input::Picture { .. } | Input::Shadow { .. } | Input::Numbers { .. } | Input::Canvas { .. } | Input::Own(_) | Input::Lent(_) => continue,
            };
            self.ids[v.0 as usize] = Some(id);
        }
        Ok(())
    }
    fn taken(&mut self, name: &str, index: u32, part: u8) -> V {
        let k = self.taken.iter().position(|e| e.name == name && e.index == index).unwrap();
        self.taken[k].used |= 1 << part;
        let ty = self.taken[k].ty;
        let word = self.m.int(32);
        let args = [self.m.word(k as u32), self.m.word(0), self.m.whole(8, part as i64), self.m.undef(word)];
        let kind = self.kind(ty);
        self.ask(if ty == Type::F32 { "dx.op.loadInput.f32" } else { "dx.op.loadInput.i32" }, Does::Nothing, kind, op::LOAD_INPUT, &args)
    }
    fn give(&mut self, k: usize, part: u8, v: V) {
        self.given[k].used |= 1 << part;
        let args = [self.m.word(k as u32), self.m.word(0), self.m.whole(8, part as i64), v];
        self.tell(if self.given[k].ty == Type::F32 { "dx.op.storeOutput.f32" } else { "dx.op.storeOutput.i32" }, Does::Any, op::STORE_OUTPUT, &args);
    }

    fn value(&mut self, v: Value) -> Result<V, Refusal> {
        match self.s.f.def_inst(v) {
            Some(Inst::Iconst(Type::B1, k)) => return Ok(self.m.whole(1, -(k & 1))),
            Some(Inst::Iconst(_, k)) => return Ok(self.m.word(k as u32)),
            Some(Inst::Fconst(_, k)) => return Ok(self.m.number(k as u32)),
            _ => {}
        }
        self.ids[v.0 as usize].ok_or_else(|| Refusal { message: "a value is used before it is made".into(), span: Span::NONE })
    }
    fn index(&mut self, at: &At, each: u32, more: i32) -> Result<V, Refusal> {
        let mut sum: Option<V> = None;
        for (x, scale) in at.terms() {
            let mut own = self.value(x)?;
            if scale * each != 1 {
                let k = scale * each;
                own = if k.is_power_of_two() {
                    let by = self.m.word(k.trailing_zeros());
                    self.binary(7, own, by)
                } else {
                    let k = self.m.word(k);
                    self.binary(2, own, k)
                };
            }
            sum = Some(match sum {
                Some(s) => self.binary(0, s, own),
                None => own,
            });
        }
        let more = more.wrapping_mul(each as i32) as u32;
        let last = self.m.word(more);
        Ok(match sum {
            None => last,
            Some(s) if more == 0 => s,
            Some(s) => self.binary(0, s, last),
        })
    }
    fn place(&mut self, at: &At) -> Result<V, Refusal> {
        let (to, list) = self.places[&at.home];
        let k = self.index(at, 1, at.disp)?;
        let kind = self.s.kind(at);
        let own = if matches!(at.home, Home::Shared(_)) { self.m.int(32) } else { self.kind(kind) };
        let space = if matches!(at.home, Home::Shared(_)) { SHARED } else { 0 };
        let result = self.m.pointer(own, space);
        let zero = self.m.word(0);
        Ok(self.order(code::PLACE, vec![O::Is(0), O::Is(list as u64), O::Whole(to), O::Whole(zero), O::Whole(k)], result))
    }
    fn loaded(&mut self, ty: Type, count: u32) -> Kind {
        let (one, word) = (self.kind(ty), self.m.int(32));
        let mut all = vec![one; count as usize];
        if count == 4 {
            all.push(word);
        }
        self.m.record(if ty == Type::F32 { "dx.types.ResRet.f32" } else { "dx.types.ResRet.i32" }, all)
    }
    fn read(&mut self, at: &At, ty: Type, lane: i32) -> Result<V, Refusal> {
        let b = self.home(at.home);
        let h = self.handle(b);
        let k = self.index(at, 4, at.disp - lane)?;
        let word = self.m.int(32);
        let none = self.m.undef(word);
        let kind = self.loaded(ty, 4);
        Ok(self.ask(if ty == Type::F32 { "dx.op.bufferLoad.f32" } else { "dx.op.bufferLoad.i32" }, Does::Reads, kind, op::BUFFER_LOAD, &[h, k, none]))
    }
    fn write(&mut self, at: &At, ty: Type, lane: i32, all: &[V]) -> Result<(), Refusal> {
        let b = self.home(at.home);
        let h = self.handle(b);
        let k = self.index(at, 4, at.disp - lane)?;
        let (word, kind) = (self.m.int(32), self.kind(ty));
        let (none, blank) = (self.m.undef(word), self.m.undef(kind));
        let mut args = vec![h, k, none];
        args.extend((0..4).map(|k| all.get(k).copied().unwrap_or(blank)));
        args.push(self.m.whole(8, (1 << all.len()) - 1));
        self.tell(if ty == Type::F32 { "dx.op.bufferStore.f32" } else { "dx.op.bufferStore.i32" }, Does::Any, op::BUFFER_STORE, &args);
        Ok(())
    }
    fn given(&mut self, at: &At) -> Result<V, Refusal> {
        let b = self.home(Home::Given);
        let h = self.handle(b);
        let word = self.m.int(32);
        let kind = self.m.record("dx.types.CBufRet.i32", vec![word; 4]);
        let from = |w: &mut Self, row: V| w.ask("dx.op.cbufferLoadLegacy.i32", Does::Reads, kind, op::CONSTANT_LOAD, &[h, row]);
        if at.terms().next().is_none() {
            let (row, lane) = (at.disp as u32 / 4, at.disp as u32 % 4);
            let all = match self.rows.get(&(row, self.at)) {
                Some(v) => *v,
                None => {
                    let k = self.m.word(row);
                    let v = from(self, k);
                    self.rows.insert((row, self.at), v);
                    v
                }
            };
            return Ok(self.part(all, lane, word));
        }
        let k = self.index(at, 1, at.disp)?;
        let two = self.m.word(2);
        let row = self.binary(8, k, two);
        let all = from(self, row);
        if at.terms().all(|t| t.1 % 4 == 0) {
            return Ok(self.part(all, at.disp as u32 % 4, word));
        }
        let three = self.m.word(3);
        let lane = self.binary(10, k, three);
        let mut own = self.part(all, 0, word);
        for n in 1..4 {
            let x = self.part(all, n, word);
            let n = self.m.word(n);
            let is = self.compare(32, lane, n);
            own = self.choose(is, x, own);
        }
        Ok(own)
    }
    fn count(&mut self, v: Value) -> Result<V, Refusal> {
        if let Some(k) = self.s.f.as_iconst(v) {
            return Ok(self.m.word(k as u32 & 31));
        }
        let is_small = matches!(self.s.f.def_inst(v), Some(Inst::Bin(BinOp::And, _, k)) if self.s.f.as_iconst(k).is_some_and(|k| (0..32).contains(&k)));
        let x = self.value(v)?;
        let most = self.m.word(31);
        Ok(if is_small { x } else { self.binary(10, x, most) })
    }

    fn inst(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        let first = node.first;
        let word = self.m.int(32);
        match node.op {
            Inst::Store(v, p, ..) => {
                let at = s.at[p].unwrap();
                let kind = s.kind(&at);
                if let Some((_, whole, is_here)) = s.whole_at(i) {
                    if !is_here {
                        return Ok(());
                    }
                    let mut all = vec![];
                    for i in &whole.lanes[..s.lanes(&whole.at) as usize] {
                        let Inst::Store(v, ..) = s.f.insts[*i].op else { unreachable!() };
                        let x = self.value(v)?;
                        all.push(self.seen_as(x, s.f.ty(v), kind));
                    }
                    let lane = s.shape(whole.at.home).unwrap().reached(&whole.at).lane as i32;
                    return self.write(&whole.at, kind, lane, &all);
                }
                let x = self.value(v)?;
                if matches!(at.home, Home::Buffer(_)) {
                    let x = self.seen_as(x, s.f.ty(v), kind);
                    return self.write(&at, kind, 0, &[x]);
                }
                let to = if matches!(at.home, Home::Shared(_)) { Self::word_type() } else { kind };
                let x = self.seen_as(x, s.f.ty(v), to);
                let p = self.place(&at)?;
                self.act(code::STORE, vec![O::Whole(p), O::Whole(x), O::Is(3), O::Is(0)]);
                return Ok(());
            }
            Inst::Load(..) if let Some((k, whole, true)) = s.whole_at(i) => {
                let lane = s.shape(whole.at.home).unwrap().reached(&whole.at).lane as i32;
                let v = self.read(&whole.at, s.kind(&whole.at), lane)?;
                self.wholes.insert(k, v);
            }
            Inst::AtomicStore(v, p, _) => {
                let (x, at) = (self.value(v)?, s.at[p].unwrap());
                if matches!(at.home, Home::Buffer(_)) {
                    return self.write(&at, Type::I32, 0, &[x]);
                }
                let p = self.place(&at)?;
                self.act(code::STORE, vec![O::Whole(p), O::Whole(x), O::Is(3), O::Is(0)]);
                return Ok(());
            }
            Inst::CmpXchg(p, e, x, _) => {
                let (e, x, at) = (self.value(e)?, self.value(x)?, s.at[p].unwrap());
                let old = if matches!(at.home, Home::Buffer(_)) {
                    let b = self.home(at.home);
                    let (h, none) = (self.handle(b), self.m.undef(word));
                    let k = self.index(&at, 4, at.disp)?;
                    self.ask("dx.op.atomicCompareExchange.i32", Does::Any, word, op::COMPARE_EXCHANGE, &[h, k, none, none, e, x])
                } else {
                    let p = self.place(&at)?;
                    let bit = self.m.int(1);
                    let both = self.m.record("", vec![word, bit]);
                    let pair = self.order(code::EXCHANGE, vec![O::Whole(p), O::Whole(e), O::Rel(x), O::Is(0), O::Is(6), O::Is(1), O::Is(6), O::Is(0)], both);
                    self.part(pair, 0, word)
                };
                self.ids[first.0 as usize] = Some(old);
                let second = Value(first.0 + 1);
                if s.how[second] != How::Unused {
                    self.ids[second.0 as usize] = Some(self.compare(32, old, e));
                }
                return Ok(());
            }
            Inst::Call(..) if s.tells(i) => {
                if let Some(place) = s.face.trouble {
                    let mut args = vec![];
                    s.f.operands(&node.op, |v| args.push(v));
                    let k = self.value(args[0])?;
                    let h = self.handle(Bound { class: CLASS_UAV, space: 0, register: place, shape: RAW });
                    let (zero, none) = (self.m.word(0), self.m.undef(word));
                    let mask = self.m.whole(8, 1);
                    self.tell("dx.op.bufferStore.i32", Does::Any, op::BUFFER_STORE, &[h, zero, none, k, none, none, none, mask]);
                }
                return Ok(());
            }
            Inst::Call(..) if s.near(&node.op) == Some(Near::Meet) => {
                let how = self.m.word(9);
                self.tell("dx.op.barrier", Does::Meets, op::BARRIER, &[how]);
                return Ok(());
            }
            Inst::Call(..) if matches!(s.near(&node.op), Some(Near::Votes | Near::Alike)) => return self.ballots(i),
            Inst::Call(..) if s.meets(&node.op) => {
                let how = self.m.word(if s.meets_far(&node.op) { 11 } else { 9 });
                self.tell("dx.op.barrier", Does::Meets, op::BARRIER, &[how]);
                return Ok(());
            }
            Inst::Call(..) if s.called(&node.op) == Some("paint") => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                let canvas = self.canvas(args[0], &node.op)?;
                let none = self.m.undef(word);
                let mut all = vec![self.handle(canvas)];
                for v in &args[1..] {
                    all.push(self.value(*v)?);
                }
                all.insert(3, none);
                all.push(self.m.whole(8, 15));
                self.tell("dx.op.textureStore.f32", Does::Any, op::TEXTURE_STORE, &all);
                return Ok(());
            }
            Inst::Call(..) if node.count != 1 => return self.many(i),
            Inst::AtomicRmw(..) | Inst::AtomicLoad(..) => {}
            Inst::Iconst(..) | Inst::Fconst(..) => return Ok(()),
            _ if node.count == 0 || s.how[first] == How::Unused || s.at[first].is_some() => return Ok(()),
            _ => {}
        }
        let id = self.result(i)?;
        self.ids[first.0 as usize] = Some(id);
        Ok(())
    }

    fn result(&mut self, i: InstId) -> Result<V, Refusal> {
        use BinOp::*;
        let s = self.s;
        let node = s.f.insts[i];
        let ty = s.f.ty(node.first);
        let (word, real) = (self.m.int(32), self.m.real());
        Ok(match node.op {
            Inst::Load(ty, p, ..) => {
                let at = s.at[p].unwrap();
                let kind = s.kind(&at);
                let own = self.kind(kind);
                let (x, from) = match (s.whole_of.get(&i), at.home) {
                    (Some((k, lane)), _) => {
                        let all = self.wholes[k];
                        (self.part(all, *lane as u32, own), kind)
                    }
                    (_, Home::Buffer(_)) => {
                        let all = self.read(&at, kind, 0)?;
                        (self.part(all, 0, own), kind)
                    }
                    (_, Home::Given) => (self.given(&at)?, Type::I32),
                    (_, h) => {
                        let from = if matches!(h, Home::Shared(_)) { Type::I32 } else { kind };
                        let own = self.kind(from);
                        let p = self.place(&at)?;
                        (self.order(code::LOAD, vec![O::Whole(p), O::Is(own as u64), O::Is(3), O::Is(0)], own), from)
                    }
                };
                self.seen_as(x, from, ty)
            }
            Inst::AtomicLoad(_, p, _) => {
                let at = s.at[p].unwrap();
                if matches!(at.home, Home::Buffer(_)) {
                    let all = self.read(&at, Type::I32, 0)?;
                    self.part(all, 0, word)
                } else {
                    let p = self.place(&at)?;
                    self.order(code::LOAD, vec![O::Whole(p), O::Is(word as u64), O::Is(3), O::Is(0)], word)
                }
            }
            Inst::AtomicRmw(o, p, v, _) => {
                let (mut x, at) = (self.value(v)?, s.at[p].unwrap());
                if matches!(at.home, Home::Buffer(_)) {
                    if o == RmwOp::Sub {
                        let zero = self.m.word(0);
                        x = self.binary(1, zero, x);
                    }
                    let which = match o {
                        RmwOp::Add | RmwOp::Sub => 0,
                        RmwOp::And => 1,
                        RmwOp::Or => 2,
                        RmwOp::Xor => 3,
                        RmwOp::SMin => 4,
                        RmwOp::SMax => 5,
                        RmwOp::UMin => 6,
                        RmwOp::UMax => 7,
                        RmwOp::Xchg => 8,
                    };
                    let b = self.home(at.home);
                    let (h, none, which) = (self.handle(b), self.m.undef(word), self.m.word(which));
                    let k = self.index(&at, 4, at.disp)?;
                    return Ok(self.ask("dx.op.atomicBinOp.i32", Does::Any, word, op::ATOMIC, &[h, which, k, none, none, x]));
                }
                let which = match o {
                    RmwOp::Xchg => 0,
                    RmwOp::Add => 1,
                    RmwOp::Sub => 2,
                    RmwOp::And => 3,
                    RmwOp::Or => 5,
                    RmwOp::Xor => 6,
                    RmwOp::SMax => 7,
                    RmwOp::SMin => 8,
                    RmwOp::UMax => 9,
                    RmwOp::UMin => 10,
                };
                let p = self.place(&at)?;
                self.order(code::RMW, vec![O::Whole(p), O::Rel(x), O::Is(which), O::Is(0), O::Is(6), O::Is(1)], word)
            }
            Inst::Bin(Xor, a, b) if ty == Type::B1 && s.f.as_iconst(b).is_some_and(|k| k & 1 != 0) => {
                let x = self.value(a)?;
                let on = self.m.whole(1, -1);
                self.binary(12, x, on)
            }
            Inst::Bin(o @ (Shl | LShr | AShr), a, b) => {
                let (x, y) = (self.value(a)?, self.count(b)?);
                self.binary(if o == Shl { 7 } else { 8 + (o == AShr) as u64 }, x, y)
            }
            Inst::Bin(o @ (Rotl | Rotr), a, b) => {
                let (x, y) = (self.value(a)?, self.count(b)?);
                let back = match s.f.as_iconst(b) {
                    Some(k) => self.m.word(-(k as i32) as u32 & 31),
                    None => {
                        let (zero, most) = (self.m.word(0), self.m.word(31));
                        let back = self.binary(1, zero, y);
                        self.binary(10, back, most)
                    }
                };
                let (up, down) = if o == Rotl { (y, back) } else { (back, y) };
                let (p, q) = (self.binary(7, x, up), self.binary(8, x, down));
                self.binary(11, p, q)
            }
            Inst::Bin(AndNot, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let on = self.m.word(u32::MAX);
                let y = self.binary(12, y, on);
                self.binary(10, x, y)
            }
            Inst::Bin(o @ (UMulHi | SMulHi), a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let pair = self.m.record("dx.types.twoi32", vec![word, word]);
                let both = self.ask("dx.op.binaryWithTwoOuts.i32", Does::Nothing, pair, if o == UMulHi { op::UMUL } else { op::SMUL }, &[x, y]);
                self.part(both, 0, word)
            }
            Inst::Bin(o @ (FMin | FMax), a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let solid = s.f.def_inst(b).is_some_and(|op| matches!(op, Inst::Fconst(_, k) if !f32::from_bits(k as u32).is_nan() && k << 1 != 0));
                if solid {
                    return Ok(self.either(if o == FMin { op::FMIN } else { op::FMAX }, x, y));
                }
                let c = self.compare(if o == FMin { 4 } else { 2 }, x, y);
                let c = if s.is_fixed_number(b) { c } else { self.told_from_least(c, y) };
                self.choose(c, x, y)
            }
            Inst::Bin(o @ (UMin | UMax | SMin | SMax), a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let which = match o {
                    UMin => op::UMIN,
                    UMax => op::UMAX,
                    SMin => op::SMIN,
                    _ => op::SMAX,
                };
                self.either(which, x, y)
            }
            Inst::Bin(And, a, b) if let Some(bits) = s.lowest_of_clamped(a, b) => {
                let x = self.value(a)?;
                let (count, first) = (self.m.word(bits), self.m.word(0));
                self.ask("dx.op.tertiary.i32", Does::Nothing, word, op::UBFE, &[count, first, x])
            }
            Inst::Bin(SRem, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let turns = self.binary(4, x, y);
                let taken = self.binary(2, turns, y);
                self.binary(1, x, taken)
            }
            Inst::Bin(o, a, b) => {
                let which = match o {
                    Add | FAdd => 0,
                    Sub | FSub => 1,
                    Mul | FMul => 2,
                    UDiv => 3,
                    SDiv | FDiv => 4,
                    URem => 5,
                    And => 10,
                    Or => 11,
                    Xor => 12,
                    _ => return Err(no_such(&node.op)),
                };
                let (x, y) = (self.value(a)?, self.value(b)?);
                self.binary(which, x, y)
            }
            Inst::Un(o, a) => {
                let x = self.value(a)?;
                match o {
                    UnOp::Neg => {
                        let zero = self.m.word(0);
                        self.binary(1, zero, x)
                    }
                    UnOp::Not => {
                        let on = self.m.word(u32::MAX);
                        self.binary(12, x, on)
                    }
                    UnOp::FNeg => {
                        let less = self.m.number(1 << 31);
                        self.binary(1, less, x)
                    }
                    UnOp::Popcnt => self.bits(op::COUNT_BITS, x),
                    UnOp::Bitrev => self.bits(op::BIT_REVERSE, x),
                    UnOp::Clz | UnOp::Ctz => {
                        let k = self.bits(if o == UnOp::Clz { op::FIRST_HIGH } else { op::FIRST_LOW }, x);
                        let most = self.m.word(32);
                        self.either(op::UMIN, k, most)
                    }
                    UnOp::Abs => {
                        let zero = self.m.word(0);
                        let y = self.binary(1, zero, x);
                        self.either(op::SMAX, x, y)
                    }
                    UnOp::FAbs => self.unary(op::FABS, x),
                    UnOp::FSqrt => self.unary(op::SQRT, x),
                    UnOp::FFloor => self.unary(op::FLOOR, x),
                    UnOp::FCeil => self.unary(op::CEIL, x),
                    UnOp::FTrunc => self.unary(op::TRUNC, x),
                    UnOp::FRound => self.unary(op::ROUND_EVEN, x),
                    UnOp::Bswap | UnOp::MoveMask => return Err(no_such(&node.op)),
                }
            }
            Inst::Fma(a, b, c) => {
                let all = [self.value(a)?, self.value(b)?, self.value(c)?];
                self.ask("dx.op.tertiary.f32", Does::Nothing, real, op::FMAD, &all)
            }
            Inst::Cmp(cc, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let how = match cc {
                    Cc::Eq => 32,
                    Cc::Ne => 33,
                    Cc::Ugt => 34,
                    Cc::Uge => 35,
                    Cc::Ult => 36,
                    Cc::Ule => 37,
                    Cc::Sgt => 38,
                    Cc::Sge => 39,
                    Cc::Slt => 40,
                    Cc::Sle => 41,
                };
                self.compare(how, x, y)
            }
            Inst::Fcmp(cc @ (Fcc::Eq | Fcc::Ne), a, b) if a == b => {
                let x = self.value(a)?;
                self.is_number(x, cc == Fcc::Eq)
            }
            Inst::Fcmp(cc, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let how = match cc {
                    Fcc::Eq => 1,
                    Fcc::Gt => 2,
                    Fcc::Ge => 3,
                    Fcc::Lt => 4,
                    Fcc::Le => 5,
                    Fcc::Ne => 14,
                    Fcc::Ord | Fcc::Uno => return Err(no_such(&node.op)),
                };
                let c = self.compare(how, x, y);
                if (2..=5).contains(&how) && s.are_chosen(a, b) { self.told_from_least(c, if s.is_fixed_number(b) { x } else { y }) } else { c }
            }
            Inst::Select(c, a, b) => {
                let (c, x, y) = (self.value(c)?, self.value(a)?, self.value(b)?);
                self.choose(c, x, y)
            }
            Inst::Cast(o, to, a) => {
                let from = s.f.ty(a);
                let x = self.value(a)?;
                match o {
                    CastOp::Zext if from == Type::B1 => self.cast(1, x, Type::I32),
                    CastOp::Sext if from == Type::B1 => self.cast(2, x, Type::I32),
                    CastOp::Trunc if to == Type::B1 => {
                        let one = self.m.word(1);
                        let low = self.binary(10, x, one);
                        let zero = self.m.word(0);
                        self.compare(33, low, zero)
                    }
                    CastOp::Bitcast => self.seen_as(x, from, to),
                    CastOp::UiToFp => self.cast(5, x, Type::F32),
                    CastOp::SiToFp => self.cast(6, x, Type::F32),
                    CastOp::FpToSi | CastOp::FpToUi => self.whole(x, self.fits.fit(i, o)),
                    _ => return Err(no_such(&node.op)),
                }
            }
            Inst::Call(..) => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                if let Some(near) = s.near(&node.op) {
                    return self.near(near, &args);
                }
                let name = s.called(&node.op).unwrap_or("").to_string();
                if matches!(&name[..], "compare" | "depth") {
                    return self.depth_of(i, &name);
                }
                let mut own = vec![];
                for a in args {
                    own.push(self.value(a)?);
                }
                self.known(&name, &own).ok_or_else(|| no_such(&node.op))?
            }
            op => return Err(no_such(&op)),
        })
    }

    fn is_number(&mut self, x: V, is: bool) -> V {
        let bits = self.cast(11, x, Type::I32);
        let (most, endless) = (self.m.word(0x7fff_ffff), self.m.word(0x7f80_0000));
        let size = self.binary(10, bits, most);
        self.compare(if is { 37 } else { 34 }, size, endless)
    }
    fn whole(&mut self, x: V, fit: Fit) -> V {
        let signed = fit.signed;
        let how = if signed { 4 } else { 3 };
        if fit.is_proven {
            return self.cast(how, x, Type::I32);
        }
        let (low, high, limit, most) = if signed { (-2147483648.0f32, 2147483520.0f32, 2147483648.0f32, i32::MAX as u32) } else { (0.0, 4294967040.0, 4294967296.0, u32::MAX) };
        let (low, high, limit, most) = (self.m.number(low.to_bits()), self.m.number(high.to_bits()), self.m.number(limit.to_bits()), self.m.word(most));
        let near = self.either(op::FMAX, x, low);
        let near = self.either(op::FMIN, near, high);
        let r = self.cast(how, near, Type::I32);
        let r = if fit.is_below {
            r
        } else {
            let over = self.compare(3, x, limit);
            self.choose(over, most, r)
        };
        if !signed || fit.is_number {
            return r;
        }
        let same = self.is_number(x, true);
        let zero = self.m.word(0);
        self.choose(same, r, zero)
    }
    fn times(&mut self, x: V, k: f32) -> V {
        let k = self.m.number(k.to_bits());
        self.binary(2, x, k)
    }
    fn more(&mut self, x: V, k: f32) -> V {
        let k = self.m.number(k.to_bits());
        self.binary(0, x, k)
    }
    fn natural(&mut self, x: V) -> V {
        let x = self.unary(op::LOG2, x);
        self.times(x, std::f32::consts::LN_2)
    }
    fn known(&mut self, name: &str, args: &[V]) -> Option<V> {
        use std::f32::consts::{LOG2_E, PI};
        let direct = match name {
            "sin" => op::SIN,
            "cos" => op::COS,
            "tan" => op::TAN,
            "asin" => op::ASIN,
            "acos" => op::ACOS,
            "atan" => op::ATAN,
            "sinh" => op::SINH,
            "cosh" => op::COSH,
            "tanh" => op::TANH,
            "exp2" => op::EXP2,
            "log2" => op::LOG2,
            "dfdx" => op::DDX,
            "dfdy" => op::DDY,
            _ => 0,
        };
        let x = *args.first()?;
        if direct != 0 {
            return Some(self.unary(direct, x));
        }
        Some(match name {
            "min" => self.either(op::FMIN, x, args[1]),
            "max" => self.either(op::FMAX, x, args[1]),
            "exp" => {
                let x = self.times(x, LOG2_E);
                self.unary(op::EXP2, x)
            }
            "log" => self.natural(x),
            "pow" => {
                let l = self.unary(op::LOG2, x);
                let l = self.binary(2, l, args[1]);
                self.unary(op::EXP2, l)
            }
            "asinh" => {
                let size = self.unary(op::FABS, x);
                let square = self.binary(2, x, x);
                let square = self.more(square, 1.0);
                let root = self.unary(op::SQRT, square);
                let sum = self.binary(0, size, root);
                let made = self.natural(sum);
                self.signed_as(made, x)
            }
            "acosh" => {
                let square = self.binary(2, x, x);
                let square = self.more(square, -1.0);
                let root = self.unary(op::SQRT, square);
                let sum = self.binary(0, x, root);
                self.natural(sum)
            }
            "atanh" => {
                let one = self.m.number(1f32.to_bits());
                let (up, down) = (self.binary(0, one, x), self.binary(1, one, x));
                let part = self.binary(4, up, down);
                let made = self.natural(part);
                self.times(made, 0.5)
            }
            "atan2" => {
                let (y, x) = (x, args[1]);
                let (p, q) = (self.unary(op::FABS, y), self.unary(op::FABS, x));
                let is_steep = self.compare(2, p, q);
                let (up, down) = (self.choose(is_steep, q, p), self.choose(is_steep, p, q));
                let part = self.binary(4, up, down);
                let zero = self.m.number(0);
                let is_none = self.compare(1, down, zero);
                let part = self.choose(is_none, zero, part);
                let near = self.unary(op::ATAN, part);
                let quarter = self.m.number((PI / 2.0).to_bits());
                let turned = self.binary(1, quarter, near);
                let made = self.choose(is_steep, turned, near);
                let half = self.m.number(PI.to_bits());
                let back = self.binary(1, half, made);
                let bits = self.cast(11, x, Type::I32);
                let none = self.m.word(0);
                let is_left = self.compare(40, bits, none);
                let made = self.choose(is_left, back, made);
                self.signed_as(made, y)
            }
            _ => return None,
        })
    }
    fn signed_as(&mut self, x: V, by: V) -> V {
        let (x, by) = (self.cast(11, x, Type::I32), self.cast(11, by, Type::I32));
        let (rest, top) = (self.m.word(0x7fff_ffff), self.m.word(1 << 31));
        let (x, by) = (self.binary(10, x, rest), self.binary(10, by, top));
        let all = self.binary(11, x, by);
        self.cast(11, all, Type::F32)
    }

    fn canvas(&self, v: Value, op: &Inst) -> Result<Bound, Refusal> {
        match self.s.f.values[v].def {
            Def::Param(_, k) if let Input::Canvas { place } = self.s.face.inputs[k as usize] => Ok(Bound { class: CLASS_UAV, space: PICTURES, register: place, shape: PICTURE }),
            _ => Err(no_such(op)),
        }
    }
    fn picture(&mut self, v: Value, op: &Inst) -> Result<V, Refusal> {
        let Def::Param(_, k) = self.s.f.values[v].def else { return Err(no_such(op)) };
        let (place, shape) = match self.s.face.inputs[k as usize] {
            Input::Picture { place } | Input::Shadow { place } => (place, PICTURE),
            Input::Numbers { place } => (place, NUMBERS),
            _ => return Err(no_such(op)),
        };
        Ok(self.handle(Bound { class: CLASS_SRV, space: PICTURES, register: place, shape }))
    }
    fn near_ids(&mut self) -> [V; 3] {
        let word = self.m.int(32);
        let own = self.ask("dx.op.flattenedThreadIdInGroup.i32", Does::Nothing, word, op::LANE_ID, &[]);
        let lane = self.ask("dx.op.waveGetLaneIndex", Does::Reads, word, op::NEAR_LANE, &[]);
        let many = self.ask("dx.op.waveGetLaneCount", Does::Nothing, word, op::NEAR_MANY, &[]);
        [own, lane, many]
    }
    fn near(&mut self, near: Near, args: &[Value]) -> Result<V, Refusal> {
        let (word, bit) = (self.m.int(32), self.m.int(1));
        let [own, lane, many] = self.near.unwrap();
        let Stage::Kernel(lanes) = self.s.face.stage else { unreachable!() };
        Ok(match near {
            Near::Lane => lane,
            Near::Many => many,
            Near::Index => self.binary(3, own, many),
            Near::First => self.binary(1, own, lane),
            Near::Groups => {
                let lanes = self.m.word(lanes);
                self.binary(3, lanes, many)
            }
            Near::Fold(join) => {
                let x = self.value(args[1])?;
                let (name, which, how) = match join {
                    Join::Add => ("dx.op.waveActiveOp.i32", op::NEAR_FOLD, vec![0, 1]),
                    Join::UMin => ("dx.op.waveActiveOp.i32", op::NEAR_FOLD, vec![2, 1]),
                    Join::UMax => ("dx.op.waveActiveOp.i32", op::NEAR_FOLD, vec![3, 1]),
                    Join::SMin => ("dx.op.waveActiveOp.i32", op::NEAR_FOLD, vec![2, 0]),
                    Join::SMax => ("dx.op.waveActiveOp.i32", op::NEAR_FOLD, vec![3, 0]),
                    Join::And => ("dx.op.waveActiveBit.i32", op::NEAR_FOLD_BITS, vec![0]),
                    Join::Or => ("dx.op.waveActiveBit.i32", op::NEAR_FOLD_BITS, vec![1]),
                    Join::Xor => ("dx.op.waveActiveBit.i32", op::NEAR_FOLD_BITS, vec![2]),
                };
                let mut all = vec![x];
                all.extend(how.into_iter().map(|k| self.m.whole(8, k)));
                self.ask(name, Does::Any, word, which, &all)
            }
            Near::Before => {
                let all = [self.value(args[0])?, self.m.whole(8, 0), self.m.whole(8, 1)];
                self.ask("dx.op.wavePrefixOp.i32", Does::Any, word, op::NEAR_BEFORE, &all)
            }
            Near::Rank | Near::Voters => {
                let (one, top) = (self.m.word(1), self.m.word(31));
                let mut sum = None;
                for (k, v) in args.iter().enumerate() {
                    let mut votes = self.value(*v)?;
                    if near == Near::Rank {
                        let (from, to, none, all) = (self.m.word(k as u32 * 32), self.m.word(k as u32 * 32 + 32), self.m.word(0), self.m.word(u32::MAX));
                        let within = self.binary(10, lane, top);
                        let below = self.binary(7, one, within);
                        let below = self.binary(1, below, one);
                        let is_past = self.compare(35, lane, to);
                        let mut below = self.choose(is_past, all, below);
                        if k > 0 {
                            let is_there = self.compare(35, lane, from);
                            below = self.choose(is_there, below, none);
                        }
                        votes = self.binary(10, votes, below);
                    }
                    let own = self.bits(op::COUNT_BITS, votes);
                    sum = Some(match sum {
                        Some(all) => self.binary(0, all, own),
                        None => own,
                    });
                }
                sum.unwrap()
            }
            Near::Packed => {
                let first = self.binary(1, own, lane);
                let of_all = self.ask("dx.op.waveReadLaneFirst.i32", Does::Any, word, op::NEAR_FROM_FIRST, &[first]);
                let (yes, none) = (self.m.whole(1, -1), self.m.word(0));
                let there = self.ask("dx.op.waveAllOp", Does::Any, word, op::NEAR_COUNT, &[yes]);
                let rest = self.binary(5, first, many);
                let (is_one, is_full, begins) = (self.compare(32, first, of_all), self.compare(32, there, many), self.compare(32, rest, none));
                let all = self.binary(10, is_one, is_full);
                let all = self.binary(10, all, begins);
                self.ask("dx.op.waveAllTrue", Does::Any, bit, op::NEAR_ALL, &[all])
            }
            Near::Votes | Near::Alike | Near::Meet => unreachable!(),
        })
    }
    fn ballots(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        if node.results().all(|r| s.how[r] == How::Unused) {
            return Ok(());
        }
        let mut args = vec![];
        s.f.operands(&node.op, |v| args.push(v));
        let word = self.m.int(32);
        let of = self.m.record("dx.types.fouri32", vec![word; 4]);
        let x = self.value(args[0])?;
        let mut all: Vec<Option<V>> = vec![None; 4];
        let used: Vec<bool> = node.results().map(|r| s.how[r] != How::Unused).collect();
        if s.near(&node.op) == Some(Near::Votes) {
            let votes = self.ask("dx.op.waveActiveBallot", Does::Any, of, op::NEAR_BALLOT, &[x]);
            (0..4).filter(|k| used[*k]).for_each(|k| all[k] = Some(self.part(votes, k as u32, word)));
        } else {
            let Some(bits) = s.f.as_iconst(args[1]).filter(|k| (0..=32).contains(k)) else { return Err(no_such(&node.op)) };
            let (none, full, yes) = (self.m.word(0), self.m.word(u32::MAX), self.m.whole(1, -1));
            let votes = self.ask("dx.op.waveActiveBallot", Does::Any, of, op::NEAR_BALLOT, &[yes]);
            (0..4).filter(|k| used[*k]).for_each(|k| all[k] = Some(self.part(votes, k as u32, word)));
            for k in 0..bits as u32 {
                let by = self.m.word(1 << k);
                let own = self.binary(10, x, by);
                let is_set = self.compare(33, own, none);
                let votes = self.ask("dx.op.waveActiveBallot", Does::Any, of, op::NEAR_BALLOT, &[is_set]);
                let turned = self.choose(is_set, none, full);
                for p in (0..4).filter(|p| used[*p]) {
                    let own = self.part(votes, p as u32, word);
                    let own = self.binary(12, own, turned);
                    all[p] = all[p].map(|old| self.binary(10, old, own));
                }
            }
        }
        for (k, r) in node.results().enumerate().filter(|(_, r)| s.how[*r] != How::Unused) {
            self.ids[r.0 as usize] = all[k];
        }
        Ok(())
    }
    fn depth_of(&mut self, i: InstId, name: &str) -> Result<V, Refusal> {
        let mut args = vec![];
        self.s.f.operands(&self.s.f.insts[i].op, |v| args.push(v));
        let picture = self.picture(args[0], &self.s.f.insts[i].op)?;
        let (x, y) = (self.value(args[1])?, self.value(args[2])?);
        let (word, real) = (self.m.int(32), self.m.real());
        let (none, blank, zero, kind) = (self.m.undef(word), self.m.undef(real), self.m.word(0), self.loaded(Type::F32, 4));
        let all = if name == "depth" {
            self.ask("dx.op.textureLoad.f32", Does::Reads, kind, op::TEXTURE_LOAD, &[picture, zero, x, y, none, none, none, none])
        } else {
            let sampler = self.handle(Bound { class: CLASS_SAMPLER, space: 0, register: COMPARES, shape: 14 });
            let depth = self.value(args[3])?;
            self.ask("dx.op.sampleCmpLevelZero.f32", Does::Reads, kind, op::COMPARE_LEVEL, &[picture, sampler, x, y, blank, blank, zero, zero, none, depth])
        };
        Ok(self.part(all, 0, real))
    }

    fn many(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        if node.results().all(|r| s.how[r] == How::Unused) {
            return Ok(());
        }
        let mut args = vec![];
        s.f.operands(&node.op, |v| args.push(v));
        let name = s.called(&node.op).unwrap_or("").to_string();
        let picture = self.picture(args[0], &node.op)?;
        let kind = s.kind_of_picture(args[0]);
        let (own, of) = (self.kind(kind), self.loaded(kind, 4));
        let (word, real) = (self.m.int(32), self.m.real());
        let (none, blank, zero) = (self.m.undef(word), self.m.undef(real), self.m.word(0));
        let (all, one) = match &name[..] {
            "sample" => {
                let Some(smooth) = s.f.as_iconst(args[3]).map(|k| k & 1 != 0) else {
                    return Err(Refusal { message: "chooses while it runs how a picture is read".into(), span: s.f.spans[i] });
                };
                let sampler = self.handle(Bound { class: CLASS_SAMPLER, space: 0, register: smooth as u32, shape: 14 });
                let (x, y, top) = (self.value(args[1])?, self.value(args[2])?, self.m.number(0));
                let kind = self.loaded(Type::F32, 4);
                (self.ask("dx.op.sampleLevel.f32", Does::Reads, kind, op::SAMPLE_LEVEL, &[picture, sampler, x, y, blank, blank, zero, zero, none, top]), real)
            }
            "fetch" => {
                let (x, y) = (self.value(args[1])?, self.value(args[2])?);
                let name = if kind == Type::F32 { "dx.op.textureLoad.f32" } else { "dx.op.textureLoad.i32" };
                (self.ask(name, Does::Reads, of, op::TEXTURE_LOAD, &[picture, zero, x, y, none, none, none, none]), own)
            }
            "gather" => {
                let Some(part) = s.f.as_iconst(args[3]).filter(|k| (0..4).contains(k)) else {
                    return Err(Refusal { message: "chooses while it runs which part of a picture it gathers".into(), span: s.f.spans[i] });
                };
                let sampler = self.handle(Bound { class: CLASS_SAMPLER, space: 0, register: 0, shape: 14 });
                let (x, y, part) = (self.value(args[1])?, self.value(args[2])?, self.m.word(part as u32));
                let name = if kind == Type::F32 { "dx.op.textureGather.f32" } else { "dx.op.textureGather.i32" };
                (self.ask(name, Does::Reads, of, op::GATHER, &[picture, sampler, x, y, blank, blank, zero, zero, part]), own)
            }
            _ => return Err(no_such(&node.op)),
        };
        for (k, r) in node.results().enumerate() {
            if s.how[r] != How::Unused {
                self.ids[r.0 as usize] = Some(self.part(all, k as u32, one));
            }
        }
        Ok(())
    }

    fn back(&mut self, from: Option<Block>) -> Result<(), Refusal> {
        let s = self.s;
        let mut values = vec![];
        if let Some(b) = from
            && let Term::Ret(l) = s.f.blocks[b].term
        {
            for v in &s.f.vals[l] {
                values.push(self.value(*v)?);
            }
        }
        let find = |w: &mut Self, wanted: Output, ty: Type| {
            let k = s.face.outputs.iter().position(|o| *o == wanted);
            k.and_then(|k| values.get(k).copied()).unwrap_or_else(|| match (wanted, ty) {
                (Output::Color { part: 3, .. }, Type::F32) => w.m.number(1.0f32.to_bits()),
                (Output::Color { part: 3, .. }, _) => w.m.word(1),
                (_, Type::F32) => w.m.number(0),
                _ => w.m.word(0),
            })
        };
        match s.face.stage {
            Stage::Kernel(_) | Stage::Own => {}
            Stage::Vertex => {
                for k in 0..4 {
                    let v = find(self, Output::Position(k), Type::F32);
                    self.give(0, k, v);
                }
                for (n, l) in s.seen_out.iter().enumerate() {
                    for part in 0..l.parts {
                        let v = find(self, Output::Seen { location: l.location, part }, l.ty);
                        self.give(n + 1, part, v);
                    }
                }
            }
            Stage::Fragment => {
                let keeps = s.face.outputs.iter().position(|o| *o == Output::Keeps);
                let off = self.m.whole(1, -1);
                match (from, keeps) {
                    (None, _) => self.tell("dx.op.discard", Does::Any, op::DISCARD, &[off]),
                    (Some(_), Some(k)) => {
                        let Some(b) = from else { unreachable!() };
                        let Term::Ret(l) = s.f.blocks[b].term else { unreachable!() };
                        if s.f.as_iconst(s.f.vals[l][k]).is_none_or(|k| k & 1 == 0) {
                            let gone = self.binary_of_known(values[k], off);
                            self.tell("dx.op.discard", Does::Any, op::DISCARD, &[gone]);
                        }
                    }
                    _ => {}
                }
                for (n, l) in s.targets.iter().enumerate() {
                    for part in 0..4 {
                        let v = find(self, Output::Color { target: l.location, part }, l.ty);
                        self.give(n, part, v);
                    }
                }
                if s.sets_depth() {
                    let v = find(self, Output::Depth, Type::F32);
                    self.give(s.targets.len(), 0, v);
                }
            }
        }
        self.act(code::RET, vec![]);
        Ok(())
    }
    fn binary_of_known(&mut self, v: V, off: V) -> V {
        let none = self.m.whole(1, 0);
        if v == none { off } else { self.binary(12, v, off) }
    }

    fn sealed(mut self, main: V) -> (Vec<u8>, Vec<u32>) {
        let s = self.s;
        let (kind, letters) = match s.face.stage {
            Stage::Fragment => (0u32, "ps"),
            Stage::Vertex => (1, "vs"),
            Stage::Kernel(_) | Stage::Own => (5, "cs"),
        };
        let word = self.m.int(32);
        let has_raw = self.bound.iter().any(|b| b.shape == RAW);
        let has_writes = matches!(s.face.stage, Stage::Vertex) && self.bound.iter().any(|b| b.class == CLASS_UAV);
        let tests_first = matches!(s.face.stage, Stage::Fragment) && s.face.trouble.is_some();
        let flags = (tests_first as i64) << 3 | (has_raw as i64) << 4 | (has_writes as i64) << 16 | (self.near.is_some() as i64) << 19;
        let mut classes: [Vec<Option<u32>>; 4] = Default::default();
        for b in self.bound.clone() {
            let (name, inner) = match (b.class, b.shape) {
                (CLASS_CBV, _) => {
                    let row = self.m.kind(Of::Vector(4, word));
                    ("given", self.m.kind(Of::List(s.face.given.div_ceil(16).max(1), row)))
                }
                (CLASS_SAMPLER, _) => (if b.register == COMPARES { "struct.SamplerComparisonState" } else { "struct.SamplerState" }, word),
                (CLASS_UAV, RAW) => ("struct.RWByteAddressBuffer", word),
                (CLASS_UAV, _) => {
                    let real = self.m.real();
                    ("class.RWTexture2D", self.m.kind(Of::Vector(4, real)))
                }
                (_, PICTURE) => {
                    let real = self.m.real();
                    ("class.Texture2D", self.m.kind(Of::Vector(4, real)))
                }
                (_, NUMBERS) => ("class.Texture2D.of.numbers", self.m.kind(Of::Vector(4, word))),
                _ => ("struct.ByteAddressBuffer", word),
            };
            let of = self.m.record(name, vec![inner]);
            let to = self.m.pointer(of, 0);
            let none = self.m.undef(to);
            let id = classes[b.class].len() as i64;
            let mut all = vec![Some(self.m.note_of(32, id)), Some(self.m.note(Note::Value(to, none))), Some(self.m.text(""))];
            for k in [b.space, b.register, 1] {
                all.push(Some(self.m.note_of(32, k as i64)));
            }
            match b.class {
                CLASS_SRV => {
                    all.push(Some(self.m.note_of(32, (b.shape & 0xffff) as i64)));
                    all.push(Some(self.m.note_of(32, 0)));
                    all.push(if b.shape != RAW {
                        let (tag, real) = (self.m.note_of(32, 0), self.m.note_of(32, if b.shape == PICTURE { 9 } else { 5 }));
                        Some(self.m.notes(&[tag, real]))
                    } else {
                        None
                    });
                }
                CLASS_UAV => {
                    all.push(Some(self.m.note_of(32, b.shape as i64)));
                    let no = self.m.note_of(1, 0);
                    all.extend([Some(no), Some(no), Some(no)]);
                    all.push(if b.shape == RAW {
                        None
                    } else {
                        let (tag, real) = (self.m.note_of(32, 0), self.m.note_of(32, 9));
                        Some(self.m.notes(&[tag, real]))
                    });
                }
                CLASS_CBV => all.extend([Some(self.m.note_of(32, s.face.given.next_multiple_of(16).max(16) as i64)), None]),
                _ => all.extend([Some(self.m.note_of(32, (b.register == COMPARES) as i64)), None]),
            }
            classes[b.class].push(Some(self.m.note(Note::List(all))));
        }
        let (one, zero, six) = (self.m.note_of(32, 1), self.m.note_of(32, 0), self.m.note_of(32, 6));
        let version = self.m.notes(&[one, zero]);
        self.m.name("dx.version", version);
        let seven = self.m.note_of(32, 7);
        let checked = self.m.notes(&[one, seven]);
        self.m.name("dx.valver", checked);
        let stage = self.m.text(letters);
        let model = self.m.notes(&[stage, six, zero]);
        self.m.name("dx.shaderModel", model);
        let resources = if self.bound.is_empty() {
            None
        } else {
            let all: Vec<Option<u32>> = classes.iter().map(|c| if c.is_empty() { None } else { Some(self.m.note(Note::List(c.clone()))) }).collect();
            let all = self.m.note(Note::List(all));
            self.m.name("dx.resources", all);
            Some(all)
        };
        let (table, taken_rows, given_rows) = self.reaches();
        if !matches!(s.face.stage, Stage::Kernel(_)) {
            let mut all = vec![taken_rows * 4, given_rows.1];
            all.extend(&table);
            let list = self.m.kind(Of::List(all.len() as u32, word));
            let all: Vec<V> = all.iter().map(|k| self.m.word(*k)).collect();
            let all = self.m.list(list, all);
            let n = self.m.note(Note::Value(list, all));
            let n = self.m.notes(&[n]);
            self.m.name("dx.viewIdState", n);
        }
        let mut sides = vec![];
        for side in [std::mem::take(&mut self.taken), std::mem::take(&mut self.given)] {
            let own: Vec<Option<u32>> = side.iter().enumerate().map(|(k, e)| Some(self.element(k, e))).collect();
            sides.push((side, if own.is_empty() { None } else { Some(self.m.note(Note::List(own))) }));
        }
        let faces = if matches!(s.face.stage, Stage::Kernel(_)) { None } else { Some(self.m.note(Note::List(vec![sides[0].1, sides[1].1, None]))) };
        let mut facts = vec![];
        if flags != 0 {
            facts.extend([self.m.note_of(32, 0), self.m.note_of(64, flags)]);
        }
        if let Stage::Kernel(n) = s.face.stage {
            let (n, down, one, four) = (self.m.note_of(32, n as i64), self.m.note_of(32, s.face.down as i64), self.m.note_of(32, 1), self.m.note_of(32, 4));
            facts.extend([four, self.m.notes(&[n, down, one])]);
        }
        let facts = if facts.is_empty() { None } else { Some(self.m.notes(&facts)) };
        let to = self.m.kind_of(main);
        let entry = self.m.note(Note::Value(to, main));
        let name = self.m.text("main");
        let entry = self.m.note(Note::List(vec![Some(entry), Some(name), faces, resources, facts]));
        self.m.name("dx.entryPoints", entry);

        let first = sides[0].0.iter().position(|e| e.kind == 0);
        let last = sides[0].0.iter().filter(|e| self.may_be_level(e)).map(|e| e.index).max();
        let (facts, modes) = self.facts_of_pipeline(kind, &sides[0].0, &sides[1].0, taken_rows, given_rows.0, &table);
        let (code, turns) = self.m.print();
        let mut parts = vec![
            Part { name: *b"SFI0", data: (if has_writes { 4u64 } else { 0 } | if self.near.is_some() { 0x4000 } else { 0 }).to_le_bytes().to_vec() },
            Part { name: *b"ISG1", data: signature(&sides[0].0, false) },
            Part { name: *b"OSG1", data: signature(&sides[1].0, true) },
            Part { name: *b"PSV0", data: facts },
        ];
        let from = |parts: &[Part]| 32 + PARTS * 4 + parts.iter().map(|p| 8 + p.data.len()).sum::<usize>() + 8;
        let mut places = vec![];
        if let (Some(first), Some(last)) = (first, last) {
            let code_at = (from(&parts) + HEAD_OF_CODE) as u32 * 8;
            places.extend((0..=last).rev().map(|l| turns.places.iter().find(|p| p.0 == l).map_or(0, |p| code_at + p.1)));
            let facts_at = from(&parts[..PARTS - 2]);
            places.extend([(facts_at + modes + first * 16) as u32, turns.by]);
        }
        parts.push(Part { name: *b"DXIL", data: program(kind, code) });
        (container(&parts), places)
    }
    fn may_be_level(&self, e: &Element) -> bool {
        matches!(self.s.face.stage, Stage::Fragment) && e.kind == 0 && e.mode == BETWEEN
    }
    fn element(&mut self, k: usize, e: &Element) -> u32 {
        let three = self.m.note_of(32, 3);
        let used = self.m.note_of(32, e.used as i64);
        let more = self.m.notes(&[three, used]);
        let index = self.m.note_of(32, e.index as i64);
        let index = self.m.notes(&[index]);
        let mode = if self.may_be_level(e) {
            let (kind, own, level) = (self.m.int(8), self.m.whole(8, e.mode as i64), self.m.whole(8, LEVEL as i64));
            self.m.note(Note::Either(kind, own, level, e.index))
        } else {
            self.m.note_of(8, e.mode as i64)
        };
        let all = [
            self.m.note_of(32, k as i64),
            self.m.text(e.name),
            self.m.note_of(8, if e.ty == Type::F32 { 9 } else { 5 }),
            self.m.note_of(8, e.kind as i64),
            index,
            mode,
            self.m.note_of(32, 1),
            self.m.note_of(8, e.parts as i64),
            self.m.note_of(32, e.row as i32 as i64),
            self.m.note_of(8, if e.row == NO_ROW { -1 } else { 0 }),
            more,
        ];
        self.m.notes(&all)
    }
    fn reaches(&self) -> (Vec<u32>, u32, (u32, u32)) {
        let rows = |all: &[Element]| all.iter().filter(|e| e.row != NO_ROW).map(|e| e.row + 1).max().unwrap_or(0);
        let (from, to) = (rows(&self.taken), rows(&self.given));
        let bits = self.given.iter().filter(|e| e.row != NO_ROW).fold(vec![0u32; to.div_ceil(8) as usize], |mut m, e| {
            m[e.row as usize / 8] |= ((1u32 << e.parts) - 1) << (e.row % 8 * 4);
            m
        });
        let mut table = vec![];
        for row in 0..from {
            for part in 0..4 {
                let is_there = self.taken.iter().any(|e| e.row == row && part < e.parts);
                table.extend(bits.iter().map(|b| if is_there { *b } else { 0 }));
            }
        }
        (table, from, (to, to * 4))
    }
    fn facts_of_pipeline(&self, kind: u32, taken: &[Element], given: &[Element], from: u32, to: u32, table: &[u32]) -> (Vec<u8>, usize) {
        let s = self.s;
        let mut out: Vec<u8> = vec![];
        let word = |out: &mut Vec<u8>, k: u32| out.extend(k.to_le_bytes());
        word(&mut out, 48);
        out.extend([(kind == 1 || s.sets_depth()) as u8, 0, 0, 0]);
        out.extend([0; 12]);
        word(&mut out, 0);
        word(&mut out, u32::MAX);
        out.extend([kind as u8, 0, 0, 0, taken.len() as u8, given.len() as u8, 0, from as u8, to as u8, 0, 0, 0]);
        let n = if let Stage::Kernel(n) = s.face.stage { [n, s.face.down, 1] } else { [0; 3] };
        n.iter().for_each(|k| word(&mut out, *k));
        word(&mut out, self.bound.len() as u32);
        if !self.bound.is_empty() {
            word(&mut out, 24);
            for class in [CLASS_CBV, CLASS_SAMPLER, CLASS_SRV, CLASS_UAV] {
                for b in self.bound.iter().filter(|b| b.class == class) {
                    let what = match (b.class, b.shape) {
                        (CLASS_CBV, _) => 2,
                        (CLASS_SAMPLER, _) => 1,
                        (CLASS_UAV, RAW) => 7,
                        (CLASS_UAV, _) => 6,
                        (_, PICTURE | NUMBERS) => 3,
                        _ => 4,
                    };
                    [what, b.space, b.register, b.register, b.shape & 0xffff, 0].iter().for_each(|k| word(&mut out, *k));
                }
            }
        }
        let mut names = vec![0u8];
        let mut indices: Vec<u32> = vec![];
        let mut own = vec![];
        for e in taken.iter().chain(given) {
            let name = if e.kind == 0 {
                let at = names.windows(e.name.len() + 1).position(|w| w == [e.name.as_bytes(), &[0]].concat());
                at.unwrap_or_else(|| {
                    names.extend(e.name.as_bytes());
                    names.push(0);
                    names.len() - e.name.len() - 1
                })
            } else {
                0
            };
            let index = indices.iter().position(|k| *k == e.index).unwrap_or_else(|| {
                indices.push(e.index);
                indices.len() - 1
            });
            own.extend((name as u32).to_le_bytes());
            own.extend((index as u32).to_le_bytes());
            own.extend([1, if e.row == NO_ROW { 0 } else { e.row as u8 }, e.parts | ((e.row != NO_ROW) as u8) << 6, e.kind as u8, if e.ty == Type::F32 { 3 } else { 1 }, e.mode as u8, 0, 0]);
        }
        names.resize(names.len().next_multiple_of(4), 0);
        word(&mut out, names.len() as u32);
        out.extend(names);
        word(&mut out, indices.len() as u32);
        indices.iter().for_each(|k| word(&mut out, *k));
        if !own.is_empty() {
            word(&mut out, 16);
        }
        let modes = out.len() + MODE_OF_ELEMENT;
        out.extend(own);
        if from > 0 && to > 0 {
            table.iter().for_each(|k| word(&mut out, *k));
        }
        (out, modes)
    }
}

fn signature(all: &[Element], gives: bool) -> Vec<u8> {
    let mut out = vec![];
    let head = 8 + all.len() * 32;
    let mut names: Vec<u8> = vec![];
    out.extend((all.len() as u32).to_le_bytes());
    out.extend(8u32.to_le_bytes());
    for e in all {
        let text = [e.name.as_bytes(), &[0]].concat();
        let at = names.windows(text.len()).position(|w| w == text).unwrap_or_else(|| {
            names.extend(&text);
            names.len() - text.len()
        });
        let known = match e.kind {
            1 => 6,
            2 => 8,
            3 => 1,
            13 => 9,
            16 => 64,
            17 => 65,
            _ => 0,
        };
        for k in [0, (head + at) as u32, e.index, known, if e.ty == Type::F32 { 3 } else { 1 }, e.row] {
            out.extend(k.to_le_bytes());
        }
        let mask = (1u8 << e.parts) - 1;
        out.extend([mask, if gives { 15 & !e.used } else { e.used }, 0, 0]);
        out.extend(0u32.to_le_bytes());
    }
    out.extend(names);
    out.resize(out.len().next_multiple_of(4), 0);
    out
}

fn program(kind: u32, code: Vec<u8>) -> Vec<u8> {
    let mut out = vec![];
    for k in [kind << 16 | 6 << 4, (24 + code.len() as u32) / 4, 0x4c49_5844, 0x100, 16, code.len() as u32] {
        out.extend(k.to_le_bytes());
    }
    out.extend(code);
    out
}
