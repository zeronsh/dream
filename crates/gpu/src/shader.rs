use crate::needs::Unfit;
use crate::drops::{BAD, DROP};
use crate::legal::{PUT, Refusal, TROUBLE};
use crate::shapes::{At, Part, Shape, Whole, Wholes};
use crate::tree::{Step, Tree};
use crate::sure;
use dream_base::{FxHashMap, IndexVec, Span};
use dream_ir::{BinOp, Block, Callee, CastOp, Def, Function, GlobalId, Inst, InstId, Module, Slot, Term, Type, Value};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Kernel(u32),
    Vertex,
    Fragment,
    Own,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Input {
    Buffer { place: u32, access: Access, size: u32 },
    Shared { place: u32, access: Access, size: u32 },
    Given,
    Picture { place: u32 },
    Shadow { place: u32 },
    Numbers { place: u32 },
    Canvas { place: u32 },
    Column,
    Row,
    Index,
    Group,
    Lane,
    Vertex,
    Instance,
    Pixel(u8),
    Front,
    Seen { location: u32, part: u8 },
    Own(u32),
    Lent(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Access {
    Reads,
    Writes,
    Shares,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Output {
    Keeps,
    Position(u8),
    Seen { location: u32, part: u8 },
    Color { target: u32, part: u8 },
    Depth,
}

pub const GIVEN_FAR: u32 = 2;
pub const MOST_GIVEN_AS_WORDS: u32 = 80;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Interface {
    pub stage: Stage,
    pub down: u32,
    pub group: u32,
    pub inputs: Vec<Input>,
    pub outputs: Vec<Output>,
    pub given: u32,
    pub given_at: u32,
    pub count_at: Option<u32>,
    pub trouble: Option<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    Unused,
    Inline,
    Let,
    Kept,
    Param,
    Input,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Home {
    Buffer(u32),
    Shared(u32),
    Given,
    Slot(Slot),
    Global(GlobalId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Seat {
    pub location: u32,
    pub parts: u8,
    pub ty: Type,
}

pub type Reads = Vec<(u32, Vec<(At, Type)>)>;

pub struct Shader<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub face: &'a Interface,
    pub tree: Tree,
    pub how: IndexVec<Value, How>,
    pub at: IndexVec<Value, Option<At>>,
    pub homes: Vec<(Home, Shape)>,
    pub wholes: Vec<Whole>,
    pub whole_of: FxHashMap<InstId, (usize, u8)>,
    pub seen_in: Vec<Seat>,
    pub seen_out: Vec<Seat>,
    pub targets: Vec<Seat>,
    pub whole: sure::Whole,
    pub reads: Reads,
    pub is_exact: bool,
}

const DEEPEST: u32 = 20;

pub fn writes(op: &Inst) -> bool {
    matches!(op, Inst::Store(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..) | Inst::AtomicLoad(..) | Inst::Call(..))
}

impl<'a> Shader<'a> {
    pub fn new(m: &'a Module, f: &'a Function, face: &'a Interface, tree: Tree, repeats: &dyn Fn(&Inst) -> bool, inlines: bool, packs: bool, by_others: &Reads) -> Result<Shader<'a>, Refusal> {
        let n = f.values.len();
        let mut s = Shader { m, f, face, tree, how: IndexVec::from_elem(How::Unused, n), at: IndexVec::from_elem(None, n), homes: vec![], wholes: vec![], whole_of: FxHashMap::default(), seen_in: vec![], seen_out: vec![], targets: vec![], whole: sure::whole(m, f, Unfit::MayNotRun), reads: vec![], is_exact: false };
        s.addresses(packs, inlines, by_others)?;
        s.uses(repeats, inlines);
        s.scopes();
        s.seats();
        Ok(s)
    }

    fn input(&self, v: Value) -> Option<Input> {
        match self.f.values[v].def {
            Def::Param(Function::ENTRY, k) => Some(self.face.inputs[k as usize]),
            _ => None,
        }
    }

    fn placed(&self, p: Value) -> Option<At> {
        match self.f.def_inst(p) {
            Some(Inst::SlotAddr(s, o)) => Some(At::start(Home::Slot(s), o / 4)),
            Some(Inst::GlobalAddr(g, o)) => Some(At::start(Home::Global(g), o / 4)),
            Some(Inst::Addr { base, index, scale, disp }) => {
                let index = if index.is_some() && let Some(Inst::Cast(CastOp::Zext, _, word)) = self.f.def_inst(index) { word } else { index };
                self.placed(base)?.moved(index, scale, disp)
            }
            Some(_) => None,
            None => match self.input(p) {
                Some(Input::Buffer { place, .. }) => Some(At::start(Home::Buffer(place), 0)),
                Some(Input::Shared { place, .. }) => Some(At::start(Home::Shared(place), 0)),
                Some(Input::Given) => Some(At::start(Home::Given, 0)),
                Some(Input::Lent(at)) => Some(At::start(Home::Given, at as i32 / 4)),
                _ => None,
            },
        }
    }
    fn addresses(&mut self, packs: bool, joins_shared: bool, by_others: &Reads) -> Result<(), Refusal> {
        let f = self.f;
        let mut found: Vec<(Home, Vec<(At, Type)>)> = vec![];
        for b in f.blocks.iter() {
            for &i in &b.insts {
                if let Inst::Addr { .. } = f.insts[i].op {
                    self.at[f.insts[i].first] = self.placed(f.insts[i].first);
                }
                let (p, ty) = match f.insts[i].op {
                    Inst::Load(ty, p, 0, _) => (p, ty),
                    Inst::Store(v, p, 0, _) => (p, f.ty(v)),
                    Inst::AtomicLoad(ty, p, _) => (p, ty),
                    Inst::AtomicStore(v, p, _) | Inst::AtomicRmw(_, p, v, _) | Inst::CmpXchg(p, v, ..) => (p, f.ty(v)),
                    Inst::Load(..) | Inst::Store(..) => return Err(Refusal { message: "an access did not become one of a word".into(), span: f.spans[i] }),
                    _ => continue,
                };
                let Some(at) = self.at[p] else { return Err(Refusal { message: "an address has no home".into(), span: f.spans[i] }) };
                let ty = if ty == Type::F32 { ty } else { Type::I32 };
                match found.iter_mut().find(|h| h.0 == at.home) {
                    Some(h) => h.1.push((at, ty)),
                    None => found.push((at.home, vec![(at, ty)])),
                }
            }
        }
        for (place, more) in by_others {
            match found.iter_mut().find(|h| h.0 == Home::Buffer(*place)) {
                Some(h) if self.face.stage == Stage::Own => h.1.clone_from(more),
                Some(h) => h.1.extend(more),
                None => found.push((Home::Buffer(*place), more.clone())),
            }
        }
        self.reads = found.iter().filter_map(|(h, all)| if let Home::Buffer(place) = h { Some((*place, all.clone())) } else { None }).collect();
        found.sort_by_key(|v| v.0);
        self.homes = found
            .into_iter()
            .map(|(h, all)| {
                let shape = match h {
                    Home::Given => Some(Shape { stride: 4, parts: vec![Part { at: 0, lanes: 4, ty: Type::I32 }] }).filter(|_| all.iter().all(|(at, _)| at.terms().all(|t| t.1 % 4 == 0))),
                    Home::Buffer(_) if !self.is_shared(h) => Shape::found(self.size_of(h) / 4, &all, packs),
                    Home::Shared(place) if joins_shared && !self.is_shared(h) => Shape::found(self.shared_words(place), &all, packs).filter(|s| s.is_one() && matches!(s.stride, 2 | 4)),
                    _ => None,
                };
                let is_real = all.iter().all(|a| a.1 == Type::F32) && !self.is_shared(h) && h != Home::Given && self.is_plain(h);
                (h, shape.unwrap_or_else(|| Shape::plain(if is_real { Type::F32 } else { Type::I32 })))
            })
            .collect();
        let mut wholes = self.wholes_now();
        if self.leaves_partly_written(&wholes) {
            wholes = self.wholes_now();
        }
        (self.wholes, self.whole_of) = (wholes.all, wholes.of);
        Ok(())
    }
    fn wholes_now(&self) -> Wholes {
        let f = self.f;
        let mut wholes = Wholes::default();
        let place_of = |p: Value| self.at[p];
        let shape_of = |h: Home| self.shape(h).filter(|s| s.stride > 1 && h != Home::Given).cloned();
        let changes = |op: &Inst| match op {
            Inst::Call(_, args) if self.puts(op).is_some() => Some(self.at_start(f.vals[*args][0])),
            _ => self.meets(op).then_some(None),
        };
        f.blocks.ids().for_each(|b| Wholes::find(f, b, &place_of, &shape_of, &changes, &mut wholes));
        wholes
    }
    fn leaves_partly_written(&mut self, wholes: &Wholes) -> bool {
        let f = self.f;
        let mut found = false;
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let Inst::Store(_, p, ..) = f.insts[*i].op else { continue };
            let Some(At { home: home @ Home::Shared(_), .. }) = self.at[p] else { continue };
            let own = &mut self.homes.iter_mut().find(|h| h.0 == home).unwrap().1;
            if own.stride > 1 && !wholes.of.contains_key(i) {
                *own = Shape::plain(own.parts[0].ty);
                found = true;
            }
        }
        found
    }
    fn size_of(&self, h: Home) -> u32 {
        self.face.inputs.iter().find_map(|i| if let Input::Buffer { place, size, .. } = i { (Home::Buffer(*place) == h).then_some(*size) } else { None }).unwrap_or(0)
    }
    pub fn shape(&self, h: Home) -> Option<&Shape> {
        self.homes.iter().find(|x| x.0 == h).map(|x| &x.1)
    }
    pub fn kind(&self, at: &At) -> Type {
        self.shape(at.home).map_or(Type::I32, |s| s.parts[s.reached(at).part].ty)
    }
    pub fn lanes(&self, at: &At) -> u8 {
        self.shape(at.home).map_or(1, |s| s.parts[s.reached(at).part].lanes)
    }
    pub fn whole_at(&self, i: InstId) -> Option<(usize, &Whole, bool)> {
        let (k, _) = self.whole_of.get(&i)?;
        Some((*k, &self.wholes[*k], self.wholes[*k].shown_at == i))
    }
    pub fn is_shared(&self, h: Home) -> bool {
        self.face.inputs.iter().any(|i| match i {
            Input::Buffer { place, access: Access::Shares, .. } => h == Home::Buffer(*place),
            Input::Shared { place, access: Access::Shares, .. } => h == Home::Shared(*place),
            _ => false,
        })
    }
    fn is_plain(&self, h: Home) -> bool {
        let Home::Global(g) = h else { return true };
        self.table(g).iter().all(|w| f32::from_bits(*w).is_finite() && *w != 1 << 31)
    }

    fn rests_on(&self, i: InstId, each: impl FnMut(Value)) {
        if self.face.trouble.is_some() || !self.tells(i) {
            self.f.operands(&self.f.insts[i].op, each);
        }
    }

    fn is_silent(&self, i: InstId) -> bool {
        let op = &self.f.insts[i].op;
        op.is_pure() || self.is_pure_call(op) || matches!(op, Inst::Load(..)) && self.whole_at(i).is_none()
    }

    fn needed(&self) -> IndexVec<Value, bool> {
        let f = self.f;
        let mut is_needed = IndexVec::from_elem(false, f.values.len());
        let mut open: Vec<Value> = vec![];
        let mut handed: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
        for b in f.blocks.iter() {
            b.insts.iter().filter(|i| !self.is_silent(**i)).for_each(|i| self.rests_on(*i, |v| open.push(v)));
            match b.term {
                Term::Jump(t) => f.blocks[t.block].params.iter().zip(&f.vals[t.args]).for_each(|(p, a)| handed.entry(*p).or_default().push(*a)),
                _ => f.term_operands(&b.term, |v| open.push(v)),
            }
        }
        while let Some(v) = open.pop() {
            if !std::mem::replace(&mut is_needed[v], true) {
                match f.values[v].def {
                    Def::Inst(i, _) => self.rests_on(i, |v| open.push(v)),
                    Def::Param(..) => open.extend(handed.remove(&v).unwrap_or_default()),
                }
            }
        }
        is_needed
    }

    fn uses(&mut self, repeats: &dyn Fn(&Inst) -> bool, inlines: bool) {
        let f = self.f;
        let is_needed = inlines.then(|| self.needed());
        let n = f.values.len();
        const MANY: u32 = u32::MAX;
        let mut user: IndexVec<Value, (Block, u32)> = IndexVec::from_elem((Block::NONE, 0), n);
        let mut count: IndexVec<Value, u32> = IndexVec::from_elem(0, n);
        for b in f.blocks.ids() {
            for (k, &i) in f.blocks[b].insts.iter().enumerate() {
                let op = f.insts[i].op;
                let twice = repeats(&op);
                if f.insts[i].count == 1 && self.at[f.insts[i].first].is_some() {
                    continue;
                }
                if is_needed.as_ref().is_some_and(|n| self.is_silent(i) && f.insts[i].results().all(|v| !n[v])) {
                    continue;
                }
                let told_by_another = self.whole_at(i).is_some_and(|w| !w.2);
                self.rests_on(i, |v| {
                    let mut use_of = |v: Value| {
                        count[v] = if twice { MANY } else { count[v].saturating_add(1) };
                        user[v] = (b, k as u32);
                    };
                    if let Some(at) = self.at[v] {
                        if !told_by_another {
                            at.terms().for_each(|t| use_of(t.0));
                        }
                        return;
                    }
                    use_of(v);
                });
            }
            let mut at_the_end = |v: Value| {
                count[v] = count[v].saturating_add(1);
                user[v] = (b, f.blocks[b].insts.len() as u32);
            };
            match (f.blocks[b].term, &is_needed) {
                (Term::Jump(t), Some(is_needed)) => f.blocks[t.block].params.iter().zip(&f.vals[t.args]).filter(|(p, _)| is_needed[**p]).for_each(|(_, a)| at_the_end(*a)),
                (term, _) => f.term_operands(&term, at_the_end),
            }
        }
        for b in f.blocks.ids() {
            for (k, &v) in f.blocks[b].params.iter().enumerate() {
                self.how[v] = match (b, count[v]) {
                    (_, 0) => How::Unused,
                    (Function::ENTRY, _) => {
                        debug_assert!(k < self.face.inputs.len());
                        How::Input
                    }
                    _ => How::Param,
                };
            }
            let insts = &f.blocks[b].insts;
            let mut heights = vec![0u32; insts.len()];
            let mut own: dream_base::FxHashMap<Value, u32> = Default::default();
            for (k, &i) in insts.iter().enumerate() {
                let node = f.insts[i];
                let mut h = 0;
                f.operands(&node.op, |v| h = h.max(own.get(&v).copied().unwrap_or(0)));
                heights[k] = h + 1;
                if node.count == 1 && count[node.first] == 1 && h < DEEPEST {
                    own.insert(node.first, h + 1);
                }
            }
            let mut wrote = vec![0u32; insts.len() + 2];
            for (k, &i) in insts.iter().enumerate() {
                wrote[k + 1] = wrote[k] + writes(&f.insts[i].op) as u32;
            }
            wrote[insts.len() + 1] = wrote[insts.len()];
            let mut place: Vec<u32> = (0..insts.len() as u32 + 1).collect();
            for (k, i) in insts.iter().enumerate() {
                if matches!(f.insts[*i].op, Inst::Store(..))
                    && let Some((_, whole, _)) = self.whole_at(*i)
                {
                    place[k] = insts.iter().position(|x| *x == whole.shown_at).unwrap() as u32;
                }
            }
            for (k, &i) in insts.iter().enumerate().rev() {
                let node = f.insts[i];
                if node.count == 0 {
                    continue;
                }
                let v = node.first;
                let effect = writes(&node.op) && !self.is_pure_call(&node.op);
                if node.count > 1 || effect {
                    for r in node.results() {
                        self.how[r] = if count[r] > 0 { How::Let } else { How::Unused };
                    }
                    continue;
                }
                if self.at[v].is_some() {
                    self.how[v] = How::Inline;
                    continue;
                }
                if count[v] == 0 {
                    self.how[v] = How::Unused;
                    continue;
                }
                let constant = matches!(node.op, Inst::Iconst(..) | Inst::Fconst(..));
                if constant || matches!(node.op, Inst::SlotAddr(..) | Inst::GlobalAddr(..)) {
                    self.how[v] = How::Inline;
                    continue;
                }
                let moves = inlines && count[v] == 1 && user[v].0 == b && heights[k] <= DEEPEST;
                let to = if moves { place[user[v].1 as usize] as usize } else { k };
                let still = !matches!(node.op, Inst::Load(..)) || self.whole_of.contains_key(&i) || wrote[to] == wrote[k + 1];
                if moves && still {
                    place[k] = to as u32;
                    self.how[v] = How::Inline;
                } else {
                    self.how[v] = How::Let;
                }
            }
        }
    }
    pub fn is_pure_call(&self, op: &Inst) -> bool {
        matches!(op, Inst::Call(Callee::Func(g), _) if self.m.decls[*g].attrs.pure_)
    }
    pub fn called(&self, op: &Inst) -> Option<&str> {
        match op {
            Inst::Call(Callee::Func(g), _) => Some(self.m.decls[*g].name.strip_prefix("gpu.").unwrap_or("").trim_end_matches("_numbers")),
            _ => None,
        }
    }

    fn scopes(&mut self) {
        let f = self.f;
        let mut scope_of: IndexVec<Block, u32> = IndexVec::from_elem(u32::MAX, f.blocks.len());
        let mut parents = vec![u32::MAX];
        fn around_both(mut a: u32, mut b: u32, parents: &[u32]) -> u32 {
            while a != b {
                if a > b {
                    a = parents[a as usize];
                } else {
                    b = parents[b as usize];
                }
            }
            a
        }
        fn walk(steps: &[Step], own: u32, parents: &mut Vec<u32>, of: &mut IndexVec<Block, u32>) {
            for s in steps {
                match s {
                    Step::Run(b) if of[*b] == u32::MAX => of[*b] = own,
                    Step::Run(b) => of[*b] = around_both(of[*b], own, parents),
                    Step::If(_, a, b) => {
                        for side in [a, b] {
                            parents.push(own);
                            let k = parents.len() as u32 - 1;
                            walk(side, k, parents, of);
                        }
                    }
                    Step::Next(a) => walk(a, own, parents, of),
                    Step::Loop(a) => {
                        parents.push(own);
                        let k = parents.len() as u32 - 1;
                        walk(a, k, parents, of);
                    }
                    _ => {}
                }
            }
        }
        walk(&self.tree.steps, 0, &mut parents, &mut scope_of);
        let within = |mut s: u32, out: u32| loop {
            if s == out {
                return true;
            }
            if s == u32::MAX {
                return false;
            }
            s = parents[s as usize];
        };
        let mut made_in: IndexVec<Value, Block> = IndexVec::from_elem(Block::NONE, f.values.len());
        for b in f.blocks.ids() {
            f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results()).for_each(|v| made_in[v] = b);
        }
        let mut kept = vec![];
        for b in f.blocks.ids() {
            let mut look = |v: Value| {
                let terms = self.at[v].map(|a| a.terms);
                for v in terms.into_iter().flatten().map(|t| t.0).filter(|v| v.is_some()).chain([v]) {
                    if self.how[v] == How::Let && !within(scope_of[b], scope_of[made_in[v]]) {
                        kept.push(v);
                    }
                }
            };
            for &i in &f.blocks[b].insts {
                f.operands(&f.insts[i].op, &mut look);
            }
            f.term_operands(&f.blocks[b].term, &mut look);
        }
        kept.into_iter().for_each(|v| self.how[v] = How::Kept);
    }
    fn seats(&mut self) {
        let add = |list: &mut Vec<Seat>, location: u32, part: u8, ty: Type| match list.iter_mut().find(|s| s.location == location) {
            Some(s) => {
                debug_assert!(s.ty == ty);
                s.parts = s.parts.max(part + 1);
            }
            None => list.push(Seat { location, parts: part + 1, ty }),
        };
        let types = self.f.sig.params.iter().map(|p| p.ty);
        for (i, ty) in self.face.inputs.iter().zip(types) {
            if let Input::Seen { location, part } = i {
                add(&mut self.seen_in, *location, *part, ty);
            }
        }
        for (o, ty) in self.face.outputs.iter().zip(&self.f.sig.rets) {
            match o {
                Output::Seen { location, part } => add(&mut self.seen_out, *location, *part, *ty),
                Output::Color { target, part } => add(&mut self.targets, *target, (*part).max(3), *ty),
                _ => {}
            }
        }
    }

    pub fn kind_of_picture(&self, v: Value) -> Type {
        let Def::Param(_, k) = self.f.values[v].def else { return Type::F32 };
        if matches!(self.face.inputs[k as usize], Input::Numbers { .. }) { Type::I32 } else { Type::F32 }
    }
    pub fn sets_depth(&self) -> bool {
        self.face.outputs.contains(&Output::Depth)
    }
    pub fn is_run_counted(&self, a: Value, b: Value) -> bool {
        let is_count = |p: Value| self.at[p].is_some_and(|at| at.home == Home::Given && at.terms().next().is_none() && Some(at.disp as u32 * 4) == self.face.count_at);
        self.input(a) == Some(Input::Index) && matches!(self.f.def_inst(b), Some(Inst::Load(_, p, 0, _)) if is_count(p))
    }
    pub fn takes(&self, wanted: Input) -> bool {
        self.f.blocks[Function::ENTRY].params.iter().zip(&self.face.inputs).any(|(v, i)| *i == wanted && self.how[*v] == How::Input)
    }
    pub fn given(&self, b: Block) -> Vec<(Value, Value)> {
        let Term::Jump(t) = self.f.blocks[b].term else { return vec![] };
        let all = self.f.blocks[t.block].params.iter().copied().zip(self.f.vals[t.args].iter().copied());
        all.filter(|(p, _)| self.how[*p] == How::Param).collect()
    }
    pub fn moves(&self, b: Block) -> Vec<(Value, Value)> {
        self.given(b).into_iter().filter(|(p, a)| p != a).collect()
    }
    pub fn reads(&self, v: Value, wanted: Value) -> bool {
        if v == wanted {
            return true;
        }
        if self.how[v] != How::Inline {
            return false;
        }
        let Def::Inst(i, _) = self.f.values[v].def else { return false };
        let mut found = self.at[v].is_some_and(|a| a.terms().any(|t| self.reads(t.0, wanted)));
        self.f.operands(&self.f.insts[i].op, |x| found |= self.reads(x, wanted));
        found
    }
    pub fn meets(&self, op: &Inst) -> bool {
        matches!(self.called(op), Some("meet" | "meet_far"))
    }
    pub fn meets_far(&self, op: &Inst) -> bool {
        self.called(op) == Some("meet_far")
    }
    pub fn shared_words(&self, place: u32) -> u32 {
        self.face.inputs.iter().find_map(|i| if let Input::Shared { place: own, size, .. } = i { (*own == place).then_some(size.div_ceil(4).max(1)) } else { None }).unwrap()
    }
    pub fn lowest_of_clamped(&self, v: Value, mask: Value) -> Option<u32> {
        let mask = self.f.as_iconst(mask)?;
        let is_clamped = matches!(self.f.def_inst(v), Some(Inst::Bin(BinOp::SMin | BinOp::SMax, ..)));
        (is_clamped && [0xff, 0xffff].contains(&mask)).then(|| (mask as u32).count_ones())
    }
    pub fn is_fixed_number(&self, v: Value) -> bool {
        matches!(self.f.def_inst(v), Some(Inst::Fconst(_, k)) if !f32::from_bits(k as u32).is_nan())
    }
    pub fn are_chosen(&self, a: Value, b: Value) -> bool {
        let f = self.f;
        let both = |own: &[Value]| own.contains(&a) && own.contains(&b);
        let by_order = f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, Inst::Select(_, x, y) if both(&[x, y]) && !self.is_fixed_number(y)));
        let mut met: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
        f.blocks.ids().flat_map(|b| self.given(b)).for_each(|(p, v)| met.entry(p).or_default().push(v));
        by_order || met.values().any(|own| both(own))
    }
    pub fn goes_bad(&self, i: InstId) -> Option<Value> {
        match self.f.insts[i].op {
            Inst::Call(Callee::Func(g), args) if self.m.decls[g].name == BAD => Some(self.f.vals[args][0]),
            _ => None,
        }
    }
    pub fn may_drop(&self, op: &Inst) -> bool {
        !self.is_pure_call(op) && self.called(op).is_some_and(|name| name.starts_with("own"))
    }
    pub fn drops(&self, i: InstId) -> bool {
        matches!(self.f.insts[i].op, Inst::Call(Callee::Func(g), _) if self.m.decls[g].name == DROP)
    }
    pub fn tells(&self, i: InstId) -> bool {
        matches!(self.f.insts[i].op, Inst::Call(Callee::Func(g), _) if self.m.decls[g].name == TROUBLE)
    }
    pub fn puts(&self, op: &Inst) -> Option<u32> {
        let Inst::Call(Callee::Func(g), _) = op else { return None };
        PUT.iter().position(|name| self.m.decls[*g].name == *name).map(|k| 8 << k)
    }
    pub fn at_start(&self, p: Value) -> Option<Home> {
        self.placed(p).map(|at| at.home)
    }
    pub fn slot_words(&self, s: Slot) -> u32 {
        (self.f.slots[s].size / 4).max(1)
    }
    pub fn table(&self, g: GlobalId) -> Vec<u32> {
        let g = &self.m.globals[g];
        let mut all: Vec<u32> = g
            .data
            .chunks(4)
            .map(|b| {
                let mut w = [0; 4];
                w[..b.len()].copy_from_slice(b);
                u32::from_le_bytes(w)
            })
            .collect();
        all.resize((g.data.len() as u64 + g.zeroed).div_ceil(4).max(1) as usize, 0);
        all
    }
}

pub fn no_such(op: &Inst) -> Refusal {
    Refusal { message: format!("needs {op:?}, which has no counterpart on a graphics card"), span: Span::NONE }
}

