use crate::legal::{Refusal, TROUBLE};
use crate::tree::{Step, Tree};
use dream_base::{IndexVec, Span};
use dream_ir::{Block, Callee, CastOp, Def, Function, GlobalId, Inst, InstId, Module, Slot, Term, Type, Value};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Kernel(u32),
    Vertex,
    Fragment,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Input {
    Buffer { place: u32, access: Access },
    Given,
    Picture { place: u32 },
    Index,
    Vertex,
    Instance,
    Pixel(u8),
    Front,
    Seen { location: u32, part: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Reads,
    Writes,
    Shares,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Output {
    Keeps,
    Position(u8),
    Seen { location: u32, part: u8 },
    Color(u8),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Interface {
    pub stage: Stage,
    pub group: u32,
    pub inputs: Vec<Input>,
    pub outputs: Vec<Output>,
    pub given: u32,
    pub given_at: u32,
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
    Given,
    Slot(Slot),
    Global(GlobalId),
}

#[derive(Clone, Copy, Debug)]
pub struct At {
    pub home: Home,
    pub index: Value,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Seat {
    pub location: u32,
    pub parts: u8,
    pub ty: Type,
}

pub struct Shader<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub face: &'a Interface,
    pub tree: Tree,
    pub how: IndexVec<Value, How>,
    pub at: IndexVec<Value, Option<At>>,
    pub homes: Vec<(Home, Type)>,
    pub seen_in: Vec<Seat>,
    pub seen_out: Vec<Seat>,
}

const DEEPEST: u32 = 20;

pub fn writes(op: &Inst) -> bool {
    matches!(op, Inst::Store(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..) | Inst::AtomicLoad(..) | Inst::Call(..))
}

impl<'a> Shader<'a> {
    pub fn new(m: &'a Module, f: &'a Function, face: &'a Interface, tree: Tree, repeats: &dyn Fn(&Inst) -> bool, inlines: bool) -> Result<Shader<'a>, Refusal> {
        let n = f.values.len();
        let mut s = Shader { m, f, face, tree, how: IndexVec::from_elem(How::Unused, n), at: IndexVec::from_elem(None, n), homes: vec![], seen_in: vec![], seen_out: vec![] };
        s.addresses()?;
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

    fn addresses(&mut self) -> Result<(), Refusal> {
        let f = self.f;
        let mut votes: Vec<(Home, u32, u32)> = vec![];
        for b in f.blocks.iter() {
            for &i in &b.insts {
                if let Inst::Addr { base, index, scale: 4, disp: 0 } = f.insts[i].op
                    && index.is_some()
                {
                    let home = match f.def_inst(base) {
                        Some(Inst::SlotAddr(s, 0)) => Some(Home::Slot(s)),
                        Some(Inst::GlobalAddr(g, 0)) => Some(Home::Global(g)),
                        _ => match self.input(base) {
                            Some(Input::Buffer { place, .. }) => Some(Home::Buffer(place)),
                            Some(Input::Given) => Some(Home::Given),
                            _ => None,
                        },
                    };
                    let index = if let Some(Inst::Cast(CastOp::Zext, _, word)) = f.def_inst(index) { word } else { index };
                    self.at[f.insts[i].first] = home.map(|home| At { home, index });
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
                let k = votes.iter().position(|v| v.0 == at.home).unwrap_or_else(|| {
                    votes.push((at.home, 0, 0));
                    votes.len() - 1
                });
                if ty == Type::F32 {
                    votes[k].1 += 1;
                } else {
                    votes[k].2 += 1;
                }
            }
        }
        votes.sort_by_key(|v| v.0);
        let shared = |h: Home| self.is_shared(h);
        self.homes = votes.into_iter().map(|(h, floats, words)| (h, if floats > 0 && words == 0 && !shared(h) && h != Home::Given && self.is_plain(h) { Type::F32 } else { Type::I32 })).collect();
        Ok(())
    }
    pub fn is_shared(&self, h: Home) -> bool {
        matches!(h, Home::Buffer(place) if self.face.inputs.contains(&Input::Buffer { place, access: Access::Shares }))
    }
    fn is_plain(&self, h: Home) -> bool {
        let Home::Global(g) = h else { return true };
        self.table(g).iter().all(|w| f32::from_bits(*w).is_finite() && *w != 1 << 31)
    }
    pub fn kind(&self, h: Home) -> Type {
        self.homes.iter().find(|x| x.0 == h).map_or(Type::I32, |x| x.1)
    }

    fn uses(&mut self, repeats: &dyn Fn(&Inst) -> bool, inlines: bool) {
        let f = self.f;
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
                f.operands(&op, |v| {
                    let index = self.at[v].map(|a| a.index);
                    for v in [Some(v), index].into_iter().flatten() {
                        count[v] = if twice { MANY } else { count[v].saturating_add(1) };
                        user[v] = (b, k as u32);
                    }
                });
            }
            f.term_operands(&f.blocks[b].term, |v| {
                count[v] = count[v].saturating_add(1);
                user[v] = (b, f.blocks[b].insts.len() as u32);
            });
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
                if count[v] == 0 {
                    self.how[v] = How::Unused;
                    continue;
                }
                let constant = matches!(node.op, Inst::Iconst(..) | Inst::Fconst(..));
                if constant || self.at[v].is_some() || matches!(node.op, Inst::SlotAddr(..) | Inst::GlobalAddr(..)) {
                    self.how[v] = How::Inline;
                    continue;
                }
                let moves = inlines && count[v] == 1 && user[v].0 == b && heights[k] <= DEEPEST;
                let to = if moves { place[user[v].1 as usize] as usize } else { k };
                let still = !matches!(node.op, Inst::Load(..)) || wrote[to] == wrote[k + 1];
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
            Inst::Call(Callee::Func(g), _) => Some(self.m.decls[*g].name.strip_prefix("gpu.").unwrap_or("")),
            _ => None,
        }
    }

    fn scopes(&mut self) {
        let f = self.f;
        let mut scope_of: IndexVec<Block, u32> = IndexVec::from_elem(u32::MAX, f.blocks.len());
        let mut parents = vec![u32::MAX];
        fn walk(steps: &[Step], own: u32, parents: &mut Vec<u32>, of: &mut IndexVec<Block, u32>) {
            for s in steps {
                match s {
                    Step::Run(b) => of[*b] = own,
                    Step::If(_, a, b) => {
                        for side in [a, b] {
                            parents.push(own);
                            let k = parents.len() as u32 - 1;
                            walk(side, k, parents, of);
                        }
                    }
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
                for v in [Some(v), self.at[v].map(|a| a.index)].into_iter().flatten() {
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
            if let Output::Seen { location, part } = o {
                add(&mut self.seen_out, *location, *part, *ty);
            }
        }
    }

    pub fn takes(&self, wanted: Input) -> bool {
        self.f.blocks[Function::ENTRY].params.iter().zip(&self.face.inputs).any(|(v, i)| *i == wanted && self.how[*v] == How::Input)
    }
    pub fn moves(&self, b: Block) -> Vec<(Value, Value)> {
        let Term::Jump(t) = self.f.blocks[b].term else { return vec![] };
        let all = self.f.blocks[t.block].params.iter().copied().zip(self.f.vals[t.args].iter().copied());
        all.filter(|(p, a)| self.how[*p] == How::Param && p != a).collect()
    }
    pub fn reads(&self, v: Value, wanted: Value) -> bool {
        if v == wanted {
            return true;
        }
        if self.how[v] != How::Inline {
            return false;
        }
        let Def::Inst(i, _) = self.f.values[v].def else { return false };
        let mut found = self.at[v].is_some_and(|a| self.reads(a.index, wanted));
        self.f.operands(&self.f.insts[i].op, |x| found |= self.reads(x, wanted));
        found
    }
    pub fn tells(&self, i: InstId) -> bool {
        matches!(self.f.insts[i].op, Inst::Call(Callee::Func(g), _) if self.m.decls[g].name == TROUBLE)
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

