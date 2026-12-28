use dream_ir::cfg::reverse_postorder;
use dream_ir::{Block, CastOp, Def, Function, GlobalId, Inst, Slot, Value};
use dream_base::{FxHashMap, IndexVec};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Root {
    Param(u32),
    Slot(Slot),
    Global(GlobalId),
    Room(Value),
}
impl Root {
    pub fn is_own(self) -> bool {
        matches!(self, Root::Slot(_))
    }
}

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Place {
    pub roots: Vec<Root>,
    pub in_bytes: bool,
}

pub struct Places {
    pub of: IndexVec<Value, Place>,
    pub lost: IndexVec<Value, bool>,
}

impl Places {
    pub fn find(f: &Function) -> Places {
        Places::among(f, &[])
    }
    pub fn among(f: &Function, rooms: &[Value]) -> Places {
        let n = f.values.len();
        let mut p = Places { of: IndexVec::from_elem(Place::default(), n), lost: IndexVec::from_elem(false, n) };
        for (k, v) in f.blocks[Function::ENTRY].params.iter().enumerate() {
            if f.ty(*v).is_ptr() {
                p.of[*v].roots.push(Root::Param(k as u32));
            }
        }
        let rpo = reverse_postorder(f);
        while p.round(f, &rpo, rooms) {}
        p
    }

    fn join(&mut self, to: Value, from: Value, in_bytes: bool) -> bool {
        let Place { roots, in_bytes: bytes } = self.of[from].clone();
        let mut changed = self.lost[from] && !std::mem::replace(&mut self.lost[to], true);
        let own = &mut self.of[to];
        for r in roots {
            if let Err(k) = own.roots.binary_search(&r) {
                own.roots.insert(k, r);
                changed = true;
            }
        }
        if (bytes || in_bytes) && !own.in_bytes {
            own.in_bytes = true;
            changed = true;
        }
        changed
    }
    fn lose(&mut self, v: Value) -> bool {
        !std::mem::replace(&mut self.lost[v], true)
    }
    fn at(&mut self, v: Value, root: Root, disp: i32) -> bool {
        let place = Place { roots: vec![root], in_bytes: disp % 4 != 0 };
        let changed = self.of[v] != place;
        self.of[v] = place;
        changed
    }

    fn round(&mut self, f: &Function, rpo: &[dream_ir::Block], rooms: &[Value]) -> bool {
        let mut changed = false;
        for &b in rpo {
            for &i in &f.blocks[b].insts {
                let node = f.insts[i];
                if node.count == 0 || !f.ty(node.first).is_ptr() {
                    continue;
                }
                let v = node.first;
                changed |= match node.op {
                    Inst::Addr { base, index, scale, disp } => {
                        let words = disp % 4 == 0 && (index.is_none() || scale % 4 == 0);
                        self.join(v, base, !words)
                    }
                    Inst::Select(_, x, y) => self.join(v, x, false) | self.join(v, y, false),
                    Inst::SlotAddr(s, o) => self.at(v, Root::Slot(s), o),
                    Inst::GlobalAddr(g, o) => self.at(v, Root::Global(g), o),
                    Inst::Cast(CastOp::IntToPtr, _, a) if f.as_iconst(a).is_some() => false,
                    Inst::BlackBox(a) => self.join(v, a, false),
                    _ if rooms.contains(&v) => self.at(v, Root::Room(v), 0),
                    _ => self.lose(v),
                };
            }
            f.successors(b, |t| {
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    if f.ty(*p).is_ptr() {
                        debug_assert!(matches!(f.values[*p].def, Def::Param(..)));
                        changed |= self.join(*p, *a, false);
                    }
                }
            });
        }
        changed
    }
}

fn is_of_an_address(op: Inst) -> bool {
    matches!(op, Inst::Addr { .. } | Inst::Cast(CastOp::Zext, ..))
}

fn told_again(f: &mut Function, here: Block, p: Value, home: &[Block], told: &mut FxHashMap<Value, Value>) -> Value {
    let Def::Inst(i, 0) = f.values[p].def else { return p };
    if home[i.0 as usize] == here || !is_of_an_address(f.insts[i].op) {
        return p;
    }
    if let Some(&own) = told.get(&p) {
        return own;
    }
    let mut of = vec![];
    f.operands(&f.insts[i].op, |v| of.push(v));
    let now: Vec<(Value, Value)> = of.into_iter().map(|v| (v, told_again(f, here, v, home, told))).collect();
    let copy = f.make_inst(f.insts[i].op, &[f.ty(p)], f.spans[i]);
    f.map_operands(copy, |v| now.iter().find(|x| x.0 == v).map_or(v, |x| x.1));
    f.blocks[here].insts.push(copy);
    told.insert(p, f.insts[copy].first);
    f.insts[copy].first
}

pub fn tell_addresses_where_they_are_used(f: &mut Function) {
    let mut home = vec![Block::NONE; f.insts.len()];
    for b in f.blocks.ids() {
        f.blocks[b].insts.iter().for_each(|i| home[i.0 as usize] = b);
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let mut told = FxHashMap::default();
        for i in std::mem::take(&mut f.blocks[b].insts) {
            let mut places = vec![];
            f.operands(&f.insts[i].op, |v| places.extend(f.ty(v).is_ptr().then_some(v)));
            let now: Vec<(Value, Value)> = places.into_iter().map(|v| (v, told_again(f, b, v, &home, &mut told))).collect();
            f.map_operands(i, |v| now.iter().find(|x| x.0 == v).map_or(v, |x| x.1));
            f.blocks[b].insts.push(i);
        }
    }
}
