use dream_ir::cfg::reverse_postorder;
use dream_ir::{CastOp, Def, Function, GlobalId, Inst, Slot, Value};
use dream_base::IndexVec;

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

fn whole_words(f: &Function, index: Value, scale: u32) -> bool {
    scale % 4 == 0 || f.as_iconst(index).is_some_and(|k| k.wrapping_mul(scale as i64) % 4 == 0)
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
                        let words = disp % 4 == 0 && (index.is_none() || whole_words(f, index, scale));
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
