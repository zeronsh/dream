use dream_base::{FxHashMap, List};
use dream_ir::*;

const PAGE: usize = 64;

#[derive(Default)]
pub struct ValueMap {
    page_of: Vec<u32>,
    pages: Vec<[Value; PAGE]>,
}
impl ValueMap {
    pub fn get(&self, v: Value) -> Value {
        let i = v.0 as usize;
        match self.page_of.get(i / PAGE) {
            Some(&page) if page != 0 && self.pages[page as usize - 1][i % PAGE].is_some() => self.pages[page as usize - 1][i % PAGE],
            _ => v,
        }
    }
    pub fn set(&mut self, v: Value, to: Value) {
        let i = v.0 as usize;
        if i / PAGE >= self.page_of.len() {
            self.page_of.resize(i / PAGE + 1, 0);
        }
        let page = &mut self.page_of[i / PAGE];
        if *page == 0 {
            self.pages.push([Value::NONE; PAGE]);
            *page = self.pages.len() as u32;
        }
        self.pages[*page as usize - 1][i % PAGE] = to;
    }
    pub fn clear(&mut self) {
        self.page_of.clear();
        self.pages.clear();
    }
}

#[derive(Default)]
pub struct Cloner {
    pub vals: ValueMap,
    pub blocks: FxHashMap<Block, Block>,
}

impl Cloner {
    pub fn clear(&mut self) {
        self.vals.clear();
        self.blocks.clear();
    }
    pub fn block(&self, b: Block) -> Block {
        self.blocks.get(&b).copied().unwrap_or(b)
    }
    pub fn list(&self, f: &mut Function, l: List<Value>) -> List<Value> {
        let start = f.vals.raw.len() as u32;
        for k in l.range() {
            let v = self.vals.get(f.vals.raw[k]);
            f.vals.raw.push(v);
        }
        List::new(start, l.len() as u32)
    }
    pub fn target(&self, f: &mut Function, t: Target) -> Target {
        Target { block: self.block(t.block), args: self.list(f, t.args) }
    }
    pub fn inst(&mut self, f: &mut Function, i: InstId) -> InstId {
        let node = f.insts[i];
        let mut op = node.op;
        if let Some(l) = visit_direct(&mut op, |v| *v = self.vals.get(*v)) {
            let copied = self.list(f, l);
            match &mut op {
                Inst::Call(_, l) | Inst::Syscall(l) => *l = copied,
                _ => unreachable!(),
            }
        }
        let id = f.insts.next_id();
        let first = if node.count == 0 { Value::NONE } else { f.values.next_id() };
        for (n, r) in node.results().enumerate() {
            let v = f.values.push(ValueData { ty: f.values[r].ty, def: Def::Inst(id, n as u32) });
            self.vals.set(r, v);
        }
        f.insts.push(InstNode { op, first, count: node.count });
        f.spans.push(f.spans[i]);
        id
    }
    pub fn term(&self, f: &mut Function, t: Term) -> Term {
        let callee = |c: Callee| match c {
            Callee::Indirect(v, s) => Callee::Indirect(self.vals.get(v), s),
            c => c,
        };
        match t {
            Term::Jump(t) => Term::Jump(self.target(f, t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond: self.vals.get(cond), then: self.target(f, then), els: self.target(f, els), hint },
            Term::Switch { val, cases, default } => {
                let copied: Vec<_> = f.cases[cases].to_vec().into_iter().map(|(k, t)| (k, self.target(f, t))).collect();
                Term::Switch { val: self.vals.get(val), cases: f.cases.extend(copied), default: self.target(f, default) }
            }
            Term::Ret(l) => Term::Ret(self.list(f, l)),
            Term::Fail(l) => Term::Fail(self.list(f, l)),
            Term::Invoke { callee: c, args, ok, err } => Term::Invoke { callee: callee(c), args: self.list(f, args), ok: self.target(f, ok), err: self.target(f, err) },
            Term::TailCall(c, l) => Term::TailCall(callee(c), self.list(f, l)),
            Term::None | Term::Trap(_) | Term::Unreachable => t,
        }
    }
    pub fn region(&mut self, f: &mut Function, blocks: &[Block]) {
        for &b in blocks {
            let nb = f.add_block();
            self.blocks.insert(b, nb);
            f.blocks[nb].cold = f.blocks[b].cold;
            f.blocks[nb].term_span = f.blocks[b].term_span;
            for k in 0..f.blocks[b].params.len() {
                let p = f.blocks[b].params[k];
                let np = f.add_param(nb, f.ty(p));
                self.vals.set(p, np);
            }
        }
        for &b in blocks {
            let insts: Vec<InstId> = f.blocks[b].insts.clone().into_iter().map(|i| self.inst(f, i)).collect();
            let nb = self.block(b);
            f.blocks[nb].insts = insts;
        }
        for &b in blocks {
            for k in 0..f.blocks[self.block(b)].insts.len() {
                let i = f.blocks[self.block(b)].insts[k];
                f.map_operands(i, |v| self.vals.get(v));
            }
            let t = self.term(f, f.blocks[b].term);
            let nb = self.block(b);
            f.blocks[nb].term = t;
        }
    }
}
