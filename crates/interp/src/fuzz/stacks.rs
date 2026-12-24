use super::*;

const STACK: u64 = 1 << 17;
fn image() -> (u64, u64) {
    match machine().family {
        Family::A64 => (160, 8),
        Family::Rv64 => (192, 8),
        Family::X64 => (64, 48),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Worker {
    stack: GlobalId,
    here: GlobalId,
    back: GlobalId,
    id: FuncId,
    cost: u64,
    pub turn: Option<Block>,
}

#[derive(Clone, Copy)]
pub(super) struct Away {
    stack: GlobalId,
    id: FuncId,
    ret: Type,
    cost: u64,
}

impl Gen<'_> {
    pub(super) fn worker(&mut self) {
        let mut memory = |name: &str, zeroed, align_log2| self.m.globals.push(Global { name: name.into(), data: vec![], zeroed, align_log2, writable: true, relocs: vec![] });
        let (stack, here, back) = (memory("stack", STACK, 6), memory("here", 8, 3), memory("back", 8, 3));
        let sig = Sig { params: vec![Param::new(Type::I64)], ..Sig::default() };
        let id = self.m.declare("worker", sig.clone(), FuncAttrs::default());
        self.reset(sig);
        let first = self.f.blocks[Function::ENTRY].params[0];
        self.vals.push((Type::I64, first));
        self.prologue();
        let kept: Vec<Type> = (0..self.r.below(if self.c.pressure { 24 } else { 5 })).map(|_| self.any_ty()).collect();
        let tys = [&[Type::I64][..], &kept].concat();
        let (turn, work) = (self.block_with(&tys), self.block_with(&tys));
        let mut start = self.args(&kept);
        start.insert(0, first);
        self.b().jump(work, &start);
        let w = Worker { stack, here, back, id, cost: 0, turn: Some(turn) };
        self.stacks = Some(w);
        let mark = self.vals.len();
        self.open(turn);
        let mut next = self.f.blocks[turn].params.clone();
        next[0] = self.change(here, back, next[0]);
        self.b().jump(work, &next);
        self.vals.truncate(mark);
        self.open(work);
        let n = self.r.range(1, self.c.statements);
        if self.body(n, 1) {
            self.go(turn);
        }
        let cost = self.cost + 4;
        self.finish(id, false);
        self.stacks = Some(Worker { cost, turn: None, ..w });
    }
    fn change(&mut self, save: GlobalId, to: GlobalId, arg: Value) -> Value {
        let save = self.raw(Inst::GlobalAddr(save, 0));
        let to = self.raw(Inst::GlobalAddr(to, 0));
        let to = self.raw(Inst::Load(Type::PTR, to, 0, Mem::natural(Type::PTR)));
        self.writes = true;
        let block = if self.r.chance(30) { self.raw(Inst::ThreadPtr) } else { Value::NONE };
        self.ins(Inst::SwitchStack { save, to, arg, block })
    }
    pub(super) fn away(&mut self) {
        let stack = self.m.globals.push(Global { name: "away".into(), data: vec![], zeroed: STACK, align_log2: 6, writable: true, relocs: vec![] });
        let sig = Sig { params: vec![Param::new(Type::I64), Param::new(Type::PTR)], rets: vec![self.r.pick(&[Type::I64, Type::I64, Type::F64, Type::I32])], ..Sig::default() };
        let id = self.m.declare("away", sig.clone(), FuncAttrs::default());
        self.reset(sig.clone());
        self.f.attrs.own_stack = true;
        let (first, top) = (self.f.blocks[Function::ENTRY].params[0], self.f.blocks[Function::ENTRY].params[1]);
        if self.r.chance(50) {
            let end = self.raw(Inst::GlobalAddr(stack, STACK as i32));
            let same = self.raw(Inst::Cmp(Cc::Eq, top, end));
            let other = self.iconst(Type::I64, 1);
            self.ins(Inst::Select(same, first, other));
        } else {
            self.vals.push((Type::I64, first));
        }
        self.prologue();
        let n = self.r.range(1, self.c.statements);
        if self.body(n, 1) {
            let a = self.args(&sig.rets);
            self.b().ret(&a);
        }
        let cost = self.cost + 4;
        self.finish(id, false);
        self.elsewhere = Some(Away { stack, id, ret: sig.rets[0], cost });
    }
    pub(super) fn go_away(&mut self) {
        let Some(a) = self.elsewhere.filter(|_| !self.f.attrs.own_stack) else { return };
        if a.cost * self.mult + self.cost > self.c.dynamic {
            return;
        }
        self.cost += a.cost * self.mult;
        self.writes = true;
        let arg = self.val(Type::I64);
        let top = self.raw(Inst::GlobalAddr(a.stack, STACK as i32));
        let v = self.b().call(Callee::Func(a.id), &[a.ret], &[arg, top]);
        self.vals.push((a.ret, v[0]));
    }
    pub(super) fn prepare_stack(&mut self) {
        let Some(w) = self.stacks else { return };
        let (size, entry) = image();
        let image = self.raw(Inst::GlobalAddr(w.stack, (STACK - size) as i32));
        let code = self.raw(Inst::FuncAddr(w.id));
        self.eff(Inst::Store(code, image, entry as i32, Mem::natural(Type::PTR)));
        let here = self.raw(Inst::GlobalAddr(w.here, 0));
        self.eff(Inst::Store(image, here, 0, Mem::natural(Type::PTR)));
    }
    pub(super) fn change_stacks(&mut self) {
        let Some(w) = self.stacks.filter(|w| w.turn.is_none()) else { return };
        if w.cost * self.mult + self.cost > self.c.dynamic {
            return;
        }
        self.cost += w.cost * self.mult;
        let arg = self.val(Type::I64);
        self.change(w.back, w.here, arg);
    }
}
