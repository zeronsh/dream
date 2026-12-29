use crate::shader::{Input, Output};
use dream_base::{FxHashSet, IndexVec, List};
use dream_ir::cfg::Cfg;
use dream_ir::{Block, Callee, Def, Function, Inst, Module, Slot, Term, Value};

const MOST_BLOCKS: usize = 1000;
const SAME_FOR_THE_SAME: [&str; 8] = ["sample", "fetch", "gather", "compare", "depth", "max", "min", "root_under_one"];

enum Root {
    Slot(Slot),
    Given,
    Unknown,
}

struct Steady<'a> {
    m: &'a Module,
    f: &'a Function,
    inputs: &'a [Input],
    differs: IndexVec<Value, bool>,
    slots: Vec<bool>,
    within: Vec<bool>,
    again: bool,
}

pub fn locations_that_are_steady(m: &Module, f: &Function, inputs: &[Input], outputs: &[Output]) -> u32 {
    let Some(rets) = steady(m, f, inputs) else { return 0 };
    let (mut all, mut moving) = (0u32, 0u32);
    for (o, is_steady) in outputs.iter().zip(rets) {
        if let Output::Seen { location, .. } = o
            && *location < 32
        {
            all |= 1 << location;
            moving |= (!is_steady as u32) << location;
        }
    }
    all & !moving
}

fn steady(m: &Module, f: &Function, inputs: &[Input]) -> Option<Vec<bool>> {
    if f.blocks.len() > MOST_BLOCKS {
        return None;
    }
    let cfg = Cfg::compute(f);
    let lives = that_return(f, &cfg);
    let mut rets = cfg.rpo.iter().filter(|b| matches!(f.blocks[**b].term, Term::Ret(_)));
    let (ret, None) = (*rets.next()?, rets.next()) else { return None };
    let behind = behind(f, &cfg, &lives, ret)?;
    let mut s = Steady { m, f, inputs, differs: IndexVec::from_elem(false, f.values.len()), slots: vec![false; f.slots.len()], within: vec![false; f.blocks.len()], again: true };
    for (v, i) in f.blocks[Function::ENTRY].params.iter().zip(inputs) {
        s.differs[*v] = !matches!(i, Input::Instance | Input::Buffer { access: crate::shader::Access::Reads, .. } | Input::Given | Input::Picture { .. } | Input::Shadow { .. } | Input::Numbers { .. });
    }
    while std::mem::take(&mut s.again) {
        for &b in cfg.rpo.iter().filter(|b| lives[b.0 as usize]) {
            for i in &f.blocks[b].insts {
                s.look_at(b, &f.insts[*i].op, f.insts[*i].results())?;
            }
            let mut asks = None;
            f.term_operands(&f.blocks[b].term, |v| asks = Some(v).filter(|_| asks.is_none()).or(asks));
            let is_told_apart = match f.blocks[b].term {
                Term::Br { cond, .. } => s.differs[cond],
                Term::Switch { val, .. } => s.differs[val],
                Term::Jump(_) | Term::Ret(_) => false,
                _ => return None,
            };
            if is_told_apart && live_ways(f, &lives, b).len() > 1 {
                s.part(b, behind[b.0 as usize]?, &lives);
            }
            for to in targets(f, b) {
                for (p, a) in f.blocks[to.0].params.iter().zip(&f.vals[to.1]) {
                    if s.differs[*a] {
                        s.set(*p);
                    }
                }
            }
        }
    }
    let Term::Ret(given) = f.blocks[ret].term else { unreachable!() };
    Some(f.vals[given].iter().map(|v| !s.differs[*v]).collect())
}

fn targets(f: &Function, b: Block) -> Vec<(Block, List<Value>)> {
    let mut all = vec![];
    f.successors(b, |t| all.push((t.block, t.args)));
    all
}

fn live_ways(f: &Function, lives: &[bool], b: Block) -> FxHashSet<Block> {
    targets(f, b).into_iter().map(|t| t.0).filter(|t| lives[t.0 as usize]).collect()
}

fn that_return(f: &Function, cfg: &Cfg) -> Vec<bool> {
    let mut lives = vec![false; f.blocks.len()];
    let mut again = true;
    while std::mem::take(&mut again) {
        for &b in cfg.rpo.iter().rev().filter(|b| !matches!(f.blocks[**b].term, Term::Trap(_) | Term::Unreachable)) {
            if !lives[b.0 as usize] && (matches!(f.blocks[b].term, Term::Ret(_)) || !live_ways(f, &lives, b).is_empty()) {
                lives[b.0 as usize] = true;
                again = true;
            }
        }
    }
    lives
}

fn behind(f: &Function, cfg: &Cfg, lives: &[bool], ret: Block) -> Option<Vec<Option<Block>>> {
    let order: Vec<Block> = cfg.rpo.iter().rev().copied().filter(|b| lives[b.0 as usize]).collect();
    let n = f.blocks.len();
    let mut after: Vec<Option<FxHashSet<Block>>> = vec![None; n];
    let mut again = true;
    while std::mem::take(&mut again) {
        for &b in &order {
            let mut all: Option<FxHashSet<Block>> = (b == ret).then(FxHashSet::default);
            for t in live_ways(f, lives, b) {
                if let Some(of) = &after[t.0 as usize] {
                    all = Some(match all {
                        None => of.clone(),
                        Some(all) => all.intersection(of).copied().collect(),
                    });
                }
            }
            let Some(mut all) = all else { continue };
            all.insert(b);
            if after[b.0 as usize].as_ref() != Some(&all) {
                after[b.0 as usize] = Some(all);
                again = true;
            }
        }
    }
    let mut next = vec![None; n];
    for &b in &order {
        let own = after[b.0 as usize].as_ref()?;
        next[b.0 as usize] = own.iter().copied().filter(|x| *x != b).max_by_key(|x| after[x.0 as usize].as_ref().map_or(0, |a| a.len()));
    }
    Some(next)
}

impl Steady<'_> {
    fn set(&mut self, v: Value) {
        self.again |= !std::mem::replace(&mut self.differs[v], true);
    }
    fn spoil(&mut self, s: Slot) {
        self.again |= !std::mem::replace(&mut self.slots[s.0 as usize], true);
    }
    fn part(&mut self, b: Block, end: Block, lives: &[bool]) {
        let mut open: Vec<Block> = live_ways(self.f, lives, b).into_iter().collect();
        let mut seen: FxHashSet<Block> = [end].into_iter().collect();
        while let Some(x) = open.pop() {
            if seen.insert(x) {
                self.again |= !std::mem::replace(&mut self.within[x.0 as usize], true);
                open.extend(live_ways(self.f, lives, x));
            }
        }
        for x in seen {
            self.f.blocks[x].params.iter().for_each(|p| self.set(*p));
        }
    }
    fn root(&self, mut p: Value) -> Root {
        loop {
            match self.f.def_inst(p) {
                Some(Inst::Addr { base, .. }) => p = base,
                Some(Inst::SlotAddr(s, _)) => return Root::Slot(s),
                _ => break,
            }
        }
        match self.f.values[p].def {
            Def::Param(Function::ENTRY, k) if matches!(self.inputs.get(k as usize), Some(Input::Buffer { .. } | Input::Given)) => Root::Given,
            _ => Root::Unknown,
        }
    }
    fn is_spoiled(&self, p: Value) -> bool {
        match self.root(p) {
            Root::Slot(s) => self.slots[s.0 as usize],
            Root::Given => false,
            Root::Unknown => self.slots.iter().any(|s| *s),
        }
    }
    fn look_at(&mut self, b: Block, op: &Inst, results: impl Iterator<Item = Value>) -> Option<()> {
        let mut any = self.within[b.0 as usize];
        self.f.operands(op, |v| any |= self.differs[v]);
        match *op {
            Inst::Load(_, p, ..) | Inst::MaskLoad(_, _, p, ..) => any |= self.is_spoiled(p),
            Inst::MemEq(p, q, _) | Inst::MemCmp(p, q, _) => any |= self.is_spoiled(p) || self.is_spoiled(q),
            Inst::Store(_, p, ..) | Inst::MaskStore(_, _, p, ..) | Inst::MemSet(p, ..) => {
                let Root::Slot(s) = self.root(p) else { return None };
                if any {
                    self.spoil(s);
                }
            }
            Inst::MemCopy(to, from, ..) | Inst::MemMove(to, from, ..) => {
                let Root::Slot(s) = self.root(to) else { return None };
                if any || self.is_spoiled(from) {
                    self.spoil(s);
                }
            }
            Inst::Call(callee, args) => {
                let Callee::Func(g) = callee else { return None };
                let name = self.m.decls[g].name.as_str();
                if name == crate::legal::TROUBLE {
                    return Some(());
                }
                if name.strip_prefix("gpu.").is_some_and(|n| !SAME_FOR_THE_SAME.contains(&n)) {
                    return None;
                }
                let pointers: Vec<Value> = self.f.vals[args].iter().copied().filter(|v| self.f.ty(*v).is_ptr()).collect();
                let roots: Vec<Root> = pointers.iter().map(|p| self.root(*p)).collect();
                any |= pointers.iter().any(|p| self.is_spoiled(*p));
                if any && roots.iter().any(|r| matches!(r, Root::Unknown)) {
                    return None;
                }
                for r in roots {
                    if let (Root::Slot(s), true) = (r, any) {
                        self.spoil(s);
                    }
                }
            }
            Inst::Check(..) | Inst::Assume(_) | Inst::Nop | Inst::SlotAddr(..) | Inst::GlobalAddr(..) => {}
            _ if op.has_effect() || matches!(op, Inst::AtomicLoad(..) | Inst::ThreadPtr | Inst::CycleCount | Inst::FuncAddr(_)) => {
                let is_checked = matches!(op, Inst::Ck(..) | Inst::Ovf(..) | Inst::Valid(..));
                if !is_checked {
                    return None;
                }
            }
            _ => {}
        }
        if any {
            results.for_each(|v| self.set(v));
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::steady;
    use crate::shader::{Access, Input};
    use dream_interp::rng::Rng;
    use dream_interp::{Machine, Outcome, Val};
    use dream_ir::{BinOp, Builder, CastOp, Cc, FuncAttrs, Function, Inst, Module, Param, Sig, Slot, Term, TrapCode, Type, Value, verify};

    const RETS: usize = 5;
    const WORDS: usize = 64;
    const INPUTS: [Input; 3] = [Input::Vertex, Input::Instance, Input::Buffer { place: 0, access: Access::Reads, size: 4 }];

    struct Maker<'a> {
        r: Rng,
        b: Builder<'a>,
        slots: Vec<Slot>,
        buffer: Value,
        left: usize,
    }

    impl Maker<'_> {
        fn number(&mut self, all: &[Value]) -> Value {
            if self.r.chance(15) {
                let k = self.r.below(9) as i64;
                return self.b.iconst(Type::I32, k);
            }
            if self.r.chance(50) { all[all.len() - 1 - self.r.below(all.len().min(4))] } else { self.r.pick(all) }
        }
        fn place(&mut self, all: &[Value]) -> Value {
            let slot = self.r.pick(&self.slots);
            let base = self.b.ins(Inst::SlotAddr(slot, 0));
            let index = self.number(all);
            let three = self.b.iconst(Type::I32, 3);
            let index = self.b.bin(BinOp::And, index, three);
            let index = self.b.cast(CastOp::Zext, Type::I64, index);
            self.b.addr(base, index, 4, 0)
        }
        fn asked(&mut self, all: &[Value]) -> Value {
            let (x, y) = (self.number(all), self.number(all));
            let few = self.b.iconst(Type::I32, 7);
            let (x, y) = (self.b.bin(BinOp::And, x, few), self.b.bin(BinOp::And, y, few));
            let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Ult, Cc::Ule]);
            self.b.cmp(cc, x, y)
        }
        fn statements(&mut self, all: &mut Vec<Value>, deep: usize) {
            for _ in 0..self.r.range(1, 5) {
                if self.left == 0 {
                    return;
                }
                self.left -= 1;
                let old = all.len();
                match self.r.below(if deep < 3 { 14 } else { 9 }) {
                    0..=2 => {
                        let (x, y) = (self.number(all), self.number(all));
                        let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Xor, BinOp::And, BinOp::UMin]);
                        all.push(self.b.bin(op, x, y));
                    }
                    3 => {
                        let (c, x, y) = (self.asked(all), self.number(all), self.number(all));
                        all.push(self.b.ins(Inst::Select(c, x, y)));
                    }
                    4 => {
                        let index = self.number(all);
                        let most = self.b.iconst(Type::I32, WORDS as i64 - 1);
                        let index = self.b.bin(BinOp::And, index, most);
                        let index = self.b.cast(CastOp::Zext, Type::I64, index);
                        let p = self.b.addr(self.buffer, index, 4, 0);
                        all.push(self.b.load(Type::I32, p, 0));
                    }
                    5 | 6 => {
                        let (v, p) = (self.number(all), self.place(all));
                        self.b.store(v, p, 0);
                    }
                    7 => {
                        let p = self.place(all);
                        all.push(self.b.load(Type::I32, p, 0));
                    }
                    8 => {
                        let (to, from) = (self.b.ins(Inst::SlotAddr(self.slots[0], 0)), self.b.ins(Inst::SlotAddr(self.slots[1], 0)));
                        let (to, from) = if self.r.chance(50) { (to, from) } else { (from, to) };
                        let size = self.b.iconst(Type::I64, 16);
                        self.b.emit(Inst::MemCopy(to, from, size, 2));
                    }
                    9 => {
                        let c = self.asked(all);
                        let (gone, next) = (self.b.block(), self.b.block());
                        self.b.br(c, gone, &[], next, &[]);
                        self.b.switch_to(gone);
                        self.b.term(Term::Trap(TrapCode::Bounds));
                        self.b.switch_to(next);
                    }
                    10 | 11 => {
                        let c = self.asked(all);
                        let (yes, no, join) = (self.b.block(), self.b.block(), self.b.block());
                        let p = self.b.f.add_param(join, Type::I32);
                        self.b.br(c, yes, &[], no, &[]);
                        for way in [yes, no] {
                            self.b.switch_to(way);
                            if self.r.chance(70) {
                                self.statements(all, deep + 1);
                            }
                            let v = self.number(all);
                            self.b.jump(join, &[v]);
                            all.truncate(old);
                        }
                        self.b.switch_to(join);
                        all.push(p);
                    }
                    _ => {
                        let (head, body, end) = (self.b.block(), self.b.block(), self.b.block());
                        let (i, sum) = (self.b.f.add_param(head, Type::I32), self.b.f.add_param(head, Type::I32));
                        let most = self.number(all);
                        let few = self.b.iconst(Type::I32, 3);
                        let most = self.b.bin(BinOp::And, most, few);
                        let (none, from) = (self.b.iconst(Type::I32, 0), self.number(all));
                        self.b.jump(head, &[none, from]);
                        self.b.switch_to(head);
                        all.extend([i, sum]);
                        let c = self.b.cmp(Cc::Ult, i, most);
                        self.b.br(c, body, &[], end, &[]);
                        self.b.switch_to(body);
                        self.statements(all, deep + 1);
                        if self.r.chance(40) {
                            let c = self.asked(all);
                            let next = self.b.block();
                            self.b.br(c, end, &[], next, &[]);
                            self.b.switch_to(next);
                        }
                        let one = self.b.iconst(Type::I32, 1);
                        let (more, v) = (self.b.bin(BinOp::Add, i, one), self.number(all));
                        self.b.jump(head, &[more, v]);
                        self.b.switch_to(end);
                        all.truncate(old + 2);
                    }
                }
            }
        }
    }

    fn made(seed: u64) -> Module {
        let sig = Sig { params: vec![Param::new(Type::I32), Param::new(Type::I32), Param::new(Type::PTR)], rets: vec![Type::I32; RETS], ..Sig::default() };
        let mut m = Module::default();
        let id = m.declare("vertex", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Function::default() };
        let b = Builder::start(&mut f);
        let given: Vec<Value> = (0..3).map(|k| b.param(k)).collect();
        let mut r = Rng::new(seed);
        let left = r.range(3, 40);
        let mut k = Maker { r, b, slots: vec![], buffer: given[2], left };
        k.slots = (0..2).map(|_| k.b.slot(16, 4)).collect();
        let none = k.b.iconst(Type::I32, 0);
        for s in k.slots.clone() {
            let p = k.b.ins(Inst::SlotAddr(s, 0));
            (0..4).for_each(|w| k.b.store(none, p, w * 4));
        }
        let mut all = vec![given[0], given[1], given[1]];
        while k.left > 0 {
            k.statements(&mut all, 0);
        }
        let rets: Vec<Value> = (0..RETS).map(|_| k.number(&all)).collect();
        k.b.ret(&rets);
        m.bodies[id] = Some(f);
        m
    }

    #[test]
    fn what_is_the_same_on_all_corners_is_the_same_for_every_vertex() {
        let count = std::env::var("FUZZ_COUNT").map_or(6000, |s| s.parse().unwrap());
        let (mut proven, mut moving, mut same) = (0, 0, 0);
        for seed in 0..count {
            let m = made(seed);
            verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
            let f = m.bodies.iter().flatten().next().unwrap();
            let Some(says) = steady(&m, f, &INPUTS) else { continue };
            let mut r = Rng::new(seed ^ 77);
            let bytes: Vec<u8> = (0..WORDS).flat_map(|_| (r.below(12) as u32).to_le_bytes()).collect();
            for instance in 0..3 {
                let mut seen: Vec<Vec<u64>> = vec![];
                for vertex in 0..7 {
                    let mut k = Machine::new(&m);
                    let p = k.buffer(&bytes, 4).unwrap();
                    if let Outcome::Returned(all) = k.call(m.find("vertex").unwrap(), &[Val::i32(vertex), Val::i32(instance), p]) {
                        seen.push(all.iter().map(|v| v.bits()).collect());
                    }
                }
                for (i, is_steady) in says.iter().enumerate() {
                    let is_same = seen.iter().all(|s| s[i] == seen[0][i]);
                    assert!(is_same || !is_steady, "seed {seed}, value {i} differs between corners:\n{}", m);
                    match (is_steady, is_same) {
                        (true, _) => proven += 1,
                        (_, false) => moving += 1,
                        _ => same += 1,
                    }
                }
            }
        }
        println!("proven {proven}, moving {moving}, the same without a proof {same}");
        assert!(proven > count * 4 && moving > count * 2, "proven {proven}, moving {moving}, the same without a proof {same}");
    }
}
