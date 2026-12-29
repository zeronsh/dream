use dream_base::{SourceMap, Span};
use dream_ir::{Block, Callee, CastOp, Cc, Conv, FuncId, Function, Global, GlobalId, Inst, InstId, Mem, Module, Order, RmwOp, Sym, Term, Type, Value};
use dream_lower::ORDER_TABLE;
use std::collections::HashMap;

const NEVER: [&str; 14] = ["std.orders.", "std.rt.", "std.sys.", "std.windows.", "std.freebsd.", "std.watch.", "std.leaks.", "std.fuzz.", "std.tape.", "std.states.", "std.dice.", "start", "run_test", "dream."];
const OF_ONE_THREAD: [&str; 1] = ["std.task."];
const LONGEST_LINE: usize = 72;

fn starts_with_any(name: &str, all: &[&str]) -> bool {
    all.iter().any(|n| name.trim_start_matches('"').starts_with(n))
}

struct Hooks {
    load: FuncId,
    store: FuncId,
    change: FuncId,
    replace: FuncId,
    fence: FuncId,
    pause: FuncId,
    reads: FuncId,
    writes: FuncId,
    cycles: FuncId,
    here: FuncId,
    table: GlobalId,
    instead: HashMap<FuncId, FuncId>,
}

pub fn insert(m: &mut Module, sources: &SourceMap) -> Result<(), String> {
    let Some(table) = m.globals.ids().find(|g| m.globals[*g].name == ORDER_TABLE) else { return Ok(()) };
    let by_name: HashMap<&str, FuncId> = m.decls.iter_enumerated().map(|(i, d)| (d.name.as_str(), i)).collect();
    let hook = |name: &str| by_name.get(format!("std.orders.{name}").as_str()).copied().ok_or_else(|| format!("internal compiler error: `std.orders.{name}` is missing"));
    let twin = |name: &str| {
        let (module, name) = name.strip_prefix("std.")?.split_once('.')?;
        by_name.get(format!("std.orders.{module}_{name}").as_str()).copied()
    };
    let instead = m.decls.iter_enumerated().filter_map(|(i, d)| Some((i, twin(&d.name)?))).collect();
    let hooks = Hooks {
        load: hook("load")?,
        store: hook("store")?,
        change: hook("change")?,
        replace: hook("replace")?,
        fence: hook("order_all")?,
        pause: hook("wait_a_little")?,
        reads: hook("reads")?,
        writes: hook("writes")?,
        cycles: hook("cycles")?,
        here: hook("here")?,
        table,
        instead,
    };
    let mut sites = Sites { sources, found: HashMap::new(), texts: vec![], of_site: vec![] };
    let watched: Vec<FuncId> = m.bodies.ids().filter(|f| m.bodies[*f].is_some() && m.decls[*f].attrs.block.is_none() && m.decls[*f].sig.conv == Conv::Dream && !starts_with_any(&m.decls[*f].name, &NEVER)).collect();
    for f in watched {
        let is_shared = !starts_with_any(&m.decls[f].name, &OF_ONE_THREAD)
            || starts_with_any(&m.decls[f].name, &["std.task.Channel<", "std.task.Edge."]);
        let mut body = m.bodies[f].take().unwrap();
        Watch::new(&mut body, m, &hooks, &mut sites, is_shared).everything()?;
        m.bodies[f] = Some(body);
    }
    let texts = m.globals.push(Global { name: "dream.sites".into(), align_log2: 3, data: sites.data(), ..Global::default() });
    let t = &mut m.globals[table];
    t.data = vec![0; t.zeroed as usize];
    t.zeroed = 0;
    t.relocs = vec![(16, Sym::Global(texts), 0)];
    Ok(())
}

struct Sites<'a> {
    sources: &'a SourceMap,
    found: HashMap<Span, u32>,
    texts: Vec<String>,
    of_site: Vec<u32>,
}
impl Sites<'_> {
    fn of(&mut self, span: Span) -> i64 {
        let text = self.text_of(span);
        self.of_site.push(text);
        self.of_site.len() as i64
    }
    fn text_of(&mut self, span: Span) -> u32 {
        if let Some(n) = self.found.get(&span) {
            return *n;
        }
        let text = self.sources.loc(span.lo).filter(|_| !span.is_none()).map_or(String::new(), |l| {
            let line: String = l.file.text.lines().nth(l.line as usize - 1).unwrap_or("").trim().chars().take(LONGEST_LINE).collect();
            format!("{}:{}  {line}", l.file.path.display(), l.line)
        });
        self.texts.push(text);
        let n = self.texts.len() as u32 - 1;
        self.found.insert(span, n);
        n
    }
    fn data(&self) -> Vec<u8> {
        let mut at = self.of_site.len() as u32 * 8 + 8;
        let mut places = vec![];
        for t in &self.texts {
            places.push((at, t.len() as u32));
            at += t.len() as u32;
        }
        let of_site = self.of_site.iter().map(|t| places[*t as usize]);
        let mut out: Vec<u8> = [(0, 0)].into_iter().chain(of_site).flat_map(|(at, len)| [at, len]).flat_map(u32::to_le_bytes).collect();
        self.texts.iter().for_each(|t| out.extend(t.as_bytes()));
        out
    }
}

struct Watch<'a, 'b> {
    f: &'a mut Function,
    m: &'a Module,
    hooks: &'a Hooks,
    sites: &'a mut Sites<'b>,
    is_shared: bool,
    own: Vec<bool>,
    given: HashMap<Value, Value>,
    made: Vec<InstId>,
    span: Span,
}

fn slot_under(f: &Function, v: Value) -> Option<usize> {
    match f.def_inst(v)? {
        Inst::SlotAddr(s, _) => Some(s.0 as usize),
        Inst::Addr { base, .. } => slot_under(f, base),
        Inst::Bin(_, a, _) if f.ty(v) == Type::PTR => slot_under(f, a),
        _ => None,
    }
}

fn own_slots(f: &Function) -> Vec<bool> {
    let mut own = vec![true; f.slots.len()];
    let mut escapes = |v: Value| {
        if let Some(s) = slot_under(f, v) {
            own[s] = false;
        }
    };
    for b in f.blocks.iter() {
        for i in &b.insts {
            match f.insts[*i].op {
                Inst::Load(..) | Inst::Addr { .. } | Inst::Valid(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::Cmp(..) => {}
                Inst::Bin(_, _, b) => escapes(b),
                Inst::Store(v, ..) => escapes(v),
                op => f.operands(&op, &mut escapes),
            }
        }
        f.term_operands(&b.term, &mut escapes);
    }
    own
}

impl<'a, 'b> Watch<'a, 'b> {
    fn new(f: &'a mut Function, m: &'a Module, hooks: &'a Hooks, sites: &'a mut Sites<'b>, is_shared: bool) -> Self {
        let own = own_slots(f);
        Watch { f, m, hooks, sites, is_shared, own, given: HashMap::new(), made: vec![], span: Span::NONE }
    }
    fn put(&mut self, op: Inst) -> Value {
        let types = self.f.result_types(&op).expect("not a call");
        let i = self.f.make_inst(op, types.as_slice(), self.span);
        self.made.push(i);
        self.f.insts[i].first
    }
    fn number(&mut self, n: i64) -> Value {
        self.put(Inst::Iconst(Type::I64, n))
    }
    fn word(&mut self, v: Value) -> Value {
        match self.f.ty(v) {
            Type::I64 => v,
            Type::PTR => self.put(Inst::Cast(CastOp::PtrToInt, Type::I64, v)),
            _ => self.put(Inst::Cast(CastOp::Zext, Type::I64, v)),
        }
    }
    fn back(&mut self, v: Value, ty: Type) -> Value {
        match ty {
            Type::I64 => v,
            Type::PTR => self.put(Inst::Cast(CastOp::IntToPtr, Type::PTR, v)),
            _ => self.put(Inst::Cast(CastOp::Trunc, ty, v)),
        }
    }
    fn call(&mut self, to: FuncId, args: &[Value]) -> Value {
        let rets = self.m.decls[to].sig.rets.clone();
        let args = self.f.vals.extend(args.iter().copied());
        let i = self.f.make_inst(Inst::Call(Callee::Func(to), args), &rets, self.span);
        self.made.push(i);
        self.f.insts[i].first
    }
    fn how(&mut self, ty: Type, order: Order, op: i64) -> Result<Value, String> {
        let size = ty.bytes() as i64;
        if ![1, 2, 4, 8].contains(&size) || ty.is_float() || ty.is_vector() {
            return Err(format!("`every_order` does not know atomic operations on {size} bytes"));
        }
        let order = match order {
            Order::Relaxed => 0,
            Order::Acquire => 1,
            Order::Release => 2,
            Order::AcqRel => 3,
            Order::SeqCst => 7,
        };
        let site = self.sites.of(self.span);
        Ok(self.number(site << 16 | op << 8 | order << 4 | size))
    }
    fn touch(&mut self, at: Value, offset: i32, bytes: Value, writes: bool) {
        if !self.is_shared || slot_under(self.f, at).is_some_and(|s| self.own[s]) || self.is_constant(at) {
            return;
        }
        let mut at = self.word(at);
        if offset != 0 {
            let more = self.number(offset as i64);
            at = self.put(Inst::Bin(dream_ir::BinOp::Add, at, more));
        }
        let site = self.sites.of(self.span);
        let site = self.number(site);
        let to = if writes { self.hooks.writes } else { self.hooks.reads };
        self.call(to, &[at, bytes, site]);
    }
    fn may_pause(&self, c: Callee) -> bool {
        self.is_shared && matches!(c, Callee::Func(f) if starts_with_any(&self.m.decls[f].name, &["std.task."]))
    }
    fn say_place(&mut self) {
        let site = self.sites.of(self.span);
        let site = self.number(site);
        self.call(self.hooks.here, &[site]);
    }
    fn is_constant(&self, v: Value) -> bool {
        match self.f.def_inst(v) {
            Some(Inst::GlobalAddr(g, _)) => !self.m.globals[g].writable,
            Some(Inst::Addr { base, .. }) => self.is_constant(base),
            _ => false,
        }
    }
    fn instead(&self, c: &mut Callee) {
        if let Callee::Func(f) = c
            && let Some(t) = self.hooks.instead.get(f)
        {
            *f = *t;
        }
    }
    fn is_counting(&self, b: Block, turns: &[Vec<Block>]) -> bool {
        let Some(turn) = turns.iter().find(|t| t.contains(&b)) else { return true };
        let head = turn[0];
        let mut counts = false;
        for t in turn {
            self.f.successors(*t, |to| {
                if to.block == head {
                    let params = &self.f.blocks[head].params;
                    counts |= self.f.vals[to.args].iter().zip(params).any(|(a, p)| a != p);
                }
            });
            counts |= self.f.blocks[*t].insts.iter().any(|i| matches!(self.f.insts[*i].op, Inst::Store(_, at, ..) if slot_under(self.f, at).is_some_and(|s| self.own[s])));
        }
        counts
    }
    fn everything(&mut self) -> Result<(), String> {
        let turns = turns_with_pauses(self.f);
        let after_calls: HashMap<Block, Span> = self.f.blocks.iter().filter_map(|b| match b.term {
            Term::Invoke { callee, ok, .. } if self.may_pause(callee) => Some((ok.block, b.term_span)),
            _ => None,
        }).collect();
        for b in self.f.blocks.ids() {
            if let Some(span) = after_calls.get(&b) {
                self.span = *span;
                self.say_place();
            }
            let old = std::mem::take(&mut self.f.blocks[b].insts);
            let counts = is_waiting(self.f, &old) && {
                self.f.blocks[b].insts = old.clone();
                let counts = self.is_counting(b, &turns);
                self.f.blocks[b].insts.clear();
                counts
            };
            for i in old {
                self.span = self.f.spans[i];
                if self.one(i, counts)? {
                    self.made.push(i);
                }
            }
            self.f.blocks[b].insts = std::mem::take(&mut self.made);
            let mut term = self.f.blocks[b].term;
            if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = &mut term {
                self.instead(callee);
            }
            self.f.blocks[b].term = term;
        }
        if !self.given.is_empty() {
            let given = std::mem::take(&mut self.given);
            let new = |mut v: Value| {
                while let Some(n) = given.get(&v) {
                    v = *n;
                }
                v
            };
            for b in self.f.blocks.ids() {
                for i in self.f.blocks[b].insts.clone() {
                    self.f.map_operands(i, new);
                }
                self.f.map_term_operands(b, new);
            }
        }
        Ok(())
    }
    fn one(&mut self, i: InstId, counts: bool) -> Result<bool, String> {
        let node = self.f.insts[i];
        match node.op {
            Inst::Call(mut c, args) => {
                let may_pause = self.may_pause(c);
                self.instead(&mut c);
                self.f.insts[i].op = Inst::Call(c, args);
                if may_pause {
                    self.made.push(i);
                    self.say_place();
                }
                return Ok(!may_pause);
            }
            Inst::FuncAddr(f) => {
                if let Some(t) = self.hooks.instead.get(&f) {
                    self.f.insts[i].op = Inst::FuncAddr(*t);
                }
                return Ok(true);
            }
            Inst::ThreadPtr => {
                let at = self.put(Inst::GlobalAddr(self.hooks.table, 0));
                let block = self.put(Inst::Load(Type::PTR, at, 0, Mem::natural(Type::PTR)));
                let own = self.put(Inst::ThreadPtr);
                let as_number = self.word(block);
                let zero = self.number(0);
                let none = self.put(Inst::Cmp(Cc::Eq, as_number, zero));
                let v = self.put(Inst::Select(none, own, block));
                self.given.insert(node.first, v);
            }
            Inst::SwitchStack { save, to, arg, block } if !block.is_none() => {
                let at = self.put(Inst::GlobalAddr(self.hooks.table, 0));
                let active = self.put(Inst::Load(Type::PTR, at, 0, Mem::natural(Type::PTR)));
                let as_number = self.word(active);
                let zero = self.number(0);
                let none = self.put(Inst::Cmp(Cc::Eq, as_number, zero));
                let own = self.put(Inst::ThreadPtr);
                let next = self.put(Inst::Select(none, active, block));
                let kept = self.f.make_inst(Inst::Store(next, at, 0, Mem::natural(Type::PTR)), &[], self.span);
                self.made.push(kept);
                let block = self.put(Inst::Select(none, block, own));
                self.f.insts[i].op = Inst::SwitchStack { save, to, arg, block };
                return Ok(true);
            }
            Inst::CycleCount => {
                let v = self.call(self.hooks.cycles, &[]);
                self.given.insert(node.first, v);
            }
            Inst::Pause => {
                let counts = self.number(counts as i64);
                self.call(self.hooks.pause, &[counts]);
            }
            Inst::Fence(order) => {
                let how = self.how(Type::I64, order, 0)?;
                self.call(self.hooks.fence, &[how]);
            }
            Inst::AtomicLoad(ty, at, order) => {
                let (at, how) = (self.word(at), self.how(ty, order, 0)?);
                let v = self.call(self.hooks.load, &[at, how]);
                let v = self.back(v, ty);
                self.given.insert(node.first, v);
            }
            Inst::AtomicStore(v, at, order) => {
                let (at, how) = (self.word(at), self.how(self.f.ty(v), order, 0)?);
                let v = self.word(v);
                self.call(self.hooks.store, &[at, v, how]);
            }
            Inst::AtomicRmw(op, at, v, order) => {
                let ty = self.f.ty(v);
                let op = match op {
                    RmwOp::Add => 0,
                    RmwOp::Sub => 1,
                    RmwOp::And => 2,
                    RmwOp::Or => 3,
                    RmwOp::Xor => 4,
                    RmwOp::Xchg => 5,
                    RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
                };
                let (at, how, v) = (self.word(at), self.how(ty, order, op)?, self.word(v));
                let old = self.call(self.hooks.change, &[at, v, how]);
                let old = self.back(old, ty);
                self.given.insert(node.first, old);
            }
            Inst::CmpXchg(at, expected, new, order) => {
                let ty = self.f.ty(expected);
                let (at, how, e, n) = (self.word(at), self.how(ty, order, 0)?, self.word(expected), self.word(new));
                let old = self.call(self.hooks.replace, &[at, e, n, how]);
                let old = self.back(old, ty);
                let done = self.put(Inst::Cmp(Cc::Eq, old, expected));
                self.given.insert(node.first, old);
                self.given.insert(Value(node.first.0 + 1), done);
            }
            Inst::Load(ty, at, offset, _) | Inst::MaskLoad(ty, _, at, offset, _) => {
                let bytes = self.number(ty.bytes() as i64);
                self.touch(at, offset, bytes, false);
                return Ok(true);
            }
            Inst::Store(v, at, offset, _) | Inst::MaskStore(v, _, at, offset, _) => {
                let bytes = self.number(self.f.ty(v).bytes() as i64);
                self.touch(at, offset, bytes, true);
                return Ok(true);
            }
            Inst::MemCopy(to, from, n, _) | Inst::MemMove(to, from, n, _) => {
                self.touch(from, 0, n, false);
                self.touch(to, 0, n, true);
                return Ok(true);
            }
            Inst::MemSet(to, _, n, _) => {
                self.touch(to, 0, n, true);
                return Ok(true);
            }
            Inst::MemEq(a, b, n) | Inst::MemCmp(a, b, n) => {
                self.touch(a, 0, n, false);
                self.touch(b, 0, n, false);
                return Ok(true);
            }
            _ => return Ok(true),
        }
        Ok(false)
    }
}

fn is_waiting(f: &Function, insts: &[InstId]) -> bool {
    insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Pause))
}

fn turns_with_pauses(f: &Function) -> Vec<Vec<Block>> {
    let waiting: Vec<Block> = f.blocks.ids().filter(|b| is_waiting(f, &f.blocks[*b].insts)).collect();
    if waiting.is_empty() {
        return vec![];
    }
    let cfg = dream_ir::cfg::Cfg::compute(f);
    let mut turns = vec![];
    for &tail in &cfg.rpo {
        f.successors(tail, |t| {
            let head = t.block;
            if !cfg.dominates(head, tail) {
                return;
            }
            let mut turn = vec![head];
            let mut open = vec![tail];
            while let Some(b) = open.pop() {
                if !turn.contains(&b) {
                    turn.push(b);
                    open.extend(cfg.preds[b].iter().copied());
                }
            }
            if turn.iter().any(|b| waiting.contains(b)) {
                turns.push(turn);
            }
        });
    }
    turns.sort_by_key(Vec::len);
    turns
}
