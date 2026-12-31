use dream_base::{SourceMap, Span};
use dream_ir::cfg::Cfg;
use dream_ir::{Block, Callee, CastOp, Cc, FuncId, Function, Global, GlobalId, Hint, Inst, InstId, Mem, Module, Param, Sig, SigId, Sym, Target, Term, Type, Value};
use dream_lower::COVER_TABLE;

const NEVER: [&str; 18] = ["std.states.", "std.tape.", "std.fuzz.", "std.sample.", "std.rt.", "std.watch.", "std.leaks.", "std.alloc.", "std.sys.", "std.anew.", "std.windows.", "std.freebsd.", "std.rand.", "std.dice.", "start", "run_test", "dream.", "std.shrink."];
const MAKERS: [&str; 3] = ["std.tape", "std.sample", "std.fuzz"];
const BODY: &str = "std.fuzz.run<";
const ASKS: i32 = 16;
const NUMBERS: i32 = 24;
const BYTES: i32 = 32;
const LONGEST_WORD: usize = 32;
const MOST_CASES: usize = 64;

fn is_counted(m: &Module, f: FuncId) -> bool {
    let name = m.decls[f].name.trim_start_matches('"');
    m.bodies[f].is_some() && m.decls[f].attrs.block.is_none() && (name.starts_with(BODY) && name.ends_with(".callback0") || !NEVER.iter().any(|n| name.starts_with(n)))
}

pub fn words(m: &Module) -> Vec<u8> {
    let mut found = std::collections::BTreeSet::new();
    let mut add = |bytes: &[u8]| if (2..=LONGEST_WORD).contains(&bytes.len()) { _ = found.insert(bytes.to_vec()) };
    for f in m.bodies.ids().filter(|f| is_counted(m, *f) && !m.decls[*f].name.starts_with("std.fmt.")) {
        let body = m.bodies[f].as_ref().unwrap();
        for (_, i) in body.insts.iter_enumerated() {
            match i.op {
                Inst::GlobalAddr(g, 0) if !m.globals[g].writable && m.globals[g].relocs.is_empty() => add(&m.globals[g].data),
                Inst::Cmp(_, x, y) => {
                    for n in [x, y].into_iter().filter_map(|v| body.as_iconst(v)).filter(|n| !(-256..256).contains(n)) {
                        add(&n.to_le_bytes()[..body.ty(x).bytes().clamp(1, 8) as usize]);
                    }
                }
                _ => {}
            }
        }
    }
    found.iter().flat_map(|w| std::iter::once(w.len() as u8).chain(w.iter().copied())).collect()
}

struct Makers(Vec<(u32, u32)>);
impl Makers {
    fn of(sources: &SourceMap) -> Makers {
        let makes = |f: &&dream_base::SourceFile| MAKERS.contains(&f.module.as_str());
        Makers(sources.files.iter().filter(makes).map(|f| (f.base, f.base + f.text.len() as u32)).collect())
    }
    fn made(&self, s: Span) -> bool {
        self.0.iter().any(|(from, to)| (*from..=*to).contains(&s.lo))
    }
}

pub fn insert(m: &mut Module, words: Vec<u8>, sources: &SourceMap) {
    let makers = Makers::of(sources);
    let Some(table) = m.globals.ids().find(|g| m.globals[*g].name == COVER_TABLE) else { return };
    let counters = m.globals.push(Global { name: "dream.counters".into(), align_log2: 6, writable: true, ..Global::default() });
    let counted: Vec<FuncId> = m.bodies.ids().filter(|f| is_counted(m, *f)).collect();
    let mut twins = vec![None; m.bodies.len()];
    for f in &counted {
        let d = &m.decls[*f];
        if d.attrs.own_stack || d.attrs.task_entry || !d.sig.conv.is_own() {
            continue;
        }
        let (name, sig, mut attrs) = (format!("{}.told", d.name), d.sig.clone(), d.attrs);
        attrs.export = false;
        twins[f.0 as usize] = Some(m.declare(name, sig, attrs));
    }
    let word = Param::new(Type::I64);
    let sig = m.sigs.push(Sig { params: vec![word; 3], ..Sig::default() });
    let mut site = 0;
    for f in &counted {
        if let Some(twin) = twins[f.0 as usize] {
            let mut body = m.bodies[*f].clone().unwrap();
            body.attrs = m.decls[twin].attrs;
            tell(&mut body, &twins, Told { table, sig }, &mut site, &makers);
            m.define(twin, body);
        }
    }
    let mut taken = vec![false; twins.len()];
    let mut take = |f: FuncId| taken[f.0 as usize] = true;
    m.bodies.iter().flatten().flat_map(|b| b.blocks.iter().flat_map(|d| d.insts.iter().map(|i| b.insts[*i].op))).for_each(|op| if let Inst::FuncAddr(f) = op { take(f) });
    m.globals.iter().flat_map(|g| &g.relocs).for_each(|r| if let Sym::Func(f) = r.1 { take(f) });
    let mut places = 0;
    for f in &counted {
        let mut body = m.bodies[*f].take().unwrap();
        count(&mut body, counters, &mut places, &makers);
        if let Some(twin) = twins[f.0 as usize].filter(|_| taken[f.0 as usize]) {
            fork(&mut body, twin, table);
        }
        m.bodies[*f] = Some(body);
    }
    m.globals[counters].zeroed = (places as u64).next_multiple_of(64).max(64);
    let size = words.len() as u64;
    let words = m.globals.push(Global { name: "dream.words".into(), data: if size == 0 { vec![0] } else { words }, ..Global::default() });
    let t = &mut m.globals[table];
    t.data = vec![0; t.zeroed as usize];
    t.zeroed = 0;
    t.data[8..16].copy_from_slice(&(places as u64).to_le_bytes());
    t.data[48..56].copy_from_slice(&size.to_le_bytes());
    t.relocs = vec![(0, Sym::Global(counters), 0), (40, Sym::Global(words), 0)];
}

struct Told {
    table: GlobalId,
    sig: SigId,
}

struct Code<'a> {
    f: &'a mut Function,
    made: Vec<InstId>,
}
impl Code<'_> {
    fn put(&mut self, op: Inst) -> Value {
        let types = self.f.result_types(&op).expect("not a call");
        let i = self.f.make_inst(op, types.as_slice(), Span::NONE);
        self.made.push(i);
        self.f.insts[i].first
    }
    fn word(&mut self, v: Value) -> Value {
        match self.f.ty(v) {
            Type::I64 => v,
            Type::PTR => self.put(Inst::Cast(CastOp::PtrToInt, Type::I64, v)),
            _ => self.put(Inst::Cast(CastOp::Zext, Type::I64, v)),
        }
    }
    fn call(&mut self, to: &Told, entry: i32, args: [Value; 3]) {
        let at = self.put(Inst::GlobalAddr(to.table, entry));
        let target = self.put(Inst::Load(Type::PTR, at, 0, Mem::natural(Type::PTR)));
        let args = self.f.vals.extend(args);
        let i = self.f.make_inst(Inst::Call(Callee::Indirect(target, to.sig), args), &[], Span::NONE);
        self.made.push(i);
    }
    fn numbers(&mut self, to: &Told, site: i64, a: Value, b: Value) {
        let kind = self.put(Inst::Iconst(Type::I64, site << 8 | self.f.ty(a).bytes() as i64));
        let (a, b) = (self.word(a), self.word(b));
        self.call(to, NUMBERS, [kind, a, b]);
    }
}

fn tell(f: &mut Function, twins: &[Option<FuncId>], to: Told, site: &mut i64, makers: &Makers) {
    let twin = |c: &mut Callee| {
        if let Callee::Func(g) = c
            && let Some(Some(t)) = twins.get(g.0 as usize)
        {
            *g = *t;
        }
    };
    let is_number = |f: &Function, v: Value| matches!(f.ty(v), Type::I8 | Type::I16 | Type::I32 | Type::I64);
    for b in f.blocks.ids() {
        let old = std::mem::take(&mut f.blocks[b].insts);
        let mut code = Code { f, made: Vec::with_capacity(old.len()) };
        for i in old {
            *site += 1;
            match code.f.insts[i].op {
                Inst::Call(mut c, args) => {
                    twin(&mut c);
                    code.f.insts[i].op = Inst::Call(c, args);
                }
                _ if makers.made(code.f.spans[i]) => {}
                Inst::Cmp(_, x, y) if is_number(code.f, x) => code.numbers(&to, *site, x, y),
                Inst::MemEq(x, y, n) | Inst::MemCmp(x, y, n) => {
                    let args = [x, y, n].map(|v| code.word(v));
                    code.call(&to, BYTES, args);
                }
                _ => {}
            }
            code.made.push(i);
        }
        if let Term::Switch { val, cases, .. } = code.f.blocks[b].term
            && is_number(code.f, val)
        {
            let ty = code.f.ty(val);
            let known: Vec<i64> = code.f.cases[cases].iter().take(MOST_CASES).map(|c| c.0).collect();
            for k in known {
                *site += 1;
                let k = code.put(Inst::Iconst(ty, k));
                code.numbers(&to, *site, val, k);
            }
        }
        let made = code.made;
        f.blocks[b].insts = made;
        match &mut f.blocks[b].term {
            Term::Invoke { callee, .. } | Term::TailCall(callee, _) => twin(callee),
            _ => {}
        }
    }
}

fn fork(f: &mut Function, twin: FuncId, table: GlobalId) {
    let entry = Block(0);
    let goes_on = f.add_block();
    let asks = f.add_block();
    let params = f.blocks[entry].params.clone();
    let old = std::mem::replace(&mut f.blocks[entry], dream_ir::BlockData { params, ..Default::default() });
    let args = f.vals.extend(old.params.iter().copied());
    f.blocks[goes_on] = dream_ir::BlockData { params: vec![], ..old };
    f.blocks[asks].term = Term::TailCall(Callee::Func(twin), args);
    f.blocks[asks].cold = true;
    let mut code = Code { f, made: vec![] };
    let at = code.put(Inst::GlobalAddr(table, ASKS));
    let now = code.put(Inst::Load(Type::I8, at, 0, Mem::natural(Type::I8)));
    let zero = code.put(Inst::Iconst(Type::I8, 0));
    let cond = code.put(Inst::Cmp(Cc::Eq, now, zero));
    let made = code.made;
    let to = |block| Target { block, args: Default::default() };
    f.blocks[entry].insts = made;
    f.blocks[entry].term = Term::Br { cond, then: to(goes_on), els: to(asks), hint: Hint::Likely };
}

fn doomed(f: &Function, cfg: &Cfg) -> Vec<bool> {
    let mut all = vec![false; f.blocks.len()];
    loop {
        let mut changed = false;
        for b in cfg.rpo.iter().rev() {
            let (mut any, mut every) = (false, true);
            f.successors(*b, |t| {
                any = true;
                every &= all[t.block.0 as usize];
            });
            let ends = matches!(f.blocks[*b].term, Term::Trap(_) | Term::Unreachable);
            if !all[b.0 as usize] && (ends || any && every) {
                all[b.0 as usize] = true;
                changed = true;
            }
        }
        if !changed {
            return all;
        }
    }
}

fn split_edges(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let lost = doomed(f, &cfg);
    let several = |b: Block| cfg.preds[b].len() > 1;
    for &b in &cfg.rpo {
        let mut ways = 0;
        f.successors(b, |t| ways += !lost[t.block.0 as usize] as usize);
        if ways < 2 {
            continue;
        }
        let span = f.blocks[b].term_span;
        let split = |f: &mut Function, t: Target, given: &[Type]| {
            if !several(t.block) || lost[t.block.0 as usize] {
                return t;
            }
            let block = f.add_block();
            let mut args: Vec<Value> = given.iter().map(|ty| f.add_param(block, *ty)).collect();
            args.extend_from_slice(&f.vals[t.args]);
            let args = f.vals.extend(args);
            f.blocks[block].term = Term::Jump(Target { block: t.block, args });
            f.blocks[block].term_span = span;
            f.blocks[block].cold = f.blocks[t.block].cold;
            Target { block, args: Default::default() }
        };
        let mut term = f.blocks[b].term;
        match &mut term {
            Term::Br { then, els, .. } => {
                *then = split(f, *then, &[]);
                *els = split(f, *els, &[]);
            }
            Term::Switch { cases, default, .. } => {
                let mut all: Vec<(i64, Target)> = f.cases[*cases].to_vec();
                let mut made: Vec<(Target, Target)> = vec![];
                let mut once = |f: &mut Function, t: Target| {
                    if let Some(m) = made.iter().find(|m| m.0.block == t.block && f.vals[m.0.args] == f.vals[t.args]) {
                        return m.1;
                    }
                    let new = split(f, t, &[]);
                    made.push((t, new));
                    new
                };
                all.iter_mut().for_each(|c| c.1 = once(f, c.1));
                *default = once(f, *default);
                *cases = f.cases.extend(all);
            }
            _ => {}
        }
        f.blocks[b].term = term;
    }
}

fn count(f: &mut Function, counters: GlobalId, places: &mut i32, makers: &Makers) {
    split_edges(f);
    let cfg = Cfg::compute(f);
    let lost = doomed(f, &cfg);
    for &b in &cfg.rpo {
        if lost[b.0 as usize] || cfg.preds[b].len() > 1 {
            continue;
        }
        let (mut any, mut every) = (false, true);
        f.successors(b, |t| {
            if !lost[t.block.0 as usize] {
                any = true;
                every &= cfg.dominates(b, t.block);
            }
        });
        if any && every || makers.made(f.blocks[b].term_span) {
            continue;
        }
        let mut code = Code { f, made: vec![] };
        let at = code.put(Inst::GlobalAddr(counters, *places));
        let old = code.put(Inst::Load(Type::I8, at, 0, Mem::natural(Type::I8)));
        let one = code.put(Inst::Iconst(Type::I8, 1));
        let new = code.put(Inst::Bin(dream_ir::BinOp::Add, old, one));
        code.put(Inst::Store(new, at, 0, Mem::natural(Type::I8)));
        let made = code.made;
        f.blocks[b].insts.splice(0..0, made);
        *places += 1;
    }
}
