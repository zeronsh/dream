use crate::edit::rename;
use crate::ssa::repair;
use dream_base::{BitSet, FxHashMap, IndexVec};
use dream_ir::cfg::Cfg;
use dream_ir::entries::{enter_loops_at_one_place, zero};
use dream_ir::*;

pub const FIRST_WORD: u32 = 233;
const PAUSED: i32 = word(0);
const LAST: i32 = word(1);
const NEXT: i32 = word(2);
const GIVEN: i32 = word(3);
const INNERMOST: i32 = word(4);
const LOWEST: i32 = word(5);
const HOST: i32 = word(6);
const NESTED: i32 = word(7);
const WOKEN: i32 = word(8);

const RESUME: i32 = 0;
const PARENT: i32 = 4;
const PLACE: i32 = 8;
const FAILED: i32 = 12;
const RESULTS: u32 = 16;
const CODE_OF_NEW_STACK: i32 = 24;
const ALIGNMENT: u32 = 16;

const EXPORT: &str = "export.";

const fn word(n: u32) -> i32 {
    ((FIRST_WORD + n) * 4) as i32
}

pub fn may_switch_stacks(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| switches(f))
}

fn insts(f: &Function) -> impl Iterator<Item = &Inst> {
    f.blocks.iter().flat_map(|b| &b.insts).map(|i| &f.insts[*i].op)
}

fn switches(f: &Function) -> bool {
    insts(f).any(|op| matches!(op, Inst::SwitchStack { block: Value::NONE, .. }))
}

fn callees(f: &Function, mut each: impl FnMut(Callee)) {
    for op in insts(f) {
        if let Inst::Call(c, _) = op {
            each(*c);
        }
    }
    for b in f.blocks.iter() {
        if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = b.term {
            each(callee);
        }
    }
}

type Shape = (Vec<Type>, Vec<Type>, Option<Vec<Type>>);

fn shape(s: &Sig) -> Shape {
    let class = |ty: &Type| if ty.is_gpr() && *ty != Type::I64 { Type::I32 } else { *ty };
    let all = |list: &[Type]| list.iter().map(class).collect();
    (s.params.iter().map(|p| class(&p.ty)).collect(), all(&s.rets), s.errs.as_deref().map(all))
}

struct Pausing {
    functions: Vec<bool>,
    sigs: Vec<bool>,
}
impl Pausing {
    fn of(m: &Module, borders: &[FuncId]) -> Pausing {
        let mut shapes: FxHashMap<Shape, usize> = FxHashMap::default();
        let mut number = |s: &Sig| {
            let next = shapes.len();
            *shapes.entry(shape(s)).or_insert(next)
        };
        let of_sig: Vec<usize> = m.sigs.iter().map(&mut number).collect();
        let of_function: Vec<usize> = m.decls.iter().map(|d| number(&d.sig)).collect();
        let n = m.decls.len();
        let mut addressed = vec![false; n];
        let mut callers: Vec<Vec<FuncId>> = vec![vec![]; n];
        let mut through: Vec<Vec<FuncId>> = vec![vec![]; shapes.len()];
        let mut work = vec![];
        for (id, f) in m.bodies.iter_enumerated() {
            let Some(f) = f else { continue };
            insts(f).for_each(|op| {
                if let Inst::FuncAddr(g) = op {
                    addressed[g.0 as usize] = true;
                }
            });
            callees(f, |c| match c {
                Callee::Func(g) => callers[g.0 as usize].push(id),
                Callee::Indirect(_, s) => through[of_sig[s.0 as usize]].push(id),
            });
            if switches(f) {
                work.push(id);
            }
        }
        for g in m.globals.iter() {
            for (_, s, _) in &g.relocs {
                if let Sym::Func(f) = s {
                    addressed[f.0 as usize] = true;
                }
            }
        }
        let mut functions = vec![false; n];
        borders.iter().for_each(|f| functions[f.0 as usize] = true);
        let mut open = vec![false; shapes.len()];
        while let Some(f) = work.pop() {
            let k = f.0 as usize;
            if std::mem::replace(&mut functions[k], true) {
                continue;
            }
            work.extend_from_slice(&callers[k]);
            if addressed[k] && !std::mem::replace(&mut open[of_function[k]], true) {
                work.extend_from_slice(&through[of_function[k]]);
            }
        }
        borders.iter().for_each(|f| functions[f.0 as usize] = false);
        Pausing { functions, sigs: of_sig.iter().map(|s| open[*s]).collect() }
    }
    fn is(&self, c: Callee) -> bool {
        match c {
            Callee::Func(f) => self.functions[f.0 as usize],
            Callee::Indirect(_, s) => self.sigs[s.0 as usize],
        }
    }
}

pub fn make_pausable(m: &mut Module, on_web: bool) {
    debug_assert!(m.narrow);
    if !may_switch_stacks(m) {
        return;
    }
    let pausing = Pausing::of(m, &[]);
    let called_by_host = |m: &Module, f: FuncId| m.entry == Some(f) || m.decls[f].name.starts_with(EXPORT);
    let borders: Vec<FuncId> = m.decls.ids().filter(|f| pausing.functions[f.0 as usize] && called_by_host(m, *f)).collect();
    let inner: Vec<FuncId> = borders.iter().map(|f| move_away(m, *f)).collect();
    let renamed: FxHashMap<FuncId, FuncId> = borders.iter().copied().zip(inner.iter().copied()).collect();
    refer_to(m, &renamed);
    let pausing = Pausing::of(m, &borders);
    let list: Vec<FuncId> = m.decls.ids().filter(|f| pausing.functions[f.0 as usize]).collect();
    let mut again = vec![];
    for &f in &list {
        let name = format!("{}{}", m.decls[f].name, dream_ir::RESUMED);
        again.push(m.declare(name, resuming(), narrow()));
    }
    let made = {
        let m = &*m;
        dream_base::par::par_map_large(list.len(), |k| Split::new(m, &pausing, m.bodies[list[k]].as_ref().unwrap()).both(m, again[k]))
    };
    for ((f, r), (first, resumed)) in list.iter().zip(&again).zip(made) {
        m.define(*f, first);
        m.define(*r, resumed);
    }
    Host::new(m).surround(&borders, &inner, on_web);
}

fn resuming() -> Sig {
    Sig { params: vec![Param::new(Type::PTR32)], ..Sig::default() }
}

fn narrow() -> FuncAttrs {
    FuncAttrs { narrow: true, ..FuncAttrs::default() }
}

fn move_away(m: &mut Module, f: FuncId) -> FuncId {
    let d = m.decls[f].clone();
    let name = d.name.strip_prefix(EXPORT).unwrap_or(&d.name);
    let sig = Sig { conv: Conv::Dream, ..d.sig };
    let to = m.declare(format!("{name}.inside"), sig.clone(), FuncAttrs { export: false, ..d.attrs });
    let mut body = m.bodies[f].take().unwrap();
    body.sig = sig;
    body.attrs.export = false;
    m.define(to, body);
    to
}

fn refer_to(m: &mut Module, renamed: &FxHashMap<FuncId, FuncId>) {
    let turn = |f: &mut FuncId| {
        if let Some(to) = renamed.get(f) {
            *f = *to;
        }
    };
    for (_, s, _) in m.globals.iter_mut().flat_map(|g| &mut g.relocs) {
        if let Sym::Func(g) = s {
            turn(g);
        }
    }
    for f in m.bodies.iter_mut().flatten() {
        for i in f.insts.iter_mut() {
            if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = &mut i.op {
                turn(g);
            }
        }
        for b in f.blocks.iter_mut() {
            if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = &mut b.term {
                turn(g);
            }
        }
    }
}

struct Layout {
    offsets: Vec<u32>,
    end: u32,
}

fn lay_out(types: impl Iterator<Item = Type>, from: u32) -> Layout {
    let mut end = from;
    let offsets = types
        .map(|ty| {
            let at = end.next_multiple_of(ty.bytes().min(ALIGNMENT));
            end = at + ty.bytes();
            at
        })
        .collect();
    Layout { offsets, end }
}

fn aligned(ty: Type) -> Mem {
    Mem::align(ty.bytes().min(ALIGNMENT))
}

fn put(x: &mut Builder, v: Value, p: Value, off: i32) {
    let ty = x.f.ty(v);
    let (v, ty) = if ty == Type::B1 { (x.cast(CastOp::Zext, Type::I8, v), Type::I8) } else { (v, ty) };
    x.emit(Inst::Store(v, p, off, aligned(ty)));
}

fn get(x: &mut Builder, ty: Type, p: Value, off: i32) -> Value {
    if ty != Type::B1 {
        return x.ins(Inst::Load(ty, p, off, aligned(ty)));
    }
    let v = x.ins(Inst::Load(Type::I8, p, off, aligned(Type::I8)));
    let zero = x.iconst(Type::I8, 0);
    x.cmp(Cc::Ne, v, zero)
}

fn nothing(x: &mut Builder) -> Value {
    let none = x.i64(0);
    x.cast(CastOp::IntToPtr, Type::PTR32, none)
}

fn thread(x: &mut Builder) -> Value {
    x.ins(Inst::ThreadPtr)
}

fn word_of(x: &mut Builder, ty: Type, at: i32) -> Value {
    let t = thread(x);
    x.load(ty, t, at)
}

fn set_word(x: &mut Builder, at: i32, v: Value) {
    let t = thread(x);
    x.store(v, t, at);
}

fn set_number(x: &mut Builder, at: i32, n: i64) {
    let v = x.iconst(Type::I32, n);
    set_word(x, at, v);
}

fn is_paused(x: &mut Builder) -> Value {
    let p = word_of(x, Type::I32, PAUSED);
    let zero = x.iconst(Type::I32, 0);
    x.cmp(Cc::Ne, p, zero)
}

fn branch(x: &mut Builder, cond: Value, then: Block, els: Block, hint: Hint) {
    let (then, els) = (x.target(then, &[]), x.target(els, &[]));
    x.term(Term::Br { cond, then, els, hint });
}

#[derive(Clone, Copy)]
struct Switched {
    save: Value,
    to: Value,
    arg: Value,
}

struct Point {
    block: Block,
    next: Block,
    failed: Option<Block>,
    results: Vec<Value>,
    switched: Option<Switched>,
    kept: Vec<(Value, u32)>,
    computed: Vec<Value>,
}

struct Split<'a> {
    pausing: &'a Pausing,
    f: Function,
    points: Vec<Point>,
    slots: IndexVec<Slot, u32>,
    size: u32,
    align_log2: u8,
    homes: IndexVec<InstId, Block>,
}

fn is_computed_again(op: &Inst) -> bool {
    matches!(op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_) | Inst::SlotAddr(..) | Inst::ThreadPtr)
}

fn never_resumed(m: &Module, again: FuncId) -> Function {
    let d = &m.decls[again];
    let mut f = Function { sig: d.sig.clone(), attrs: d.attrs, ..Function::default() };
    f.add_block();
    f.add_param(Function::ENTRY, Type::PTR32);
    f.blocks[Function::ENTRY].term = Term::Trap(TrapCode::Unreachable);
    f
}

fn move_block(f: &mut Function, from: Block) -> Block {
    let to = f.add_block();
    let data = std::mem::take(&mut f.blocks[from]);
    for (k, p) in data.params.iter().enumerate() {
        f.values[*p].def = Def::Param(to, k as u32);
    }
    f.blocks[to] = data;
    to
}

impl<'a> Split<'a> {
    fn new(m: &Module, pausing: &'a Pausing, given: &Function) -> Split<'a> {
        let mut s = Split { pausing, f: given.clone(), points: vec![], slots: IndexVec::new(), size: 0, align_log2: ALIGNMENT.trailing_zeros() as u8, homes: IndexVec::new() };
        s.f.attrs.own_stack = false;
        let first = move_block(&mut s.f, Function::ENTRY);
        let types: Vec<Type> = s.f.sig.params.iter().map(|p| p.ty).collect();
        let params: Vec<Value> = types.iter().map(|ty| s.f.add_param(Function::ENTRY, *ty)).collect();
        for b in s.f.blocks.ids().collect::<Vec<_>>() {
            s.f.map_targets(b, |t| if t.block == Function::ENTRY { Target { block: first, ..t } } else { t });
        }
        Builder::at(&mut s.f, Function::ENTRY).jump(first, &params);
        let mut k = 0;
        while k < s.f.blocks.len() {
            s.split_block(Block(k as u32));
            k += 1;
        }
        s.keep_what_is_needed();
        s.arrange(m);
        s.homes = s.homes();
        s
    }

    fn split_block(&mut self, b: Block) {
        let f = &mut self.f;
        let place = f.blocks[b].insts.iter().position(|i| match f.insts[*i].op {
            Inst::Call(c, _) => self.pausing.is(c),
            Inst::SwitchStack { block, .. } => block.is_none(),
            _ => false,
        });
        if let Some(k) = place {
            let i = f.blocks[b].insts[k];
            let results = f.insts[i].results().collect();
            let next = f.add_block();
            let rest = f.blocks[b].insts.split_off(k + 1);
            let BlockData { term, term_span, cold, .. } = f.blocks[b];
            f.blocks[next] = BlockData { params: vec![], insts: rest, term, term_span, cold };
            f.blocks[b].term = Term::Jump(Target { block: next, args: Default::default() });
            f.blocks[b].term_span = f.spans[i];
            let switched = if let Inst::SwitchStack { save, to, arg, .. } = f.insts[i].op { Some(Switched { save, to, arg }) } else { None };
            if switched.is_some() {
                f.blocks[b].insts.pop();
            }
            self.points.push(Point { block: b, next, failed: None, results, switched, kept: vec![], computed: vec![] });
            return;
        }
        let Term::Invoke { callee, args, ok, err } = f.blocks[b].term else { return };
        if !self.pausing.is(callee) {
            return;
        }
        let span = f.blocks[b].term_span;
        let types = |f: &Function, t: Target| -> Vec<Type> {
            let params = &f.blocks[t.block].params;
            params[..params.len() - t.args.len()].iter().map(|v| f.ty(*v)).collect()
        };
        let (rets, errs) = (types(f, ok), types(f, err));
        let mut edge = |to: Target, lead: &[Type]| {
            let e = f.add_block();
            let mut all: Vec<Value> = lead.iter().map(|ty| f.add_param(e, *ty)).collect();
            all.extend_from_slice(&f.vals[to.args].to_vec());
            (e, all)
        };
        let ((went, given), (failed, given_err)) = (edge(ok, &rets), edge(err, &errs));
        let next = f.add_block();
        for (from, to, args) in [(went, next, vec![]), (next, ok.block, given), (failed, err.block, given_err)] {
            let mut x = Builder::at(f, from);
            x.span = span;
            x.jump(to, &args);
        }
        let to = |block| Target { block, args: Default::default() };
        f.blocks[b].term = Term::Invoke { callee, args, ok: to(went), err: to(failed) };
        let results = f.blocks[went].params.clone();
        self.points.push(Point { block: went, next, failed: Some(failed), results, switched: None, kept: vec![], computed: vec![] });
    }

    fn keep_what_is_needed(&mut self) {
        let f = &self.f;
        let cfg = Cfg::compute(f);
        let n = f.values.len();
        let mut live: IndexVec<Block, BitSet> = IndexVec::from_elem(BitSet::new(n), f.blocks.len());
        let mut out = BitSet::new(n);
        let leaving: FxHashMap<Block, (&[Value], Switched)> = self.points.iter().filter_map(|p| Some((p.block, (&p.results[..], p.switched?)))).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for &b in cfg.rpo.iter().rev() {
                out.clear();
                f.successors(b, |t| _ = out.union_with(&live[t.block]));
                let d = &f.blocks[b];
                f.term_operands(&d.term, |v| _ = out.insert(v.0 as usize));
                if let Some((results, s)) = leaving.get(&b) {
                    results.iter().for_each(|v| out.remove(v.0 as usize));
                    [s.save, s.to, s.arg].iter().for_each(|v| _ = out.insert(v.0 as usize));
                }
                for i in d.insts.iter().rev() {
                    f.insts[*i].results().for_each(|v| out.remove(v.0 as usize));
                    f.operands(&f.insts[*i].op, |v| _ = out.insert(v.0 as usize));
                }
                d.params.iter().for_each(|v| out.remove(v.0 as usize));
                changed |= live[b].union_with(&out);
            }
        }
        for p in &mut self.points {
            if !cfg.reachable(p.block) {
                continue;
            }
            let mut wanted = live[p.next].clone();
            if let Some(b) = p.failed {
                wanted.union_with(&live[b]);
            }
            for v in &p.results {
                wanted.remove(v.0 as usize);
            }
            let (computed, mut kept): (Vec<Value>, Vec<Value>) = wanted.iter().map(|v| Value(v as u32)).partition(|v| f.def_inst(*v).is_some_and(|op| is_computed_again(&op)));
            kept.sort_by_key(|v| std::cmp::Reverse(f.ty(*v).bytes()));
            p.computed = computed;
            p.kept = kept.into_iter().map(|v| (v, 0)).collect();
        }
        self.points.retain(|p| cfg.reachable(p.block));
    }

    fn arrange(&mut self, m: &Module) {
        let f = &self.f;
        let mut results = RESULTS;
        let mut widest = |s: &Sig| {
            for list in [Some(&s.rets), s.errs.as_ref()].into_iter().flatten() {
                results = results.max(lay_out(list.iter().copied(), RESULTS).end);
            }
        };
        callees(f, |c| {
            if self.pausing.is(c) {
                widest(m.callee_sig(c));
            }
        });
        let mut size = results;
        for p in &mut self.points {
            let places = lay_out(p.kept.iter().map(|k| f.ty(k.0)), results);
            size = size.max(places.end);
            p.kept.iter_mut().zip(places.offsets).for_each(|(k, at)| k.1 = at);
        }
        for s in f.slots.iter() {
            size = size.next_multiple_of(1 << s.align_log2);
            self.slots.push(size);
            size += s.size;
            self.align_log2 = self.align_log2.max(s.align_log2);
        }
        self.size = size.next_multiple_of(ALIGNMENT);
    }

    fn both(&self, m: &Module, again: FuncId) -> (Function, Function) {
        if self.points.is_empty() {
            return (self.f.clone(), never_resumed(m, again));
        }
        (self.first(again), self.resumed(m, again))
    }

    fn keep(&self, x: &mut Builder, p: &Point, frame: Value) {
        for (v, at) in &p.kept {
            put(x, *v, frame, *at as i32);
        }
    }

    fn leave(x: &mut Builder, s: Switched, frame: Value) {
        x.store(frame, s.save, 0);
        set_word(x, NEXT, s.to);
        let given = x.cast(CastOp::Trunc, Type::I32, s.arg);
        set_word(x, GIVEN, given);
        set_word(x, INNERMOST, frame);
        set_word(x, LAST, frame);
        set_number(x, PAUSED, 1);
    }

    fn first(&self, again: FuncId) -> Function {
        let mut f = self.f.clone();
        f.slots = IndexVec::new();
        let slot = f.slots.push(SlotData { size: self.size, align_log2: self.align_log2, lent: false });
        for n in f.insts.iter_mut() {
            if let Inst::SlotAddr(s, o) = &mut n.op {
                (*s, *o) = (slot, (self.slots[*s] as i32).wrapping_add(*o));
            }
        }
        for (k, p) in self.points.iter().enumerate() {
            f.blocks[p.block].term = Term::None;
            let span = f.blocks[p.block].term_span;
            let mut x = Builder::at(&mut f, p.block);
            x.span = span;
            if p.switched.is_none() {
                let paused = is_paused(&mut x);
                let save = x.block();
                branch(&mut x, paused, save, p.next, Hint::Unlikely);
                x.switch_to(save);
                x.f.blocks[save].cold = true;
            }
            let frame = x.ins(Inst::SlotAddr(slot, 0));
            self.keep(&mut x, p, frame);
            let code = x.ins(Inst::FuncAddr(again));
            x.store(code, frame, RESUME);
            let place = x.iconst(Type::I32, k as i64);
            x.store(place, frame, PLACE);
            let none = nothing(&mut x);
            x.store(none, frame, PARENT);
            match p.switched {
                Some(s) => Split::leave(&mut x, s, frame),
                None => {
                    let last = word_of(&mut x, Type::PTR32, LAST);
                    x.store(frame, last, PARENT);
                    set_word(&mut x, LAST, frame);
                }
            }
            let rets: Vec<Value> = self.f.sig.rets.iter().map(|ty| zero(&mut x, *ty)).collect();
            x.ret(&rets);
        }
        f.compact();
        f
    }

    fn resumed(&self, m: &Module, again: FuncId) -> Function {
        let mut f = self.f.clone();
        let sig = std::mem::replace(&mut f.sig, m.decls[again].sig.clone());
        f.attrs = m.decls[again].attrs;
        f.slots = IndexVec::new();
        f.blocks[Function::ENTRY] = BlockData::default();
        let frame = f.add_param(Function::ENTRY, Type::PTR32);
        for n in f.insts.iter_mut() {
            if let Inst::SlotAddr(s, o) = n.op {
                n.op = Inst::Addr { base: frame, index: Value::NONE, scale: 1, disp: (self.slots[s] as i32).wrapping_add(o) };
            }
        }
        for b in f.blocks.ids().collect::<Vec<_>>() {
            self.give_back(m, &mut f, b, frame, &sig);
        }
        let mut defs: FxHashMap<Value, Vec<(Block, Value)>> = FxHashMap::default();
        let mut reloads = vec![];
        for (k, p) in self.points.iter().enumerate() {
            f.blocks[p.block].term = Term::None;
            let span = f.blocks[p.block].term_span;
            let mut x = Builder::at(&mut f, p.block);
            x.span = span;
            if p.switched.is_none() {
                let paused = is_paused(&mut x);
                let save = x.block();
                branch(&mut x, paused, save, p.next, Hint::Unlikely);
                x.switch_to(save);
                x.f.blocks[save].cold = true;
            }
            self.keep(&mut x, p, frame);
            let place = x.iconst(Type::I32, k as i64);
            x.store(place, frame, PLACE);
            match p.switched {
                Some(s) => Split::leave(&mut x, s, frame),
                None => {
                    let last = word_of(&mut x, Type::PTR32, LAST);
                    x.store(frame, last, PARENT);
                }
            }
            x.ret(&[]);

            let reload = x.block();
            reloads.push(reload);
            x.switch_to(reload);
            for (v, at) in &p.kept {
                let ty = x.f.ty(*v);
                let now = get(&mut x, ty, frame, *at as i32);
                defs.entry(*v).or_default().push((reload, now));
            }
            for v in &p.computed {
                let op = x.f.def_inst(*v).unwrap();
                let now = x.ins(op);
                defs.entry(*v).or_default().push((reload, now));
            }
            let mut from = reload;
            if let Some(failed) = p.failed {
                let tag = x.load(Type::I32, frame, FAILED);
                let zero = x.iconst(Type::I32, 0);
                let bad = x.cmp(Cc::Ne, tag, zero);
                let (yes, no) = (x.block(), x.block());
                branch(&mut x, bad, yes, no, Hint::None);
                x.switch_to(yes);
                let types: Vec<Type> = x.f.blocks[failed].params.iter().map(|v| x.f.ty(*v)).collect();
                let values = loaded(&mut x, &types, frame);
                x.jump(failed, &values);
                x.switch_to(no);
                from = no;
            }
            let types: Vec<Type> = p.results.iter().map(|v| x.f.ty(*v)).collect();
            let values = match p.switched {
                Some(_) => {
                    let given = word_of(&mut x, Type::I32, GIVEN);
                    vec![x.cast(CastOp::Zext, Type::I64, given)]
                }
                None => loaded(&mut x, &types, frame),
            };
            for (v, now) in p.results.iter().zip(values) {
                defs.entry(*v).or_default().push((from, now));
            }
            x.jump(p.next, &[]);
        }
        let mut x = Builder::at(&mut f, Function::ENTRY);
        match reloads[..] {
            [only] => x.jump(only, &[]),
            _ => {
                let val = x.load(Type::I32, frame, PLACE);
                let last = reloads.pop().unwrap();
                let cases: Vec<(i64, Target)> = reloads.iter().enumerate().map(|(k, b)| (k as i64, x.target(*b, &[]))).collect();
                let default = x.target(last, &[]);
                let cases = x.f.cases.extend(cases);
                x.term(Term::Switch { val, cases, default });
            }
        }
        let gated = enter_loops_at_one_place(&mut f);
        let cfg = Cfg::compute(&f);
        if gated {
            for v in no_longer_dominated(&f, &cfg) {
                defs.entry(v).or_default();
            }
        }
        for (v, list) in &mut defs {
            let at = match self.f.values[*v].def {
                Def::Param(b, _) => b,
                Def::Inst(i, _) => self.homes[i],
            };
            if at.is_some() && at != Function::ENTRY {
                list.push((at, *v));
            }
        }
        if gated {
            let mut all: Vec<Value> = defs.keys().copied().collect();
            all.sort_unstable();
            let term = std::mem::replace(&mut f.blocks[Function::ENTRY].term, Term::None);
            for v in all {
                let ty = f.ty(v);
                let none = zero(&mut Builder::at(&mut f, Function::ENTRY), ty);
                defs.get_mut(&v).unwrap().push((Function::ENTRY, none));
            }
            f.blocks[Function::ENTRY].term = term;
        }
        repair(&mut f, &cfg, &defs);
        drop_needless_params(&mut f);
        f.compact();
        f
    }

    fn give_back(&self, m: &Module, f: &mut Function, b: Block, frame: Value, sig: &Sig) {
        let (term, span) = (f.blocks[b].term, f.blocks[b].term_span);
        let hand_over = |x: &mut Builder, list: &[Value], failed: bool| {
            let parent = x.load(Type::PTR32, frame, PARENT);
            if sig.errs.is_some() {
                let tag = x.iconst(Type::I32, failed as i64);
                x.store(tag, parent, FAILED);
            }
            let places = lay_out(list.iter().map(|v| x.f.ty(*v)), RESULTS);
            for (v, at) in list.iter().zip(places.offsets) {
                put(x, *v, parent, at as i32);
            }
            x.ret(&[]);
        };
        match term {
            Term::Ret(l) | Term::Fail(l) => {
                let list = f.vals[l].to_vec();
                f.blocks[b].term = Term::None;
                let mut x = Builder::at(f, b);
                x.span = span;
                hand_over(&mut x, &list, matches!(term, Term::Fail(_)));
            }
            Term::TailCall(callee, args) => {
                f.blocks[b].term = Term::None;
                let theirs = m.callee_sig(callee).clone();
                let mut x = Builder::at(f, b);
                x.span = span;
                let rets = if theirs.errs.is_none() {
                    let i = x.f.make_inst(Inst::Call(callee, args), &theirs.rets, span);
                    x.f.blocks[b].insts.push(i);
                    x.f.insts[i].results().collect()
                } else {
                    let mut edge = |types: &[Type]| {
                        let e = x.f.add_block();
                        (e, types.iter().map(|ty| x.f.add_param(e, *ty)).collect::<Vec<Value>>())
                    };
                    let (ok, rets) = edge(&theirs.rets);
                    let (err, errs) = edge(theirs.errs.as_ref().unwrap());
                    let to = |block| Target { block, args: Default::default() };
                    x.term(Term::Invoke { callee, args, ok: to(ok), err: to(err) });
                    x.switch_to(err);
                    hand_over(&mut x, &errs, true);
                    x.switch_to(ok);
                    rets
                };
                if self.pausing.is(callee) {
                    let paused = is_paused(&mut x);
                    let (save, next) = (x.block(), x.block());
                    branch(&mut x, paused, save, next, Hint::Unlikely);
                    x.switch_to(save);
                    let last = word_of(&mut x, Type::PTR32, LAST);
                    let parent = x.load(Type::PTR32, frame, PARENT);
                    x.store(parent, last, PARENT);
                    x.ret(&[]);
                    x.switch_to(next);
                }
                hand_over(&mut x, &rets, false);
            }
            _ => {}
        }
    }

    fn homes(&self) -> IndexVec<InstId, Block> {
        let mut homes = IndexVec::from_elem(Block::NONE, self.f.insts.len());
        for (b, d) in self.f.blocks.iter_enumerated() {
            for i in &d.insts {
                homes[*i] = b;
            }
        }
        homes
    }
}

fn loaded(x: &mut Builder, types: &[Type], frame: Value) -> Vec<Value> {
    let places = lay_out(types.iter().copied(), RESULTS);
    types.iter().zip(places.offsets).map(|(ty, at)| get(x, *ty, frame, at as i32)).collect()
}

fn no_longer_dominated(f: &Function, cfg: &Cfg) -> Vec<Value> {
    let mut homes = IndexVec::from_elem(Block::NONE, f.values.len());
    for &b in &cfg.rpo {
        f.blocks[b].params.iter().for_each(|v| homes[*v] = b);
        for i in &f.blocks[b].insts {
            f.insts[*i].results().for_each(|v| homes[v] = b);
        }
    }
    let mut found: Vec<Value> = vec![];
    for &b in &cfg.rpo {
        let mut look = |v: Value| {
            if homes[v].is_some() && !cfg.dominates(homes[v], b) {
                found.push(v);
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    found.sort_unstable();
    found.dedup();
    found
}

fn drop_needless_params(f: &mut Function) {
    loop {
        let cfg = Cfg::compute(f);
        let mut only: FxHashMap<Value, Option<Value>> = FxHashMap::default();
        for &b in &cfg.rpo {
            f.successors(b, |t| {
                let params = &f.blocks[t.block].params;
                let lead = params.len() - t.args.len();
                params[..lead].iter().for_each(|p| _ = only.insert(*p, None));
                for (p, v) in params[lead..].iter().zip(&f.vals[t.args]) {
                    if p != v {
                        only.entry(*p).and_modify(|o| *o = o.filter(|o| o == v)).or_insert(Some(*v));
                    }
                }
            });
        }
        let names: FxHashMap<Value, Value> = only.into_iter().filter_map(|(p, v)| Some((p, v?))).collect();
        if names.is_empty() {
            return;
        }
        let gone: FxHashMap<Block, Vec<bool>> = cfg.rpo.iter().map(|b| (*b, f.blocks[*b].params.iter().map(|p| names.contains_key(p)).collect::<Vec<bool>>())).filter(|g| g.1.contains(&true)).collect();
        for &b in &cfg.rpo {
            let mut targets = vec![];
            f.successors(b, |t| targets.push(t));
            for t in &mut targets {
                if let Some(gone) = gone.get(&t.block) {
                    let lead = gone.len() - t.args.len();
                    let rest: Vec<Value> = f.vals[t.args].iter().zip(&gone[lead..]).filter(|a| !a.1).map(|a| *a.0).collect();
                    t.args = f.vals.extend(rest);
                }
            }
            let mut targets = targets.into_iter();
            f.map_targets(b, |_| targets.next().unwrap());
        }
        for (b, gone) in &gone {
            let mut k = 0;
            f.blocks[*b].params.retain(|_| {
                k += 1;
                !gone[k - 1]
            });
            for (k, p) in f.blocks[*b].params.clone().into_iter().enumerate() {
                f.values[p].def = Def::Param(*b, k as u32);
            }
        }
        rename(f, &cfg.rpo, &names);
    }
}

struct Host<'a> {
    m: &'a mut Module,
    get_stack: FuncId,
    set_stack: FuncId,
    run: FuncId,
    root: GlobalId,
}

const ROOT_BYTES: usize = 256;
const STACK_OF_START: i32 = 12;

impl<'a> Host<'a> {
    fn new(m: &'a mut Module) -> Host<'a> {
        let engine = |m: &mut Module, name: &str, sig: Sig| m.declare(name, Sig { conv: Conv::Wasm, ..sig }, narrow());
        let get_stack = engine(m, "extern.stack.get@wasm#paused", Sig { rets: vec![Type::PTR32], ..Sig::default() });
        let set_stack = engine(m, "extern.stack.set@wasm#paused", resuming());
        let run = m.declare("run_paused", Sig { rets: vec![Type::B1], ..resuming() }, narrow());
        let root = m.globals.push(Global { name: "root_of_paused".into(), data: vec![0; ROOT_BYTES], zeroed: 0, align_log2: 4, writable: true, relocs: vec![] });
        Host { m, get_stack, set_stack, run, root }
    }

    fn body(&self, f: FuncId) -> Function {
        Function { sig: self.m.decls[f].sig.clone(), attrs: self.m.decls[f].attrs, ..Function::default() }
    }

    fn surround(mut self, borders: &[FuncId], inner: &[FuncId], on_web: bool) {
        self.write_run();
        let mut starts = false;
        for (f, g) in borders.iter().zip(inner) {
            if self.m.entry == Some(*f) {
                self.write_start(*f, *g);
                starts = true;
            } else {
                self.write_export(*f, *g);
            }
        }
        if on_web && starts {
            self.write_resume();
            self.write_wake();
        }
    }

    fn write_run(&mut self) {
        let new_stack = self.m.sigs.push(Sig { params: vec![Param::new(Type::I32)], rets: vec![Type::I32], ..Sig::default() });
        let paused = self.m.sigs.push(resuming());
        let mut f = self.body(self.run);
        let mut x = Builder::start(&mut f);
        let stop = x.param(0);
        let (head, host, go) = (x.block(), x.block(), x.block());
        x.jump(head, &[]);

        x.switch_to(head);
        set_number(&mut x, PAUSED, 0);
        let next = word_of(&mut x, Type::PTR32, NEXT);
        let innermost = word_of(&mut x, Type::PTR32, INNERMOST);
        let statics = thread(&mut x);
        let on_first_stack = x.cmp(Cc::Ult, innermost, statics);
        let before = word_of(&mut x, Type::PTR32, LOWEST);
        let lowest = x.ins(Inst::Select(on_first_stack, innermost, before));
        set_word(&mut x, LOWEST, lowest);
        let frame = x.f.add_param(go, Type::PTR32);
        let none = nothing(&mut x);
        let idle = x.cmp(Cc::Eq, next, none);
        x.br(idle, host, &[], go, &[next]);

        x.switch_to(host);
        x.call(Callee::Func(self.set_stack), &[], &[lowest]);
        let yes = x.iconst(Type::B1, 1);
        x.ret(&[yes]);

        x.switch_to(go);
        x.call(Callee::Func(self.set_stack), &[], &[frame]);
        let parent = x.load(Type::PTR32, frame, PARENT);
        let code = x.load(Type::PTR32, frame, RESUME);
        let none = nothing(&mut x);
        let is_new = x.cmp(Cc::Eq, code, none);
        let (begin, resume, after, up, more, done, lost) = (x.block(), x.block(), x.block(), x.block(), x.block(), x.block(), x.block());
        branch(&mut x, is_new, begin, resume, Hint::None);

        x.switch_to(begin);
        let code_of_new = x.load(Type::PTR32, frame, CODE_OF_NEW_STACK);
        let given = word_of(&mut x, Type::I32, GIVEN);
        x.call(Callee::Indirect(code_of_new, new_stack), &[Type::I32], &[given]);
        x.jump(after, &[]);

        x.switch_to(resume);
        x.call(Callee::Indirect(code, paused), &[], &[frame]);
        x.jump(after, &[]);

        x.switch_to(after);
        let again = is_paused(&mut x);
        branch(&mut x, again, head, up, Hint::None);

        x.switch_to(up);
        let is_last = x.cmp(Cc::Eq, parent, stop);
        branch(&mut x, is_last, done, more, Hint::None);

        x.switch_to(more);
        let none = nothing(&mut x);
        let no_parent = x.cmp(Cc::Eq, parent, none);
        x.br(no_parent, lost, &[], go, &[parent]);

        x.switch_to(lost);
        x.term(Term::Trap(TrapCode::Unreachable));

        x.switch_to(done);
        let no = x.iconst(Type::B1, 0);
        x.ret(&[no]);
        self.m.define(self.run, f);
    }

    fn write_export(&mut self, f: FuncId, inner: FuncId) {
        let rets = self.m.decls[f].sig.rets.clone();
        let mut body = self.body(f);
        let mut x = Builder::start(&mut body);
        let root = x.slot(lay_out(rets.iter().copied(), RESULTS).end.next_multiple_of(ALIGNMENT), ALIGNMENT);
        let deeper = |x: &mut Builder, by: i64| {
            let n = word_of(x, Type::I32, NESTED);
            let by = x.iconst(Type::I32, by);
            let n = x.bin(BinOp::Add, n, by);
            set_word(x, NESTED, n);
        };
        deeper(&mut x, 1);
        let args = x.f.blocks[Function::ENTRY].params.clone();
        let given = x.call(Callee::Func(inner), &rets, &args);
        let (wait, done) = (x.block(), x.block());
        let results: Vec<Value> = rets.iter().map(|ty| x.f.add_param(done, *ty)).collect();
        let paused = is_paused(&mut x);
        x.br(paused, wait, &[], done, &given);

        x.switch_to(wait);
        let at = x.ins(Inst::SlotAddr(root, 0));
        let last = word_of(&mut x, Type::PTR32, LAST);
        x.store(at, last, PARENT);
        let stack = x.call(Callee::Func(self.get_stack), &[Type::PTR32], &[])[0];
        let waits = x.call(Callee::Func(self.run), &[Type::B1], &[at])[0];
        let (stuck, fine) = (x.block(), x.block());
        branch(&mut x, waits, stuck, fine, Hint::Unlikely);
        x.switch_to(stuck);
        x.term(Term::Trap(TrapCode::Unreachable));
        x.switch_to(fine);
        x.call(Callee::Func(self.set_stack), &[], &[stack]);
        let given = loaded(&mut x, &rets, at);
        x.jump(done, &given);

        x.switch_to(done);
        deeper(&mut x, -1);
        x.ret(&results);
        self.m.define(f, body);
    }

    fn write_start(&mut self, f: FuncId, inner: FuncId) {
        let Sig { params, rets, .. } = self.m.decls[f].sig.clone();
        debug_assert!(lay_out(rets.iter().copied(), RESULTS).end as usize <= ROOT_BYTES);
        self.m.decls[f].sig = Sig::default();
        let mut body = self.body(f);
        let mut x = Builder::start(&mut body);
        let stack = x.call(Callee::Func(self.get_stack), &[Type::PTR32], &[])[0];
        let root = x.ins(Inst::GlobalAddr(self.root, 0));
        x.store(stack, root, STACK_OF_START);
        let args: Vec<Value> = params.iter().map(|p| zero(&mut x, p.ty)).collect();
        x.call(Callee::Func(inner), &rets, &args);
        let (wait, done) = (x.block(), x.block());
        let paused = is_paused(&mut x);
        branch(&mut x, paused, wait, done, Hint::None);
        x.switch_to(wait);
        let last = word_of(&mut x, Type::PTR32, LAST);
        x.store(root, last, PARENT);
        self.go_on(&mut x);
        x.switch_to(done);
        x.ret(&[]);
        self.m.define(f, body);
    }

    fn go_on(&self, x: &mut Builder) {
        let root = x.ins(Inst::GlobalAddr(self.root, 0));
        let waits = x.call(Callee::Func(self.run), &[Type::B1], &[root])[0];
        let (later, done) = (x.block(), x.block());
        branch(x, waits, later, done, Hint::None);
        x.switch_to(done);
        let stack = x.load(Type::PTR32, root, STACK_OF_START);
        x.call(Callee::Func(self.set_stack), &[], &[stack]);
        x.ret(&[]);
        x.switch_to(later);
        x.ret(&[]);
    }

    fn resume(&self, x: &mut Builder) {
        let host = word_of(x, Type::PTR32, HOST);
        let none = nothing(x);
        let nobody = x.cmp(Cc::Eq, host, none);
        let (yes, no) = (x.block(), x.block());
        branch(x, nobody, no, yes, Hint::None);
        x.switch_to(no);
        x.ret(&[]);
        x.switch_to(yes);
        let none = nothing(x);
        set_word(x, HOST, none);
        set_word(x, NEXT, host);
        set_number(x, GIVEN, 0);
        self.go_on(x);
    }

    fn write_resume(&mut self) {
        let f = self.m.declare("export.resume", Sig::default(), FuncAttrs { export: true, ..narrow() });
        let mut body = self.body(f);
        let mut x = Builder::start(&mut body);
        self.resume(&mut x);
        self.m.define(f, body);
    }

    fn write_wake(&mut self) {
        let two = Sig { params: vec![Param::new(Type::I32); 2], ..Sig::default() };
        let woken = self.m.sigs.push(two.clone());
        let f = self.m.declare("export.wake", two, FuncAttrs { export: true, ..narrow() });
        let mut body = self.body(f);
        let mut x = Builder::start(&mut body);
        let code = word_of(&mut x, Type::PTR32, WOKEN);
        let none = nothing(&mut x);
        let nobody = x.cmp(Cc::Eq, code, none);
        let (told, tell) = (x.block(), x.block());
        branch(&mut x, nobody, told, tell, Hint::None);
        x.switch_to(tell);
        let args = [x.param(0), x.param(1)];
        x.call(Callee::Indirect(code, woken), &[], &args);
        x.jump(told, &[]);
        x.switch_to(told);
        self.resume(&mut x);
        self.m.define(f, body);
    }
}
