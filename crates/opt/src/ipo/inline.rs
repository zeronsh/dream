use super::heads;
use super::summarize::{Cost, Gain};
use super::ways::Ways;
use crate::pm::{Body, Change, Noted, Pass, Read};
use dream_base::{FxHashMap, Span};
use dream_ir::*;

pub const INLINE: Pass = Pass { name: "inline", run: |b| run(b, false) };
pub const INLINE_HEADS: Pass = Pass { name: "inline-heads", run: |b| run(b, true) };

pub const UNFOLD: Pass = Pass { name: "unfold-recursion", run: unfold };

const UNFOLDED: usize = 60;
const UNFOLDED_MOST: usize = 260;
const UNFOLDED_LEVELS: usize = 3;
const SMALL: i64 = 45;
const IN_LOOP: i64 = 90;
const AS_A_CALL: i64 = 8;
const CALL_IF_SMALL: i64 = 4;
const ONE_COMPARISON: i64 = 12;
const OFTEN: i64 = 20;
const OFTEN_IN_LOOP: i64 = 20;
const FEW_COPIES: i64 = 100;
const MANY_COPIES: i64 = 400;
const COPIES_IN_ONE: i64 = 200;
const ONLY_SITE: i64 = 400;
const MAX_SLOT_BYTES: u64 = 4096;
const MAX_GROWTH: usize = 6000;
const MAX_IN_CIRCLES: usize = 2000;

struct Place {
    cold: bool,
    depth: u32,
    full: bool,
    calls: i64,
    hands_on: bool,
}

struct Site {
    block: Block,
    at: usize,
    callee: FuncId,
    depth: u32,
}

pub fn has_calls(f: &Function) -> bool {
    f.blocks.iter().any(|b| matches!(b.term, Term::Invoke { .. } | Term::TailCall(..)) || b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..))))
}

fn run(body: &mut Body, only_heads: bool) -> Change {
    let cx = body.cx;
    let Some(inliner) = cx.inliner else { return Change::None };
    let mut times: FxHashMap<FuncId, i64> = FxHashMap::default();
    for b in body.f.blocks.iter() {
        let term = if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = b.term { Some(callee) } else { None };
        let insts = b.insts.iter().filter_map(|i| if let Inst::Call(c, _) = body.f.insts[*i].op { Some(c) } else { None });
        for c in insts.chain(term) {
            if let Callee::Func(g) = c
                && !b.cold
            {
                *times.entry(g).or_default() += 1;
            }
        }
    }
    let cfg = body.cfg();
    let loops = body.loops();
    let mut sites = vec![];
    let mut quick_ways = false;
    let mut grown = 0;
    let own = std::cell::OnceCell::new();
    let most: usize = body.f.blocks.iter().map(|b| b.insts.len() + 1).sum();
    let hands_on = body.f.blocks.iter().any(|b| matches!(b.term, Term::TailCall(..)));
    for &b in &cfg.rpo {
        let bd = &body.f.blocks[b];
        let depth = loops.depth(b);
        let direct = |c: Callee| if let Callee::Func(g) = c { Some(g) } else { None };
        let mut consider = |at: usize, g: FuncId, results: &[Value], args: dream_base::List<Value>| {
            if crate::laws::waits(body, Callee::Func(g), results, &body.f.vals[args]) {
                return;
            }
            let is_finished = inliner.finished.has(g);
            cx.note(Noted::Finished(g, is_finished));
            if !is_finished {
                return;
            }
            let cost = inliner.finished.cost(g);
            if is_too_large(cx.m, g, cost, inliner.graph.copies(g)) {
                cx.read(Read::TooLarge(g));
                return;
            }
            cx.read(Read::Cost(g));
            let n = if only_heads { cost.head.unwrap_or(0) as usize } else { cost.live };
            let is_full = |least: usize, limit: fn(usize) -> usize| {
                most + grown + n > least && {
                    let own = *own.get_or_init(|| body.f.live_insts());
                    own + grown + n > limit(own).max(least)
                }
            };
            if cost.recursive && is_full(MAX_IN_CIRCLES, |own| own + own / 4) {
                return;
            }
            let place = Place { cold: bd.cold, depth, full: is_full(MAX_GROWTH, |own| own * 4), calls: times.get(&g).copied().unwrap_or(1), hands_on };
            let chosen = if only_heads { quick_ways_help(&body.f, cx, g, cost, &place) } else { worthwhile(&body.f, cx, g, cost, args, &place) };
            if chosen {
                grown += n;
                sites.push(Site { block: b, at, callee: g, depth });
            } else {
                quick_ways |= quick_ways_help(&body.f, cx, g, cost, &place);
            }
        };
        for (at, i) in bd.insts.iter().enumerate() {
            if let Inst::Call(c, args) = body.f.insts[*i].op {
                if let Some(g) = direct(c) {
                    let results: Vec<Value> = body.f.insts[*i].results().collect();
                    consider(at, g, &results, args);
                }
            }
        }
        if let Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) = bd.term {
            if let Some(g) = direct(callee) {
                consider(bd.insts.len(), g, &[], args);
            }
        }
    }
    body.quick_ways = quick_ways;
    if sites.is_empty() {
        return Change::None;
    }
    let claims_hold = !cfg.has_loops_with_several_entries();
    let mut cut: FxHashMap<FuncId, Function> = FxHashMap::default();
    for s in sites.iter().rev() {
        cx.read(Read::Body(s.callee));
        let whole = inliner.finished.body(s.callee).expect("a function that is copied is finished");
        let g = if only_heads { cut.entry(s.callee).or_insert_with(|| heads::cut(whole, s.callee)) } else { whole };
        splice(&mut body.f, g, s, claims_hold);
    }
    Change::Cfg
}

fn unfold(body: &mut Body) -> Change {
    let d = &body.cx.m.decls[body.id];
    let slots: u64 = body.f.slots.iter().map(|s| s.size as u64).sum();
    if body.cx.opts.small || body.f.attrs.small || d.sig.conv != Conv::Dream || d.attrs.own_stack || d.attrs.cold || d.attrs.inline == Inline::Never || slots > 0 || body.f.has_more_than(UNFOLDED) {
        return Change::None;
    }
    let own = Callee::Func(body.id);
    let mut once: Option<Function> = None;
    for level in 0..UNFOLDED_LEVELS {
        let cfg = body.cfg();
        let loops = body.loops();
        let mut sites = vec![];
        for &b in cfg.rpo.iter().filter(|b| !body.f.blocks[**b].cold) {
            let bd = &body.f.blocks[b];
            let depth = loops.depth(b);
            let calls = bd.insts.iter().enumerate().filter(|(_, i)| matches!(body.f.insts[**i].op, Inst::Call(c, _) if c == own));
            sites.extend(calls.map(|(at, _)| Site { block: b, at, callee: body.id, depth }));
            if matches!(bd.term, Term::Invoke { callee, .. } if callee == own) {
                sites.push(Site { block: b, at: bd.insts.len(), callee: body.id, depth });
            }
        }
        if sites.is_empty() || body.f.live_insts() + sites.len() * once.as_ref().unwrap_or(&body.f).live_insts() > UNFOLDED_MOST {
            return Change::cfg(level > 0);
        }
        let claims_hold = !cfg.has_loops_with_several_entries();
        let g = once.get_or_insert_with(|| body.f.clone());
        for s in sites.iter().rev() {
            splice(&mut body.f, g, s, claims_hold);
        }
        body.invalidate(Change::Cfg);
    }
    Change::Cfg
}

fn fixed_size(m: &Module, g: FuncId, size: u32) -> i64 {
    let sig = &m.decls[g].sig;
    size as i64 - 3 - sig.params.len() as i64 - sig.rets.len() as i64
}

pub fn is_too_large(m: &Module, g: FuncId, cost: &Cost, copies: u32) -> bool {
    let limit = if copies > 1 { IN_LOOP } else { ONLY_SITE };
    let most: i64 = cost.gains.iter().map(|g| (g.constant + g.func).max(g.slot) as i64).sum();
    cost.head.is_none() && m.decls[g].attrs.inline != Inline::Always && fixed_size(m, g, cost.size) - most > limit
}

pub fn copies_of(cx: &crate::pm::ModCx, g: FuncId) -> i64 {
    cx.inliner.map_or(i64::MAX, |i| i.graph.copies(g) as i64) + (cx.m.decls[g].attrs.export || cx.m.entry == Some(g)) as i64
}

fn as_many(size: i64, copies: i64) -> (i64, i64) {
    let ends = [0, 1, FEW_COPIES / size + 1, MANY_COPIES / size + 1, i64::MAX];
    let least = ends.iter().filter(|e| **e < copies).max().map_or(0, |e| e + 1);
    let most = ends.iter().filter(|e| **e >= copies).min().copied().unwrap_or(copies);
    (least, most)
}

fn known(f: &Function, w: &Ways, arg: Value) -> Option<i64> {
    let Some(field) = w.field else { return f.as_iconst(arg) };
    let Some(Inst::SlotAddr(slot, at)) = f.def_inst(arg) else { return None };
    let to_field = |p: Value, off: i32| matches!(f.def_inst(p), Some(Inst::SlotAddr(s, o)) if s == slot && o + off == at + field);
    let mut stored = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| if let Inst::Store(v, p, off, _) = f.insts[*i].op { to_field(p, off).then(|| f.as_iconst(v)) } else { None });
    stored.next().flatten().filter(|k| stored.all(|x| x == Some(*k)))
}

fn quick_ways_help(f: &Function, cx: &crate::pm::ModCx, g: FuncId, cost: &Cost, at: &Place) -> bool {
    let attrs = &cx.m.decls[g].attrs;
    cost.head.is_some() && !(cx.opts.small || f.attrs.is_small()) && attrs.inline != Inline::Never && (f.attrs.newer || !attrs.newer) && (f.attrs.scalar || !attrs.scalar) && !(cost.recursive || at.cold || attrs.cold || at.full)
}

fn worthwhile(f: &Function, cx: &crate::pm::ModCx, g: FuncId, cost: &Cost, args: dream_base::List<Value>, at: &Place) -> bool {
    let attrs = &cx.m.decls[g].attrs;
    if attrs.newer && !f.attrs.newer || attrs.scalar && !f.attrs.scalar {
        return false;
    }
    let copies = copies_of(cx, g);
    let may_join = cx.opts.small && cx.opts.cpu.arch.is_narrow() && !attrs.own_stack;
    let joins = may_join && copies == 1;
    if may_join {
        cx.note(Noted::Copies(g, copies, copies));
    }
    if attrs.inline == Inline::Never && !joins || cost.recursive {
        return attrs.inline == Inline::Always;
    }
    let gain = |(v, g): (&Value, &Gain)| match f.def_inst(*v) {
        Some(Inst::Iconst(..) | Inst::Fconst(..) | Inst::GlobalAddr(..)) => g.constant as i64,
        Some(Inst::FuncAddr(_)) => (g.func + g.constant) as i64,
        Some(Inst::SlotAddr(..)) => g.slot as i64,
        Some(Inst::Addr { base, index, .. }) if index.is_none() && matches!(f.def_inst(base), Some(Inst::SlotAddr(..))) => g.slot as i64,
        _ => 0,
    };
    let args = &f.vals[args];
    let mut size = fixed_size(cx.m, g, cost.size) - args.iter().zip(&cost.gains).map(gain).sum::<i64>();
    let mut most = OFTEN;
    let mut takes_one_way = false;
    if attrs.inline == Inline::Always
        && let Some(w) = &cost.ways
        && let Some(k) = known(f, w, args[w.param as usize])
    {
        size = size.min(fixed_size(cx.m, g, w.size(k)));
        takes_one_way = true;
        most = if at.depth > 0 { IN_LOOP } else { SMALL };
    }
    if size <= 0 {
        return true;
    }
    let is_small = cx.opts.small || f.attrs.is_small();
    let (least, most_alike) = if is_small && takes_one_way { (copies, copies) } else { as_many(size, copies) };
    cx.note(Noted::Copies(g, least, most_alike));
    if is_small {
        let is_only_site = copies == 1 && cost.slot_bytes <= MAX_SLOT_BYTES && !at.full;
        let saved = if takes_one_way { cost.size as i64 / copies.max(1) } else { 0 };
        let is_small_enough = size <= if is_only_site { ONLY_SITE } else { CALL_IF_SMALL + saved };
        if is_small_enough || !attrs.insists || f.attrs.cold {
            return is_small_enough;
        }
    }
    let grows = size.saturating_mul(copies - 1);
    if attrs.inline == Inline::Always {
        return size <= if at.cold { AS_A_CALL } else if grows > MANY_COPIES && (is_small || !at.hands_on) { most } else { i64::MAX };
    }
    if at.cold || attrs.cold || at.full || cost.slot_bytes > MAX_SLOT_BYTES {
        return false;
    }
    if copies == 1 {
        return size <= ONLY_SITE;
    }
    if size * (at.calls - 1) > COPIES_IN_ONE {
        return size <= if at.depth > 0 { ONE_COMPARISON } else { AS_A_CALL };
    }
    size <= match at.depth > 0 {
        true if grows > MANY_COPIES => OFTEN_IN_LOOP,
        true => IN_LOOP,
        false if grows > FEW_COPIES => OFTEN,
        false => SMALL,
    }
}

pub struct Endless(pub FuncId);

pub type Told<'a> = &'a dyn Fn(Span, Span) -> Span;

pub fn joined(m: &Module, root: FuncId, told: Told) -> Result<Function, Endless> {
    joined_but(m, root, told, &|_| false)
}

pub fn joined_but(m: &Module, root: FuncId, told: Told, stays: &dyn Fn(FuncId) -> bool) -> Result<Function, Endless> {
    let mut all = FxHashMap::default();
    join_into(m, root, told, stays, &mut vec![], &mut all)?;
    Ok(all.remove(&root).unwrap())
}

pub fn write_out_call(f: &mut Function, call: InstId, g: &Function) {
    let Callee::Func(callee) = (match f.insts[call].op {
        Inst::Call(c, _) => c,
        _ => unreachable!("only a call is written out"),
    }) else {
        unreachable!("a known function is written out")
    };
    let (block, at) = f.blocks.iter_enumerated().find_map(|(b, d)| d.insts.iter().position(|i| *i == call).map(|at| (b, at))).unwrap();
    let mut g = g.clone();
    g.compact();
    splice(f, &g, &Site { block, at, callee, depth: 0 }, false);
}

fn join_into(m: &Module, id: FuncId, told: Told, stays: &dyn Fn(FuncId) -> bool, above: &mut Vec<FuncId>, done: &mut FxHashMap<FuncId, Function>) -> Result<(), Endless> {
    if above.contains(&id) {
        return Err(Endless(id));
    }
    if done.contains_key(&id) {
        return Ok(());
    }
    let mut f = m.bodies[id].clone().expect("a function whose calls are joined has a body");
    f.compact();
    let cfg = cfg::Cfg::compute(&f);
    let loops = cfg::Loops::compute(&f, &cfg);
    let claims_hold = !cfg.has_loops_with_several_entries();
    let mut sites = vec![];
    for b in f.blocks.ids() {
        let bd = &f.blocks[b];
        let mut add = |at: usize, c: Callee| {
            if let Callee::Func(callee) = c
                && m.bodies[callee].is_some()
                && !stays(callee)
            {
                sites.push(Site { block: b, at, callee, depth: loops.depth(b) });
            }
        };
        for (at, i) in bd.insts.iter().enumerate() {
            if let Inst::Call(c, _) = f.insts[*i].op {
                add(at, c);
            }
        }
        if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = bd.term {
            add(bd.insts.len(), callee);
        }
    }
    above.push(id);
    for s in &sites {
        join_into(m, s.callee, told, stays, above, done)?;
    }
    above.pop();
    for s in sites.iter().rev() {
        let site = f.blocks[s.block].insts.get(s.at).map_or(f.blocks[s.block].term_span, |i| f.spans[*i]);
        let g = done.get_mut(&s.callee).unwrap();
        let own = g.clone();
        g.spans.iter_mut().chain(g.blocks.iter_mut().map(|b| &mut b.term_span)).for_each(|x| *x = told(*x, site));
        splice(&mut f, g, s, claims_hold);
        *g = own;
    }
    done.insert(id, f);
    Ok(())
}

fn splice(f: &mut Function, g: &Function, s: &Site, claims_hold: bool) {
    let np = g.blocks[Function::ENTRY].params.len() as u32;
    let bd = &mut f.blocks[s.block];
    let (term, term_span, cold) = (bd.term, bd.term_span, bd.cold);
    let mut tail = bd.insts.split_off(s.at);
    enum After {
        Call(Block),
        Invoke(Target, Target),
        Tail,
    }
    let (args, after) = if tail.is_empty() {
        match term {
            Term::Invoke { args, ok, err, .. } => (args, After::Invoke(ok, err)),
            Term::TailCall(_, args) => (args, After::Tail),
            _ => unreachable!(),
        }
    } else {
        let call = tail.remove(0);
        let node = f.insts[call];
        let Inst::Call(_, args) = node.op else { unreachable!() };
        let cont = f.add_block();
        let params: Vec<Value> = node.results().collect();
        for (k, r) in params.iter().enumerate() {
            f.values[*r].def = Def::Param(cont, k as u32);
        }
        f.insts[call] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
        f.blocks[cont] = BlockData { params, insts: tail, term, term_span, cold };
        (args, After::Call(cont))
    };
    let args = f.vals[args].to_vec();
    let context = |f: &Function| f.sig.params.iter().position(|p| p.has(Param::CTX));
    let same_context = context(g).is_some_and(|k| context(f).is_some_and(|c| f.blocks[Function::ENTRY].params[c] == args[k]));
    let kept = if same_context { !(Mem::INVARIANT | Mem::DEREF) } else { !(Mem::INVARIANT | Mem::DEREF | Mem::APART) };
    let (vbase, ibase, bbase) = (f.values.len() as u32, f.insts.len() as u32, f.blocks.len() as u32);
    let (lbase, cbase, kbase, sbase, abase) = (f.vals.raw.len() as u32, f.cases.raw.len() as u32, f.consts.len() as u32, f.slots.len() as u32, f.alias.len() as u32);
    let val = |v: Value| if v.0 < np { args[v.0 as usize] } else { Value(v.0 - np + vbase) };
    let block = |b: Block| if b == Function::ENTRY { s.block } else { Block(b.0 - 1 + bbase) };
    let list = |l: dream_base::List<Value>| dream_base::List::new(l.start + lbase, l.len);
    let target = |t: Target| Target { block: block(t.block), args: list(t.args) };
    f.vals.raw.extend(g.vals.raw.iter().map(|v| val(*v)));
    f.cases.raw.extend(g.cases.raw.iter().map(|(k, t)| (*k, target(*t))));
    f.consts.raw.extend(g.consts.iter().cloned());
    f.slots.raw.extend(g.slots.iter().copied());
    if claims_hold && !g.alias.is_empty() {
        let domains = f.alias.iter().map(|a| a.domain + 1).max().unwrap_or(0);
        f.alias.raw.extend(g.alias.iter().map(|a| AliasClass {
            domain: a.domain + domains,
            class: a.class,
            depth: a.depth + s.depth,
            owned: a.owned,
            mapped: a.mapped,
            parent: if a.parent.is_some() { AliasId(a.parent.0 + abase) } else { a.parent },
        }));
    }
    f.values.raw.extend(g.values.raw[np as usize..].iter().map(|d| ValueData {
        ty: d.ty,
        def: match d.def {
            Def::Inst(i, k) => Def::Inst(InstId(i.0 + ibase), k),
            Def::Param(b, k) => Def::Param(block(b), k),
        },
    }));
    f.insts.raw.extend(g.insts.raw.iter().map(|node| {
        let mut op = node.op;
        visit_direct(&mut op, |v| *v = val(*v));
        match &mut op {
            Inst::Call(_, l) | Inst::Syscall(l) => *l = list(*l),
            Inst::Vconst(_, c) | Inst::Shuffle(_, _, c) => c.0 += kbase,
            Inst::SlotAddr(slot, _) => slot.0 += sbase,
            Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) => {
                m.flags &= kept;
                if !claims_hold {
                    m.alias = AliasId::NONE;
                } else if m.alias.is_some() {
                    m.alias.0 += abase;
                }
            }
            _ => {}
        }
        InstNode { op, first: if node.count == 0 { Value::NONE } else { val(node.first) }, count: node.count }
    }));
    f.spans.raw.extend_from_slice(&g.spans.raw);
    let callee = |c: Callee| match c {
        Callee::Indirect(v, s) => Callee::Indirect(val(v), s),
        c => c,
    };
    let leave = |f: &mut Function, l: dream_base::List<Value>, failed: bool| match after {
        After::Tail => if failed { Term::Fail(l) } else { Term::Ret(l) },
        After::Call(block) => Term::Jump(Target { block, args: l }),
        After::Invoke(ok, err) => {
            let t = if failed { err } else { ok };
            let all: Vec<Value> = f.vals[l].iter().chain(&f.vals[t.args]).copied().collect();
            Term::Jump(Target { block: t.block, args: f.vals.extend(all) })
        }
    };
    let mut made: Vec<BlockData> = Vec::with_capacity(g.blocks.len());
    for bd in g.blocks.iter() {
        let term = match bd.term {
            Term::Jump(t) => Term::Jump(target(t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond: val(cond), then: target(then), els: target(els), hint },
            Term::Switch { val: v, cases, default } => Term::Switch { val: val(v), cases: dream_base::List::new(cases.start + cbase, cases.len), default: target(default) },
            Term::Ret(l) => leave(f, list(l), false),
            Term::Fail(l) => leave(f, list(l), true),
            Term::Invoke { callee: c, args, ok, err } => Term::Invoke { callee: callee(c), args: list(args), ok: target(ok), err: target(err) },
            Term::TailCall(c, l) => match after {
                After::Tail => Term::TailCall(callee(c), list(l)),
                After::Invoke(ok, err) => {
                    let mut again = |t: Target| Target { block: t.block, args: f.vals.extend(f.vals[t.args].to_vec()) };
                    let (ok, err) = (again(ok), again(err));
                    Term::Invoke { callee: callee(c), args: list(l), ok, err }
                }
                After::Call(block) => {
                    let types: Vec<Type> = f.blocks[block].params.iter().map(|v| f.ty(*v)).collect();
                    let i = f.make_inst(Inst::Call(callee(c), list(l)), &types, bd.term_span);
                    let results: Vec<Value> = f.insts[i].results().collect();
                    let results = f.vals.extend(results);
                    made.push(BlockData { params: bd.params.iter().map(|v| val(*v)).collect(), insts: bd.insts.iter().map(|i| InstId(i.0 + ibase)).chain([i]).collect(), term: Term::Jump(Target { block, args: results }), term_span: bd.term_span, cold: bd.cold || cold });
                    continue;
                }
            },
            t => t,
        };
        made.push(BlockData {
            params: bd.params.iter().map(|v| val(*v)).collect(),
            insts: bd.insts.iter().map(|i| InstId(i.0 + ibase)).collect(),
            term,
            term_span: bd.term_span,
            cold: bd.cold || cold,
        });
    }
    let mut made = made.into_iter();
    let entry = made.next().unwrap();
    let bd = &mut f.blocks[s.block];
    bd.insts.extend(entry.insts);
    bd.term = entry.term;
    bd.term_span = entry.term_span;
    f.blocks.raw.extend(made);
}
