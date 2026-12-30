use crate::legal::{Refusal, TROUBLE, Trouble};
use crate::shader::{Access, Input, Interface, Reads, Shader, Stage};
use crate::text::{self, Helps, Tongue};
use crate::{KNOWN, Ready, tree};
use dream_base::{FxHashMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Callee, CastOp, Cc, Def, FuncId, Function, GlobalId, Inline, Inst, InstId, Mem, Module, Param, Sig, SlotData, Term, Type, Value};
use dream_opt::edit::rename_all;
use dream_opt::ipo::inline::{self, Told};
use dream_opt::summary::calculates;
use dream_opt::{Opts, optimize_with};

pub const OWN: &str = "gpu.own";
pub const DROPS: &str = ":d";
pub const GOES_ON: &str = ":e";
const LEAST_SAVED: usize = 24;
const LEAST: usize = 12;
const MOST_TAKEN: usize = 16;
const MOST_GIVEN: usize = 8;
const MOST_TROUBLES: usize = 8;
const TURNS: usize = 4;
const MOST_BYTES: u32 = 32;

pub fn is_own(m: &Module, op: &Inst) -> Option<FuncId> {
    match op {
        Inst::Call(Callee::Func(g), _) if m.decls[*g].name.starts_with(OWN) => Some(*g),
        _ => None,
    }
}

const READS: [&str; 5] = ["gpu.sample", "gpu.fetch", "gpu.compare", "gpu.depth", "gpu.gather"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound {
    Picture(u32),
    Shadow(u32),
    Numbers(u32),
    Buffer(u32),
    Given(u32),
}

pub fn number_of(name: &str) -> &str {
    name.trim_start_matches(OWN).trim_start_matches("own").split(':').next().unwrap()
}

pub fn bound_to(name: &str) -> impl Iterator<Item = Bound> {
    name.split(':').skip(1).filter(|part| ![&DROPS[1..], &GOES_ON[1..]].contains(part)).map(|part| {
        let k = part[1..].parse().unwrap();
        match &part[..1] {
            "p" => Bound::Picture(k),
            "s" => Bound::Shadow(k),
            "n" => Bound::Numbers(k),
            "b" => Bound::Buffer(k),
            _ => Bound::Given(k),
        }
    })
}

fn named(k: usize, all: &[Bound]) -> String {
    let mut name = format!("{OWN}{k}");
    for b in all {
        name += &match b {
            Bound::Picture(k) => format!(":p{k}"),
            Bound::Shadow(k) => format!(":s{k}"),
            Bound::Numbers(k) => format!(":n{k}"),
            Bound::Buffer(k) => format!(":b{k}"),
            Bound::Given(k) => format!(":g{k}"),
        };
    }
    name
}

type Binds = FxHashMap<(FuncId, usize), Option<Bound>>;

fn moved(b: Bound, by: i64) -> Option<Bound> {
    match b {
        Bound::Given(at) => Some(Bound::Given(u32::try_from(at as i64 + by).ok().filter(|at| at.is_multiple_of(4))?)),
        _ => (by == 0).then_some(b),
    }
}

fn binds(m: &Module, id: FuncId, inputs: &[Input], order: &[FuncId]) -> Binds {
    let mut all = Binds::default();
    for h in order.iter().rev() {
        let Some(f) = &m.bodies[*h] else { continue };
        for (g, args) in f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| if let Inst::Call(Callee::Func(g), args) = f.insts[*i].op { Some((g, args)) } else { None }) {
            for (k, v) in f.vals[args].iter().enumerate().filter(|(_, v)| f.ty(**v).is_ptr()) {
                let (mut p, mut by) = (*v, 0);
                while let Some(Inst::Addr { base, index: Value::NONE, disp, .. }) = f.def_inst(p) {
                    (p, by) = (base, by + disp as i64);
                }
                let root = match f.values[p].def {
                    Def::Param(Function::ENTRY, j) if *h == id => match inputs.get(j as usize) {
                        Some(Input::Picture { place }) => Some(Bound::Picture(*place)),
                        Some(Input::Shadow { place }) => Some(Bound::Shadow(*place)),
                        Some(Input::Numbers { place }) => Some(Bound::Numbers(*place)),
                        Some(Input::Buffer { place, .. }) => Some(Bound::Buffer(*place)),
                        Some(Input::Given) => Some(Bound::Given(0)),
                        _ => None,
                    },
                    Def::Param(Function::ENTRY, j) => all.get(&(*h, j as usize)).copied().flatten(),
                    _ => None,
                };
                let to = root.and_then(|b| moved(b, by));
                let known = all.entry((g, k)).or_insert(to);
                if *known != to {
                    *known = None;
                }
            }
        }
    }
    all
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Memory {
    Of(u32),
    Own,
    Any,
}

fn forget_what_is_written(m: &Module, id: FuncId, inputs: &[Input], order: &[FuncId], binds: &mut Binds) {
    let mut given: FxHashMap<(FuncId, usize), Vec<Memory>> = FxHashMap::default();
    let mut written = vec![];
    for h in order.iter().rev() {
        let Some(f) = &m.bodies[*h] else { continue };
        let memory = |given: &FxHashMap<(FuncId, usize), Vec<Memory>>, p: Value| -> Vec<Memory> {
            let one = |p: Value| match (f.def_inst(p), f.values[p].def) {
                (Some(Inst::SlotAddr(..) | Inst::GlobalAddr(..)), _) => vec![Memory::Own],
                (None, Def::Param(Function::ENTRY, j)) if *h == id => vec![match inputs.get(j as usize) {
                    Some(Input::Buffer { place, .. }) => Memory::Of(*place),
                    _ => Memory::Own,
                }],
                (None, Def::Param(Function::ENTRY, j)) => given.get(&(*h, j as usize)).cloned().unwrap_or(vec![Memory::Any]),
                _ => vec![Memory::Any],
            };
            roots(f, p).into_iter().flat_map(one).collect()
        };
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            match f.insts[*i].op {
                Inst::Load(..) | Inst::Valid(..) => {}
                Inst::Call(Callee::Func(g), args) if m.bodies[g].is_some() => {
                    for (k, v) in f.vals[args].iter().enumerate().filter(|(_, v)| f.ty(**v).is_ptr()) {
                        let from = memory(&given, *v);
                        let known = given.entry((g, k)).or_default();
                        from.into_iter().for_each(|x| if !known.contains(&x) { known.push(x) });
                    }
                }
                Inst::Call(Callee::Func(g), _) if READS.contains(&&m.decls[g].name[..]) || calculates(&m.decls[g].name) => {}
                Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MemSet(p, ..) | Inst::Store(_, p, ..) => written.extend(memory(&given, p)),
                op if op.has_effect() => f.operands(&op, |v| {
                    if f.ty(v).is_ptr() {
                        written.extend(memory(&given, v));
                    }
                }),
                _ => {}
            }
        }
    }
    let is_written = |place: u32| written.iter().any(|w| *w == Memory::Any || *w == Memory::Of(place));
    binds.values_mut().filter(|b| matches!(b, Some(Bound::Buffer(place)) if is_written(*place))).for_each(|b| *b = None);
}

fn words(ty: Type) -> Option<(Type, usize)> {
    match ty.scalar() {
        Type::I64 => Some((Type::I32, ty.lanes() as usize * 2)),
        one @ (Type::F32 | Type::I32 | Type::B1) => Some((one, ty.lanes() as usize)),
        _ => None,
    }
}

fn all_words(all: impl Iterator<Item = Type>) -> Option<Vec<Type>> {
    let mut out = vec![];
    for ty in all.filter(|ty| !ty.is_ptr()) {
        let (one, n) = words(ty)?;
        out.extend(std::iter::repeat_n(one, n));
    }
    Some(out)
}

fn fits(sig: &Sig) -> bool {
    let (Some(taken), Some(given)) = (all_words(sig.params.iter().map(|p| p.ty)), all_words(sig.rets.iter().copied())) else { return false };
    sig.errs.is_none() && taken.len() <= MOST_TAKEN && (1..=MOST_GIVEN).contains(&given.len())
}

struct Lent {
    words: Vec<Type>,
    is_changed: bool,
}

fn lent(sig: &Sig, bound: impl Fn(usize) -> bool) -> Option<Vec<Option<Lent>>> {
    let one = |(k, p): (usize, &Param)| match p.ty.is_ptr() {
        false => Some(None),
        true if (4..=MOST_BYTES).contains(&p.deref) && p.deref.is_multiple_of(4) && p.align_log2 >= 2 && (p.has(Param::READONLY) || p.has(Param::NOALIAS)) => {
            Some(Some(Lent { words: vec![Type::I32; p.deref as usize / 4], is_changed: !p.has(Param::READONLY) }))
        }
        true => bound(k).then_some(None),
    };
    if sig.errs.is_some() { None } else { sig.params.iter().enumerate().map(one).collect() }
}

fn by_value(mut f: Function, all: &[Option<Lent>]) -> Function {
    let entry = Function::ENTRY;
    let (old, taken) = (std::mem::take(&mut f.blocks[entry].params), std::mem::take(&mut f.sig.params));
    let mut now: Vec<Value> = f.values.ids().collect();
    let (mut first, mut places) = (vec![], vec![]);
    for ((v, p), lent) in old.into_iter().zip(taken).zip(all) {
        let Some(lent) = lent else {
            f.values[v].def = Def::Param(entry, f.blocks[entry].params.len() as u32);
            f.blocks[entry].params.push(v);
            f.sig.params.push(p);
            continue;
        };
        let slot = f.slots.push(SlotData { size: p.deref, align_log2: p.align_log2, lent: false });
        let i = f.make_inst(Inst::SlotAddr(slot, 0), &[p.ty], Span::NONE);
        first.push(i);
        let place = f.insts[i].first;
        now[v.0 as usize] = place;
        for (k, ty) in lent.words.iter().enumerate() {
            let word = f.add_param(entry, *ty);
            f.sig.params.push(Param::new(*ty));
            first.push(f.make_inst(Inst::Store(word, place, k as i32 * 4, Mem::natural(*ty)), &[], Span::NONE));
        }
        if lent.is_changed {
            places.extend(lent.words.iter().enumerate().map(|(k, ty)| (place, k as i32 * 4, *ty)));
        }
    }
    for node in f.insts.iter_mut() {
        if let Inst::Load(.., m) = &mut node.op {
            m.flags &= !Mem::INVARIANT;
        }
    }
    let blocks: Vec<_> = f.blocks.ids().collect();
    rename_all(&mut f, blocks.iter().copied(), &now);
    f.blocks[entry].insts.splice(0..0, first);
    for b in blocks {
        let Term::Ret(l) = f.blocks[b].term else { continue };
        let mut given = f.vals[l].to_vec();
        for (place, at, ty) in &places {
            let i = f.make_inst(Inst::Load(*ty, *place, *at, Mem::natural(*ty)), &[*ty], Span::NONE);
            f.blocks[b].insts.push(i);
            given.push(f.insts[i].first);
        }
        f.blocks[b].term = Term::Ret(f.vals.extend(given));
    }
    f.sig.rets.extend(places.iter().map(|p| p.2));
    f
}

fn floats_among(f: &Function, all: &mut [Option<Lent>], gives: usize) {
    let mut whole = vec![false; f.values.len()];
    for b in f.blocks.iter() {
        for i in &b.insts {
            let op = &f.insts[*i].op;
            if !matches!(op, Inst::Cast(CastOp::Bitcast, Type::F32, _)) {
                f.operands(op, |v| whole[v.0 as usize] = true);
            }
        }
        f.term_operands(&b.term, |v| whole[v.0 as usize] = true);
    }
    let rets: Vec<&[Value]> = f.blocks.iter().filter_map(|b| if let Term::Ret(l) = b.term { Some(&f.vals[l]) } else { None }).collect();
    let is_float = |v: Value| match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Bitcast, _, x)) => f.ty(x) == Type::F32,
        Some(Inst::Iconst(_, 0)) => true,
        _ => false,
    };
    let (mut at, mut out) = (0, gives);
    for lent in all {
        let Some(lent) = lent else {
            at += 1;
            continue;
        };
        for ty in &mut lent.words {
            let taken = f.blocks[Function::ENTRY].params[at];
            at += 1;
            let given = lent.is_changed.then(|| rets.iter().all(|all| is_float(all[out])));
            out += lent.is_changed as usize;
            if given.unwrap_or(!whole[taken.0 as usize]) {
                *ty = Type::F32;
            }
        }
    }
}

fn drop_unused(f: &mut Function) -> Vec<bool> {
    let mut used = vec![false; f.values.len()];
    for b in f.blocks.iter() {
        b.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| used[v.0 as usize] = true));
        f.term_operands(&b.term, |v| used[v.0 as usize] = true);
    }
    let old = std::mem::take(&mut f.blocks[Function::ENTRY].params);
    let kept: Vec<bool> = old.iter().map(|v| used[v.0 as usize]).collect();
    let mut k = 0;
    f.sig.params.retain(|_| {
        k += 1;
        kept[k - 1]
    });
    for v in old.into_iter().zip(&kept).filter(|x| *x.1).map(|x| x.0) {
        f.values[v].def = Def::Param(Function::ENTRY, f.blocks[Function::ENTRY].params.len() as u32);
        f.blocks[Function::ENTRY].params.push(v);
    }
    kept
}

fn also_tells(f: &mut Function) {
    let none = f.make_inst(Inst::Iconst(Type::I32, 0), &[Type::I32], Span::NONE);
    f.blocks[Function::ENTRY].insts.insert(0, none);
    let none = f.insts[none].first;
    for b in f.blocks.ids().collect::<Vec<_>>() {
        if let Term::Ret(l) = f.blocks[b].term {
            let given: Vec<Value> = f.vals[l].iter().copied().chain([none]).collect();
            f.blocks[b].term = Term::Ret(f.vals.extend(given));
        }
    }
    f.sig.rets.push(Type::I32);
}

pub fn give_troubles_back(m: &mut Module) -> Result<(), Refusal> {
    let mut f = m.bodies[FuncId(0)].take().unwrap();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let told = f.blocks[b].insts.iter().position(|i| matches!(f.insts[*i].op, Inst::Call(Callee::Func(g), _) if m.decls[g].name == TROUBLE));
        let Some(at) = told else { continue };
        let i = f.blocks[b].insts.remove(at);
        let (Inst::Call(_, args), Term::Ret(l)) = (f.insts[i].op, f.blocks[b].term) else { return Err(Refusal { message: "goes on after a trouble".into(), span: f.spans[i] }) };
        let mut given = f.vals[l].to_vec();
        *given.last_mut().unwrap() = f.vals[args][0];
        f.blocks[b].term = Term::Ret(f.vals.extend(given));
    }
    m.bodies[FuncId(0)] = Some(f);
    Ok(())
}

fn call_by_value(f: &mut Function, g: FuncId, all: &[Option<Lent>], kept: &[bool], rets: &[Type], troubles: &[Trouble]) {
    let mut now: Vec<Value> = f.values.ids().collect();
    for b in f.blocks.ids() {
        if !f.blocks[b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(Callee::Func(x), _) if x == g)) {
            continue;
        }
        let mut insts = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            let (node, span) = (f.insts[i], f.spans[i]);
            let Inst::Call(Callee::Func(x), args) = node.op else {
                insts.push(i);
                continue;
            };
            if x != g {
                insts.push(i);
                continue;
            }
            let (mut at, mut given, mut places) = (0, vec![], vec![]);
            for (v, lent) in f.vals[args].to_vec().into_iter().zip(all) {
                let Some(lent) = lent else {
                    given.extend(kept[at].then_some(v));
                    at += 1;
                    continue;
                };
                for (k, ty) in lent.words.iter().enumerate() {
                    if kept[at] {
                        let i = f.make_inst(Inst::Load(*ty, v, k as i32 * 4, Mem::natural(*ty)), &[*ty], span);
                        insts.push(i);
                        given.push(f.insts[i].first);
                    }
                    at += 1;
                    if lent.is_changed {
                        places.push((v, k as i32 * 4, *ty));
                    }
                }
            }
            let given = f.vals.extend(given);
            let call = f.make_inst(Inst::Call(Callee::Func(g), given), rets, span);
            insts.push(call);
            let first = f.insts[call].first.0;
            for (k, v) in node.results().enumerate() {
                now[v.0 as usize] = Value(first + k as u32);
            }
            let told = Value(first + rets.len() as u32 - 1);
            let is_one = troubles.len() == 1;
            for (k, t) in troubles.iter().enumerate() {
                let one = f.make_inst(Inst::Iconst(Type::I32, if is_one { 0 } else { k as i64 + 1 }), &[Type::I32], t.span);
                let fine = f.make_inst(Inst::Cmp(if is_one { Cc::Eq } else { Cc::Ne }, told, f.insts[one].first), &[Type::B1], t.span);
                let check = f.make_inst(Inst::Check(f.insts[fine].first, t.code), &[], t.span);
                insts.extend([one, fine, check]);
            }
            for (k, (place, at, ty)) in places.into_iter().enumerate() {
                insts.push(f.make_inst(Inst::Store(Value(first + node.count + k as u32), place, at, Mem::natural(ty)), &[], span));
            }
        }
        f.blocks[b].insts = insts;
    }
    now.extend((now.len()..f.values.len()).map(|k| Value(k as u32)));
    let blocks: Vec<_> = f.blocks.ids().collect();
    rename_all(f, blocks, &now);
}

fn is_only_called(m: &Module, g: FuncId) -> bool {
    m.bodies.iter().flatten().flat_map(|f| f.blocks.iter()).all(|b| !matches!(b.term, Term::Invoke { callee: Callee::Func(x), .. } | Term::TailCall(Callee::Func(x), _) if x == g))
}

fn callees(f: &Function, note: &mut dyn FnMut(FuncId)) {
    for b in f.blocks.iter() {
        for i in &b.insts {
            if let Inst::Call(Callee::Func(g), _) = f.insts[*i].op {
                note(g);
            }
        }
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term {
            note(g);
        }
    }
}

fn reached(m: &Module, id: FuncId, times: &mut FxHashMap<FuncId, usize>, order: &mut Vec<FuncId>) {
    let Some(f) = &m.bodies[id] else { return };
    let mut all = vec![];
    callees(f, &mut |g| all.push(g));
    for g in all {
        let is_new = !times.contains_key(&g);
        *times.entry(g).or_default() += 1;
        if is_new {
            reached(m, g, times, order);
        }
    }
    order.push(id);
}

fn alone(m: &Module, g: FuncId, f: Function) -> Module {
    let mut out = Module { narrow: m.narrow, globals: m.globals.clone(), decls: m.decls.clone(), sigs: m.sigs.clone(), ..Module::default() };
    out.bodies = dream_base::IndexVec::from_raw(m.bodies.iter().map(|_| None).collect());
    out.bodies[g] = Some(f);
    out
}

fn asks_what_is_known(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| match f.insts[*i].op {
        Inst::Call(Callee::Func(g), args) if m.decls[g].name == KNOWN => !f.vals[args].iter().all(|v| f.def_inst(*v).is_some_and(|op| op.is_const())),
        _ => false,
    })
}

fn roots(f: &Function, p: Value) -> Vec<Value> {
    let (mut seen, mut next, mut roots) = (vec![], vec![p], vec![]);
    while let Some(p) = next.pop() {
        if seen.contains(&p) {
            continue;
        }
        seen.push(p);
        match (f.def_inst(p), f.values[p].def) {
            (Some(Inst::Addr { base, .. }), _) => next.push(base),
            (Some(Inst::Select(_, a, b)), _) => next.extend([a, b]),
            (None, Def::Param(b, k)) if b != Function::ENTRY => {
                f.blocks.ids().for_each(|from| f.successors(from, |t| next.extend((t.block == b).then(|| f.vals[t.args][k as usize]))));
            }
            _ => roots.push(p),
        }
    }
    roots
}

fn may_stand_apart(m: &Module, f: &Function) -> bool {
    let is_slot = |p: Value| matches!(f.def_inst(p), Some(Inst::SlotAddr(..)));
    let is_local = |p: Value| roots(f, p).into_iter().all(is_slot);
    let is_taken = |p: Value| roots(f, p).into_iter().all(|p| is_slot(p) || matches!(f.def_inst(p), Some(Inst::GlobalAddr(..))) || matches!(f.values[p].def, Def::Param(Function::ENTRY, _)));
    let is_told = |g: GlobalId| !m.globals[g].writable && m.globals[g].relocs.is_empty();
    let is_free = |op: &Inst| match op {
        Inst::Call(Callee::Func(g), _) => {
            let d = &m.decls[*g];
            calculates(&d.name) || READS.contains(&&d.name[..]) || d.name.starts_with(OWN) || d.attrs.pure_ && !["gpu.dfdx", "gpu.dfdy"].contains(&&d.name[..]) && f.sig.params.iter().all(|p| !p.ty.is_ptr())
        }
        Inst::Load(_, p, ..) => is_taken(*p),
        Inst::Store(v, p, ..) => is_local(*p) && !f.ty(*v).is_ptr(),
        Inst::GlobalAddr(g, _) => is_told(*g),
        Inst::MemSet(p, ..) => is_local(*p),
        Inst::MemCopy(p, from, ..) | Inst::MemMove(p, from, ..) => is_local(*p) && is_taken(*from),
        Inst::Assume(_) | Inst::Nop => true,
        op => op.is_pure() || op.may_trap(),
    };
    f.blocks.iter().all(|b| !matches!(b.term, Term::None | Term::Fail(_) | Term::Invoke { .. } | Term::TailCall(..)) && b.insts.iter().all(|i| is_free(&f.insts[*i].op)))
}

fn size_of(f: &Function) -> usize {
    let loops = Loops::compute(f, &Cfg::compute(f));
    let size = |b: Block| f.blocks[b].insts.iter().filter(|i| !f.insts[**i].op.is_const()).count() * if loops.of[b].is_some() { TURNS } else { 1 };
    f.blocks.ids().map(size).sum()
}

pub fn leave_apart(m: &mut Module, id: FuncId, inputs: &[Input], told: Told, to: Tongue, tells: bool) -> Vec<(FuncId, Function, usize)> {
    let (mut times, mut order) = (FxHashMap::default(), vec![]);
    reached(m, id, &mut times, &mut order);
    let mut binds = binds(m, id, inputs, &order);
    forget_what_is_written(m, id, inputs, &order, &mut binds);
    let mut kept: Vec<(FuncId, Function, usize)> = vec![];
    for g in order {
        let copies = times.get(&g).copied().unwrap_or(0);
        let insists = m.decls[g].attrs.inline == Inline::Never;
        if copies < 2 && !insists || g == id || told(m.decls[g].span, Span::NONE).is_none() || !is_only_called(m, g) {
            continue;
        }
        let bound = |k: usize| binds.get(&(g, k)).copied().flatten();
        let Some(mut all) = lent(&m.decls[g].sig, |k| bound(k).is_some()) else { continue };
        let of_params: Vec<Option<Bound>> = all.iter().enumerate().flat_map(|(k, lent)| lent.as_ref().map_or_else(|| vec![m.decls[g].sig.params[k].ty.is_ptr().then(|| bound(k).unwrap())], |lent| vec![None; lent.words.len()])).collect();
        let Ok(f) = inline::joined_but(m, g, told, &|h| kept.iter().any(|k| k.0 == h)) else { continue };
        let tidy = |f: Function| {
            let mut own = alone(m, g, f);
            own.decls[g].sig = own.bodies[g].as_ref().unwrap().sig.clone();
            optimize_with(&mut own, &Opts::default(), crate::BEFORE);
            own
        };
        if all.iter().any(|x| x.is_some()) {
            let first = tidy(by_value(f.clone(), &all));
            floats_among(first.bodies[g].as_ref().unwrap(), &mut all, f.sig.rets.len());
        }
        let mut own = tidy(by_value(f, &all));
        if !fits(&own.decls[g].sig) {
            continue;
        }
        if asks_what_is_known(&own, own.bodies[g].as_ref().unwrap()) {
            continue;
        }
        if to == Tongue::Metal { crate::simplified_for_metal(&mut own) } else { crate::simplified(&mut own) }
        own.bodies[g].as_mut().unwrap().compact();
        let used = drop_unused(own.bodies[g].as_mut().unwrap());
        own.decls[g].sig = own.bodies[g].as_ref().unwrap().sig.clone();
        let f = own.bodies[g].as_ref().unwrap();
        if !may_stand_apart(&own, f) {
            continue;
        }
        let size = size_of(f);
        let Ok(mut ready) = crate::ready(&own, g, &crate::Target::Text(to)) else { continue };
        let size = size.max(size_of(ready.function()));
        if !insists && (size < LEAST || size * (copies - 1) < LEAST_SAVED) {
            continue;
        }
        let mut troubles = std::mem::take(&mut ready.troubles);
        if !tells {
            troubles.truncate(1);
        }
        if troubles.len() > MOST_TROUBLES {
            continue;
        }
        let of_params: Vec<Bound> = of_params.iter().zip(&used).filter_map(|(b, is_used)| b.filter(|_| *is_used)).collect();
        let name = named(kept.len(), &of_params);
        if !troubles.is_empty() {
            also_tells(own.bodies[g].as_mut().unwrap());
            own.decls[g].sig = own.bodies[g].as_ref().unwrap().sig.clone();
            own.decls[g].name = name.clone();
            match crate::ready(&own, g, &crate::Target::Text(to)) {
                Ok(now) if fits(&own.decls[g].sig) => ready = now,
                _ => continue,
            }
        }
        if !may_stand_apart(&ready.module, ready.function()) || !written(&ready, &name, to, &numbers_of(&ready.own), inputs, &vec![]).is_ok_and(|w| !w.2) {
            continue;
        }
        let f = own.bodies[g].take().unwrap();
        for h in m.bodies.iter_mut().flatten() {
            call_by_value(h, g, &all, &used, &f.sig.rets, &troubles);
        }
        let d = &mut m.decls[g];
        d.name = name;
        d.attrs.pure_ = true;
        d.sig = f.sig.clone();
        kept.push((g, f, troubles.len()));
    }
    kept
}

fn is_told(m: &Module, f: &Function, v: Value, known: &mut FxHashMap<Value, bool>) -> bool {
    if let Some(is_told) = known.get(&v) {
        return *is_told;
    }
    let is_told = made_of_told(m, f, v, known);
    known.insert(v, is_told);
    is_told
}

fn made_of_told(m: &Module, f: &Function, v: Value, known: &mut FxHashMap<Value, bool>) -> bool {
    let Def::Inst(i, _) = f.values[v].def else { return false };
    let op = &f.insts[i].op;
    if let Inst::Load(_, mut p, ..) = *op {
        while let Some(Inst::Addr { base, index, .. }) = f.def_inst(p) {
            if index.is_some() {
                return false;
            }
            p = base;
        }
        return matches!(f.values[p].def, Def::Param(Function::ENTRY, k) if f.sig.params[k as usize].deref > 0);
    }
    if !op.is_pure() && is_own(m, op).is_none() {
        return false;
    }
    let mut all = true;
    f.operands(op, |v| all = all && is_told(m, f, v, known));
    all
}

fn is_asked_at_once(m: &Module, f: &Function, call: InstId, troubles: usize) -> bool {
    if troubles == 0 {
        return true;
    }
    let told = f.insts[call].results().last();
    let is_its = |c: Value| matches!(f.def_inst(c), Some(Inst::Cmp(_, a, b)) if [Some(a), Some(b)].contains(&told));
    let b = f.blocks.iter().find(|b| b.insts.contains(&call)).unwrap();
    let after = b.insts.iter().skip_while(|i| **i != call).skip(1).map(|i| f.insts[*i].op).filter(|op| op.has_effect() && !matches!(*op, Inst::Call(Callee::Func(g), _) if m.decls[g].attrs.pure_));
    after.take(troubles).filter(|op| matches!(*op, Inst::Check(c, _) if is_its(c))).count() == troubles
}

pub fn write_out_what_is_told(m: &mut Module, id: FuncId, kept: &[(FuncId, Function, usize)]) -> bool {
    let mut f = m.bodies[id].take().unwrap();
    let mut any = false;
    loop {
        let calls = |f: &Function| f.blocks.iter().flat_map(|b| b.insts.clone()).collect::<Vec<InstId>>();
        let mut known = FxHashMap::default();
        let found = calls(&f).into_iter().find_map(|i| {
            let g = is_own(m, &f.insts[i].op)?;
            let mut all = is_asked_at_once(m, &f, i, kept.iter().find(|k| k.0 == g).unwrap().2);
            f.operands(&f.insts[i].op, |v| all = all && is_told(m, &f, v, &mut known));
            all.then_some((i, g))
        });
        let Some((i, g)) = found else { break };
        inline::write_out_call(&mut f, i, &kept.iter().find(|k| k.0 == g).unwrap().1);
        any = true;
    }
    m.bodies[id] = Some(f);
    any
}

pub type Numbers = FxHashMap<u32, (Vec<bool>, bool)>;

pub fn only_numbers(f: &Function) -> Vec<bool> {
    let mut all: FxHashMap<Value, bool> = f.blocks[Function::ENTRY].params.iter().filter(|v| f.ty(**v) == Type::I32).map(|v| (*v, true)).collect();
    let mut asked = FxHashMap::default();
    for b in f.blocks.iter() {
        for i in &b.insts {
            let op = &f.insts[*i].op;
            let is_number = matches!(op, Inst::Cast(CastOp::Bitcast, Type::F32, _));
            f.operands(op, |v| {
                asked.insert(v, ());
                all.entry(v).and_modify(|x| *x &= is_number);
            });
        }
        f.term_operands(&b.term, |v| {
            all.remove(&v);
        });
    }
    f.blocks[Function::ENTRY].params.iter().filter(|v| !f.ty(**v).is_ptr()).map(|v| asked.contains_key(v) && all.get(v) == Some(&true)).collect()
}

fn numbers_of(own: &[(u32, Ready)]) -> Numbers {
    own.iter().map(|(k, r)| (*k, (only_numbers(r.function()), false))).collect()
}

fn face_of(ready: &Ready, name: &str, all: &[Input]) -> Interface {
    let f = ready.function();
    let (mut bound, mut k) = (bound_to(name), 0);
    let inputs = f.sig.params.iter().map(|p| {
        if p.ty.is_ptr() {
            return match bound.next().expect("each address is bound") {
                Bound::Picture(place) => Input::Picture { place },
                Bound::Shadow(place) => Input::Shadow { place },
                Bound::Numbers(place) => Input::Numbers { place },
                Bound::Buffer(place) => Input::Buffer { place, access: Access::Reads, size: all.iter().find_map(|i| if let Input::Buffer { place: own, size, .. } = i { (*own == place).then_some(*size) } else { None }).unwrap_or(0) },
                Bound::Given(at) => Input::Lent(at),
            };
        }
        k += 1;
        Input::Own(k - 1)
    }).collect();
    Interface { stage: Stage::Own, group: 0, down: 0, inputs, outputs: vec![], given: 0, given_at: 0, count_at: None, trouble: None }
}

fn written(ready: &Ready, name: &str, to: Tongue, numbers: &Numbers, inputs: &[Input], reads: &Reads) -> Result<(String, Helps, bool), Refusal> {
    let f = ready.function();
    let face = face_of(ready, name, inputs);
    let tree = tree::tree(f, to.jumps());
    if tree::depth(&tree.steps) > crate::DEEPEST_IN_BROWSERS / 2 {
        return Err(Refusal { message: "is too deep".into(), span: Span::NONE });
    }
    let mut s = Shader::new(&ready.module, f, &face, tree, &text::repeats, true, to == Tongue::Metal, reads)?;
    s.is_exact = ready.is_exact;
    text::print_own(&s, to, name, numbers)
}

fn wanted<'a>(own: &'a [(u32, Ready)], main: &Ready) -> Vec<&'a Ready> {
    let mut wanted = vec![];
    let note = |r: &Ready, wanted: &mut Vec<u32>| {
        let f = r.function();
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Some(g) = is_own(&r.module, &f.insts[*i].op) {
                wanted.push(number_of(&r.module.decls[g].name).parse().unwrap());
            }
        }
    };
    note(main, &mut wanted);
    for (k, r) in own.iter().rev() {
        if wanted.contains(k) {
            note(r, &mut wanted);
        }
    }
    own.iter().filter(|(k, _)| wanted.contains(k)).map(|(_, r)| r).collect()
}

pub fn reads(own: &[(u32, Ready)], main: &Ready, to: Tongue, inputs: &[Input]) -> Result<Reads, Refusal> {
    let mut all: Reads = vec![];
    for r in wanted(own, main) {
        let name = &r.module.decls[FuncId(0)].name;
        if !bound_to(name).any(|b| matches!(b, Bound::Buffer(_))) {
            continue;
        }
        let face = face_of(r, name, inputs);
        let s = Shader::new(&r.module, r.function(), &face, tree::tree(r.function(), to.jumps()), &text::repeats, true, to == Tongue::Metal, &vec![])?;
        for (place, more) in s.reads {
            match all.iter_mut().find(|x| x.0 == place) {
                Some(x) => x.1.extend(more),
                None => all.push((place, more)),
            }
        }
    }
    Ok(all)
}

pub fn all_written(own: &[(u32, Ready)], main: &Ready, to: Tongue, inputs: &[Input], reads: &Reads) -> Result<(String, Helps, Numbers), Refusal> {
    let mut numbers = numbers_of(own);
    let (mut out, mut helps) = (String::new(), Helps::default());
    for r in wanted(own, main) {
        let name = &r.module.decls[FuncId(0)].name;
        let (text, own, asks_never) = written(r, name, to, &numbers, inputs, reads)?;
        numbers.get_mut(&number_of(name).parse().unwrap()).unwrap().1 = asks_never;
        out.push_str(&text);
        helps.join(own);
    }
    Ok((out, helps, numbers))
}
