use crate::legal::Refusal;
use crate::shader::{Input, Interface, Shader, Stage};
use crate::text::{self, Helps, Tongue};
use crate::{KNOWN, Ready, tree};
use dream_base::{FxHashMap, Span};
use dream_ir::{Callee, CastOp, Def, FuncId, Function, Inst, InstId, Mem, Module, Param, Sig, SlotData, Term, Type, Value};
use dream_opt::edit::rename_all;
use dream_opt::ipo::inline::{self, Told};
use dream_opt::{Opts, optimize_with};

pub const OWN: &str = "gpu.own";
const LEAST_SAVED: usize = 24;
const LEAST: usize = 12;
const MOST_TAKEN: usize = 16;
const MOST_GIVEN: usize = 4;
const MOST_BYTES: u32 = 32;

pub fn is_own(m: &Module, op: &Inst) -> Option<FuncId> {
    match op {
        Inst::Call(Callee::Func(g), _) if m.decls[*g].name.starts_with(OWN) => Some(*g),
        _ => None,
    }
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
    for ty in all {
        let (one, n) = words(ty)?;
        out.extend(std::iter::repeat_n(one, n));
    }
    Some(out)
}

fn fits(sig: &Sig) -> bool {
    let (Some(taken), Some(given)) = (all_words(sig.params.iter().map(|p| p.ty)), all_words(sig.rets.iter().copied())) else { return false };
    let is_vector = matches!(given[..], [Type::F32 | Type::I32, ..]) && given.iter().all(|ty| *ty == given[0]);
    sig.errs.is_none() && taken.len() <= MOST_TAKEN && (given.len() == 1 || (2..=MOST_GIVEN).contains(&given.len()) && is_vector)
}

struct Lent {
    words: Vec<Type>,
    is_changed: bool,
}

fn lent(sig: &Sig) -> Option<Vec<Option<Lent>>> {
    let one = |p: &Param| match p.ty.is_ptr() {
        false => Some(None),
        true if (4..=MOST_BYTES).contains(&p.deref) && p.deref.is_multiple_of(4) && p.align_log2 >= 2 && (p.has(Param::READONLY) || p.has(Param::NOALIAS)) => {
            Some(Some(Lent { words: vec![Type::I32; p.deref as usize / 4], is_changed: !p.has(Param::READONLY) }))
        }
        true => None,
    };
    if sig.errs.is_some() { None } else { sig.params.iter().map(one).collect() }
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

fn call_by_value(f: &mut Function, g: FuncId, all: &[Option<Lent>], kept: &[bool], rets: &[Type]) {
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

fn only_calculates(m: &Module, f: &Function) -> bool {
    let is_free = |op: &Inst| match op {
        Inst::Call(Callee::Func(g), _) => m.decls[*g].attrs.pure_ && !["gpu.dfdx", "gpu.dfdy"].contains(&&m.decls[*g].name[..]) && f.sig.params.iter().all(|p| !p.ty.is_ptr()),
        Inst::SlotAddr(..) | Inst::GlobalAddr(..) => false,
        Inst::Assume(_) | Inst::Nop => true,
        op => op.is_pure(),
    };
    f.blocks.iter().all(|b| matches!(b.term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. } | Term::Ret(_)) && b.insts.iter().all(|i| is_free(&f.insts[*i].op)))
}

pub fn leave_apart(m: &mut Module, id: FuncId, told: Told, to: Tongue) -> Vec<(FuncId, Function)> {
    let (mut times, mut order) = (FxHashMap::default(), vec![]);
    reached(m, id, &mut times, &mut order);
    let mut kept: Vec<(FuncId, Function)> = vec![];
    for g in order {
        let copies = times.get(&g).copied().unwrap_or(0);
        if copies < 2 || g == id || told(m.decls[g].span, Span::NONE).is_none() || !is_only_called(m, g) {
            continue;
        }
        let Some(mut all) = lent(&m.decls[g].sig) else { continue };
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
        crate::simplified(&mut own);
        own.bodies[g].as_mut().unwrap().compact();
        let used = drop_unused(own.bodies[g].as_mut().unwrap());
        own.decls[g].sig = own.bodies[g].as_ref().unwrap().sig.clone();
        let f = own.bodies[g].as_ref().unwrap();
        let size = f.blocks.iter().map(|b| b.insts.iter().filter(|i| !f.insts[**i].op.is_const()).count()).sum::<usize>();
        if size < LEAST || size * (copies - 1) < LEAST_SAVED || !only_calculates(&own, f) {
            continue;
        }
        let Ok(ready) = crate::ready(&own, g, to == Tongue::Metal) else { continue };
        if !ready.troubles.is_empty() || !only_calculates(&ready.module, ready.function()) || written(&ready, to, "f").is_err() {
            continue;
        }
        let f = own.bodies[g].take().unwrap();
        for h in m.bodies.iter_mut().flatten() {
            call_by_value(h, g, &all, &used, &f.sig.rets);
        }
        let d = &mut m.decls[g];
        d.name = format!("{OWN}{}", kept.len());
        d.attrs.pure_ = true;
        d.sig = f.sig.clone();
        kept.push((g, f));
    }
    kept
}

fn is_told(m: &Module, f: &Function, v: Value) -> bool {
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
    f.operands(op, |v| all = all && is_told(m, f, v));
    all
}

pub fn write_out_what_is_told(m: &mut Module, id: FuncId, kept: &[(FuncId, Function)]) -> bool {
    let mut f = m.bodies[id].take().unwrap();
    let mut any = false;
    loop {
        let calls = |f: &Function| f.blocks.iter().flat_map(|b| b.insts.clone()).collect::<Vec<InstId>>();
        let found = calls(&f).into_iter().find_map(|i| {
            let g = is_own(m, &f.insts[i].op)?;
            let mut all = true;
            f.operands(&f.insts[i].op, |v| all = all && is_told(m, &f, v));
            all.then_some((i, g))
        });
        let Some((i, g)) = found else { break };
        inline::write_out_call(&mut f, i, &kept.iter().find(|k| k.0 == g).unwrap().1);
        any = true;
    }
    m.bodies[id] = Some(f);
    any
}

fn written(ready: &Ready, to: Tongue, name: &str) -> Result<(String, Helps), Refusal> {
    let f = ready.function();
    let face = Interface { stage: Stage::Own, group: 0, down: 0, inputs: (0..f.sig.params.len() as u32).map(Input::Own).collect(), outputs: vec![], given: 0, given_at: 0, count_at: None, trouble: None };
    let tree = tree::tree(f);
    if tree::depth(&tree.steps) > crate::DEEPEST_IN_BROWSERS / 2 {
        return Err(Refusal { message: "is too deep".into(), span: Span::NONE });
    }
    let s = Shader::new(&ready.module, f, &face, tree, &text::repeats, true, to == Tongue::Metal)?;
    text::print_own(&s, to, name)
}

pub fn all_written(own: &[(u32, Ready)], main: &Ready, to: Tongue) -> Result<(String, Helps), Refusal> {
    let mut wanted = vec![];
    let note = |r: &Ready, wanted: &mut Vec<u32>| {
        let f = r.function();
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Some(g) = is_own(&r.module, &f.insts[*i].op) {
                wanted.push(r.module.decls[g].name[OWN.len()..].parse().unwrap());
            }
        }
    };
    note(main, &mut wanted);
    for (k, r) in own.iter().rev() {
        if wanted.contains(k) {
            note(r, &mut wanted);
        }
    }
    let (mut out, mut helps) = (String::new(), Helps::default());
    for (k, r) in own.iter().filter(|(k, _)| wanted.contains(k)) {
        let (text, own) = written(r, to, &format!("f{k}"))?;
        out.push_str(&text);
        helps.join(own);
    }
    Ok((out, helps))
}
