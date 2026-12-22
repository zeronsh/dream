mod abi;
mod call;
mod compare;
mod consts;
mod cx;
mod entry;
mod expr;
mod finish;
mod fx;
mod intrin;
mod iter;
mod layout;
mod machine;
mod pat;
mod scan;
mod ssa;
mod text;

pub use cx::Opts;
use cx::{Cx, InstKey, Part};
use dream_base::{Diag, FxHashMap, IndexVec, SourceMap};
use dream_ir::*;
use dream_thir::{Bodies, DefId, ExprKind, Program};
use entry::Compiled;

pub fn lower(p: &Program, sources: &SourceMap, opts: Opts) -> (Module, Vec<Diag>) {
    lower_with(p, p, sources, opts)
}

pub fn lower_with(p: &Program, bodies: &dyn Bodies, sources: &SourceMap, opts: Opts) -> (Module, Vec<Diag>) {
    let cx = Cx::new(p, bodies, sources, opts);
    let part = if opts.tests { Part::TestEntry } else { Part::Entry };
    if !opts.tests && p.main.is_none() {
        return (Module::default(), vec![Diag::error("E0904", dream_base::Span::NONE, "the program has no `main` function")]);
    }
    let def = if opts.tests { DefId::NONE } else { p.main.unwrap() };
    let (root, _) = cx.inst(InstKey { def, part, args: &[] });
    let bodies = run_queue(&cx);
    let mut diags = std::mem::take(&mut *cx.diags.lock().unwrap());
    diags.sort_by(|a, b| (a.span, a.code, &a.msg).cmp(&(b.span, b.code, &b.msg)));
    diags.dedup_by(|a, b| a.span == b.span && a.code == b.code && a.msg == b.msg);
    if diags.iter().any(|d| d.is_error()) {
        return (Module::default(), diags);
    }
    (assemble(&cx, bodies, root).0, diags)
}

pub fn check_constants(p: &Program, sources: &SourceMap) -> Vec<Diag> {
    let cx = Cx::new(p, p, sources, Opts::default());
    let is_generic = |d: DefId| p.fns.get(&d).is_some_and(|s| !s.generics.params.is_empty()) || p.impls.get(&p.defs[d].parent).is_some_and(|i| !i.generics.params.is_empty());
    let mut keys = vec![];
    for (d, def) in p.defs.iter_enumerated() {
        let Some(body) = p.body(d) else { continue };
        if def.span.is_none() || is_generic(d) || sources.file_of(def.span.lo).is_some_and(|f| sources.file(f).module.starts_with("std.")) {
            continue;
        }
        if let Some(t) = p.consts.get(&d) {
            keys.push((d, consts::WHOLE, *t, body.exprs[body.value.0].span));
        }
        keys.extend(body.exprs.iter().filter_map(|x| match x.kind {
            ExprKind::Comptime(v) => Some((d, v.0, x.ty, x.span)),
            _ => None,
        }));
    }
    for (d, part, ty, span) in keys {
        if let Err(why) = dream_base::crash::catch(|| consts::global_of(&cx, (d, &[], part), ty, span)) {
            cx.error("E0999", span, format!("internal compiler error while evaluating this constant: {why}"));
        }
    }
    let mut diags = std::mem::take(&mut *cx.diags.lock().unwrap());
    diags.sort_by(|a, b| (a.span, a.code, &a.msg).cmp(&(b.span, b.code, &b.msg)));
    diags.dedup_by(|a, b| a.span == b.span && a.code == b.code && a.msg == b.msg);
    diags
}

pub(crate) fn run_queue(cx: &Cx) -> Vec<(FuncId, Compiled)> {
    let done = cx.queue.run(Default::default, |(out, cache): &mut (Vec<(FuncId, Compiled)>, fx::Cache), id| {
        let key = cx.inst_of(id).key;
        match dream_base::crash::catch(|| entry::compile(cx, cache, key)) {
            Ok(c) => out.push((id, c)),
            Err(why) => {
                let span = cx.p.defs.get(key.def).map_or(dream_base::Span::NONE, |d| d.span);
                cx.error("E0999", span, format!("internal compiler error while lowering `{}`: {why}", cx.name_of(&key)));
            }
        }
    });
    done.into_iter().flat_map(|(out, _)| out).collect()
}

pub(crate) fn assemble(cx: &Cx, bodies: Vec<(FuncId, Compiled)>, root: FuncId) -> (Module, Vec<FuncId>) {
    let mut table: Vec<Option<Compiled>> = (0..cx.inst_count()).map(|_| None).collect();
    for (id, c) in bodies {
        table[id.0 as usize] = Some(c);
    }
    let globals = cx.global_snapshot();
    let needs = cx.stack_needs.lock().unwrap().clone();
    let (mut order, mut kept) = (vec![], vec![]);
    let mut func: Vec<FuncId> = vec![FuncId::NONE; table.len()];
    let mut global: Vec<GlobalId> = vec![GlobalId::NONE; globals.len()];
    let mut work = vec![Sym::Func(root)];
    while let Some(s) = work.pop() {
        let mut found = vec![];
        match s {
            Sym::Func(f) if func[f.0 as usize].is_none() => {
                func[f.0 as usize] = FuncId(order.len() as u32);
                order.push(f);
                let Some(c) = &table[f.0 as usize] else { continue };
                for b in c.f.blocks.iter() {
                    for i in &b.insts {
                        match c.f.insts[*i].op {
                            Inst::Call(Callee::Func(f), _) | Inst::FuncAddr(f) => found.push(Sym::Func(f)),
                            Inst::GlobalAddr(g, _) => found.push(Sym::Global(g)),
                            _ => {}
                        }
                    }
                    if let Term::Invoke { callee: Callee::Func(f), .. } | Term::TailCall(Callee::Func(f), _) = b.term {
                        found.push(Sym::Func(f));
                    }
                }
            }
            Sym::Global(g) if global[g.0 as usize].is_none() => {
                global[g.0 as usize] = GlobalId(kept.len() as u32);
                kept.push(g);
                found.extend(globals[g.0 as usize].relocs.iter().map(|r| r.1));
                found.extend(needs.iter().filter(|n| n.1 == g).map(|n| Sym::Func(n.0)));
            }
            _ => {}
        }
        work.extend(found.into_iter().rev());
    }

    let names = entry::assemble_names(cx, &order);
    let mut m = Module::default();
    let mut sigs: FxHashMap<Sig, SigId> = FxHashMap::default();
    let mut decls: IndexVec<FuncId, FuncDecl> = IndexVec::default();
    let mut out: IndexVec<FuncId, Option<Function>> = IndexVec::default();
    for (f, name) in order.iter().zip(names) {
        let inst = cx.inst_of(*f);
        let span = cx.p.defs.get(inst.key.def).map_or(dream_base::Span::NONE, |d| d.span);
        decls.push(FuncDecl { name, sig: inst.abi.sig.clone(), attrs: inst.abi.attrs, span });
        let Some(c) = table[f.0 as usize].take() else {
            out.push(None);
            continue;
        };
        let map: Vec<SigId> = c
            .sigs
            .iter()
            .map(|s| {
                *sigs.entry(s.clone()).or_insert_with(|| m.sigs.push(s.clone()))
            })
            .collect();
        let mut body = c.f;
        let callee = |c: &mut Callee| match c {
            Callee::Func(f) => *f = func[f.0 as usize],
            Callee::Indirect(_, s) => *s = map[s.0 as usize],
        };
        for i in body.insts.iter_mut() {
            match &mut i.op {
                Inst::Call(c, _) => callee(c),
                Inst::FuncAddr(f) => *f = func[f.0 as usize],
                Inst::GlobalAddr(g, _) => *g = global[g.0 as usize],
                _ => {}
            }
        }
        for b in body.blocks.iter_mut() {
            if let Term::Invoke { callee: c, .. } | Term::TailCall(c, _) = &mut b.term {
                callee(c);
            }
        }
        out.push(Some(body));
    }
    m.decls = decls;
    m.bodies = out;
    for (k, g) in kept.iter().enumerate() {
        let mut d = globals[g.0 as usize].clone();
        for r in &mut d.relocs {
            r.1 = match r.1 {
                Sym::Func(f) => Sym::Func(func[f.0 as usize]),
                Sym::Global(g) => Sym::Global(global[g.0 as usize]),
            };
        }
        d.name = match needs.iter().find(|n| n.1 == *g) {
            Some((f, _)) => format!("stack_need.{}", m.decls[func[f.0 as usize]].name),
            None => format!("data{k}"),
        };
        m.globals.push(d);
    }
    m.entry = Some(func[root.0 as usize]);
    (m, order)
}
