mod common;

use dream_thir::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const LIST: &str = include_str!("../../../tests/promises/list");
const PROMISES: [&str; 9] = ["elsewhere", "empties", "never_loses", "keeps", "overlapping", "parallel", "moves", "sealed", "checked"];

fn differences(what: &str, found: &BTreeSet<String>, listed: &BTreeSet<String>) -> String {
    let show = |all: Vec<&String>, why: &str| all.iter().map(|x| format!("{why} {x}\n")).collect::<String>();
    let text = show(found.difference(listed).collect(), "not listed:") + &show(listed.difference(found).collect(), "listed, but not there:");
    if text.is_empty() { text } else { format!("{what}\n{text}") }
}

fn listed(kind: &str) -> BTreeSet<String> {
    let text = LIST;
    text.lines().filter_map(|l| l.strip_prefix(kind)?.strip_prefix(' ')).map(|l| l.split_once(" by ").map_or(l, |x| x.0).to_owned()).collect()
}

#[test]
fn every_promise_of_std_has_its_test() {
    let (p, sources, diags, asts) = common::compile_with_packages();
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sources, false)).collect::<String>());
    let mut wrong = String::new();
    let mut found: BTreeSet<String> = BTreeSet::new();
    for a in &asts {
        for item in &a.items.raw {
            for at in &a.attrs[item.attrs] {
                let kind = at.name.sym.as_str();
                if !PROMISES.contains(&kind) {
                    continue;
                }
                let def = p.defs.iter_enumerated().find(|(_, d)| d.span == item.name.span).unwrap().0;
                let named: Vec<&str> = a.expr_lists[at.args].iter().filter_map(|e| if let dream_ast::ExprKind::Str(s) = a.exprs[*e].kind { Some(s.as_str()) } else { None }).collect();
                found.insert(format!("{kind} {}{}", p.path(def), named.iter().map(|n| format!(" {n}")).collect::<String>()));
            }
        }
    }
    let all: BTreeSet<String> = PROMISES.iter().flat_map(|k| listed(k).into_iter().map(move |x| format!("{k} {x}"))).collect();
    wrong += &differences("attributes of std and the packages", &found, &all);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for line in LIST.lines() {
        let Some((what, by)) = line.split_once(" by ") else {
            wrong += &format!("nothing tests: {line}\n");
            continue;
        };
        let what = what.replace(", ", ",").replace("; ", ";");
        let name = what.split(' ').nth(1).unwrap().rsplit('.').nth((what.starts_with("hidden_type") || what.starts_with("address") || what.starts_with("open")) as usize).unwrap();
        for file in by.split(", ") {
            let text = std::fs::read_to_string(root.join(file)).unwrap_or_default();
            if !text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == name) {
                wrong += &format!("{file} does not use {name}: {line}\n");
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

fn each_expr(p: &Program, mut f: impl FnMut(DefId, &Body, ExprId)) {
    for (d, _) in p.defs.iter_enumerated() {
        if let Some(b) = p.body(d) {
            (0..b.exprs.len()).for_each(|e| f(d, b, ExprId(e as u32)));
        }
    }
}

fn operands<'b>(p: &Program, b: &'b Body, e: ExprId) -> Option<(Intrinsic, Vec<ExprId>)> {
    match b.exprs[e].kind {
        ExprKind::Intrinsic { op, args, .. } => Some((op, b.expr_lists[args].to_vec())),
        ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => Some((p.fns.get(&def)?.intrinsic?, b.args[args].iter().map(|a| a.value).collect())),
        _ => None,
    }
}

fn is_callback(sig: &FnSig, b: &Body, e: ExprId) -> bool {
    !matches!(b.exprs[e].kind, ExprKind::FnItem(..)) && holds_callback(sig, b, b.ty(e))
}
fn holds_callback(sig: &FnSig, b: &Body, t: Ty) -> bool {
    t.any(&mut |x| match x.kind() {
        TyKind::Fn(f) => f.kind.is_borrowed(),
        TyKind::Param(i, _) => sig.generics.params.get(i as usize).is_some_and(|g| matches!(g.kind, GenericKind::Implicit(t) if holds_callback(sig, b, t))),
        TyKind::Closure(_, c, _) => (c as usize) < b.closures.len() && b.closures[ClosureId(c)].captures.iter().any(|k| holds_callback(sig, b, b.locals[k.local].ty)),
        _ => false,
    })
}

#[test]
fn callbacks_that_outlive_a_call_are_announced() {
    let (p, ..) = common::compile_with_packages();
    let (mut silent, mut found) = (BTreeSet::new(), BTreeSet::new());
    each_expr(&p, |d, b, e| {
        let Some((Intrinsic::AddrOf | Intrinsic::FnAddr | Intrinsic::PtrStore, args)) = operands(&p, b, e) else { return };
        let sig = p.sig(d);
        if args.iter().any(|a| is_callback(sig, b, *a)) {
            found.insert(p.path(d));
            if sig.callbacks == Callbacks::IN_TURN && !sig.keeps && !p.defs[d].raw {
                silent.insert(p.path(d));
            }
        }
    });
    let wrong = differences("functions that hand on the address of a callback", &found, &listed("callback")) + &differences("of these, functions that do not say so", &silent, &BTreeSet::new());
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn what_is_said_to_come_from_nothing_is_listed() {
    let (p, ..) = common::compile_with_packages();
    let has_addresses = |d: DefId| p.body(d).is_some_and(|b| b.exprs.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_))));
    let by_hand = |d: DefId| p.is_trusted(d) || p.is_std(d) && has_addresses(d);
    let is_nothing = |o: &Origin| o.from == 0 || o.into < 31 && o.from == 1 << o.into;
    let found = p.fns.iter().filter(|(d, sig)| by_hand(**d) && sig.from.iter().any(is_nothing)).map(|(d, _)| p.path(*d)).collect();
    let wrong = differences("functions that say that something comes from nothing", &found, &listed("nothing"));
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn sealed_types_show_what_they_hold() {
    let (p, ..) = common::compile_with_packages();
    let mut hidden = BTreeSet::new();
    for (d, a) in p.adts.iter() {
        if !p.defs[*d].sealed {
            continue;
        }
        for (i, g) in a.generics.params.iter().enumerate() {
            let shown = a.variants.iter().flat_map(|v| &v.fields).any(|f| f.ty.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k as usize == i)));
            if !shown {
                hidden.insert(format!("{}.{}", p.path(*d), g.name));
            }
        }
    }
    let mut wrong = differences("type parameters in no field", &hidden, &listed("hidden_type"));
    let mut lent = BTreeSet::new();
    for (d, sig) in p.fns.iter() {
        let Some((of, args)) = sig.params.first().filter(|_| sig.has_self).and_then(|s| s.ty.erase_views().as_adt()) else { continue };
        let Some(a) = p.adts.get(&of).filter(|_| p.defs[of].sealed) else { continue };
        for (i, g) in a.generics.params.iter().enumerate().filter(|(i, _)| args.get(*i).is_some_and(|x| matches!(x.kind(), TyKind::Param(..)) && sig.ret.any(&mut |t| matches!(t.kind(), TyKind::View(y) if y == *x)))) {
            let holds = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k as usize == i));
            let passes = |t: Ty| t.as_adt().is_some_and(|(d, _)| p.lang.items.get(&dream_base::sym::PASSES_TYPE) == Some(&d));
            let mut fields = a.variants.iter().flat_map(|v| &v.fields).filter(|f| holds(f.ty)).peekable();
            if fields.peek().is_some() && fields.all(|f| passes(f.ty)) {
                lent.insert(format!("{} lends {}", p.path(*d), g.name));
            }
        }
    }
    wrong += &differences("methods that lend what only passes through the type", &lent, &BTreeSet::new());
    let (mut addresses, mut open) = (BTreeSet::new(), BTreeSet::new());
    each_expr(&p, |_, b, e| {
        let args = match b.exprs[e].kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if p.path(def).starts_with("gpu.places.") => b.args[args][..1].iter().map(|a| a.value).collect(),
            _ => match operands(&p, b, e) {
                Some((Intrinsic::IntToPtr, args)) => args,
                _ => return,
            },
        };
        let mut below = args.clone();
        while let Some(x) = below.pop() {
            if let ExprKind::Field(of, k) = b.exprs[x].kind
                && let Some((d, _)) = b.ty(of).erase_views().as_adt()
                && let Some(f) = p.adts.get(&d).and_then(|a| a.variants.first()?.fields.get(k as usize))
            {
                addresses.insert(format!("{}.{}", p.path(d), f.name));
                if p.defs[d].is_pub && !p.defs[d].sealed {
                    open.insert(format!("{}.{}", p.path(d), f.name));
                }
            }
            match b.exprs[x].kind {
                ExprKind::Field(y, _) | ExprKind::Unary(_, _, y) | ExprKind::Cast(y) | ExprKind::Coerce(_, y) => below.push(y),
                ExprKind::Binary(_, _, y, z) | ExprKind::Index(y, z) => below.extend([y, z]),
                ExprKind::Local(l) => {
                    for s in &b.stmts.raw {
                        if let StmtKind::Let { pat, init, .. } = s.kind
                            && matches!(b.pats[pat].kind, PatKind::Bind { local, .. } if local == l)
                            && init.is_some()
                            && init != x
                        {
                            below.push(init);
                        }
                    }
                }
                _ => {}
            }
        }
    });
    wrong += &differences("fields that hold an address as a number", &addresses, &listed("address"));
    wrong += &differences("addresses a program can write", &open, &listed("open"));
    assert!(wrong.is_empty(), "{wrong}");
}

fn modules_of_std(p: &Program) -> BTreeMap<String, &'static str> {
    let mut found: BTreeMap<String, &'static str> = BTreeMap::new();
    for (d, def) in p.defs.iter_enumerated() {
        let module = p.module_of(d);
        let path = p.path(module);
        if d == module || def.parent != module || !path.starts_with("std.") || !def.is_pub || def.name.as_str().contains('#') {
            continue;
        }
        let kind = if def.raw { "raw" } else if def.internal { "internal" } else { "open" };
        let known = found.entry(path).or_insert("internal");
        *known = if [*known, kind].contains(&"open") { "open" } else if [*known, kind].contains(&"raw") { "raw" } else { "internal" };
    }
    found
}

#[test]
fn a_module_becomes_public_on_purpose() {
    let (p, ..) = common::compile(&[]);
    let found: BTreeSet<String> = modules_of_std(&p).into_iter().map(|(module, kind)| format!("{kind} {module}")).collect();
    let listed: BTreeSet<String> = include_str!("../../../tests/promises/modules").lines().map(str::to_owned).collect();
    let wrong = differences("modules of std, by who may use them: everybody, trusted modules, std alone (tests/promises/modules)", &found, &listed);
    assert!(wrong.is_empty(), "{wrong}what a program does not need every day is a package below packages/, not a module of std");
}
