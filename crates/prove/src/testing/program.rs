use crate::ledger::Ledger;
use crate::shared::Shared;
use crate::{Options, prove_all};
use dream_base::{Diag, SourceMap};
use dream_thir::*;
use std::fmt::Write;
use std::path::{Path, PathBuf};

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn load(name: &str, text: &str, all: bool) -> (Program, SourceMap, Vec<Diag>) {
    let mut sm = SourceMap::default();
    let mut std: Vec<PathBuf> = std::fs::read_dir(root().join("std")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    std.sort();
    let mut ids = vec![sm.add(name, "main", text)];
    for p in std {
        let module = format!("std.{}", p.file_stem().unwrap().to_str().unwrap());
        let text = std::fs::read_to_string(&p).unwrap();
        ids.push(sm.add(&p, module, text));
    }
    let mut diags = vec![];
    let mut asts: Vec<_> = ids
        .iter()
        .map(|id| {
            let (a, d) = dream_parse::parse_file(*id, sm.file(*id));
            diags.extend(d);
            a
        })
        .collect();
    let expanded = dream_expand::expand_with(&mut asts, &sm, dream_expand::Options::default());
    diags.extend(expanded.diags);
    let (p, d) = dream_sema::check(&asts, &sm, dream_sema::Options { check_all: all, hashes: true, ..Default::default() });
    diags.extend(d);
    diags.retain(|d| d.is_error());
    (p, sm, diags)
}

const NAMES: [(u8, &str); 6] =
    [(fact::IN_BOUNDS, "bounds"), (fact::NO_OVERFLOW, "overflow"), (fact::NONZERO, "zero"), (fact::SHIFT_OK, "shift"), (fact::HOLDS, "assert"), (fact::CAST_EXACT, "cast")];

fn checks(b: &Body, e: &Expr) -> u8 {
    let int = |x: ExprId| if let TyKind::Int(i) = b.ty(x).kind() { Some(i) } else { None };
    let op = |op: BinOp, ov: Overflow, x: ExprId| match (op, int(x)) {
        (_, None) => 0,
        (BinOp::Add | BinOp::Sub | BinOp::Mul, _) if ov == Overflow::Trap => fact::NO_OVERFLOW,
        (BinOp::Div | BinOp::Rem, Some(i)) => fact::NONZERO | if i.signed() { fact::NO_OVERFLOW } else { 0 },
        (BinOp::Shl | BinOp::Shr, _) if ov != Overflow::Wrap => fact::SHIFT_OK,
        _ => 0,
    };
    match e.kind {
        ExprKind::Index(..) | ExprKind::Slice { .. } => fact::IN_BOUNDS,
        ExprKind::Binary(o, ov, x, _) => op(o, ov, x),
        ExprKind::AssignOp { op: o, ov, place, .. } => op(o, ov, place),
        ExprKind::Unary(UnOp::Neg, Overflow::Trap, x) if int(x).is_some() => fact::NO_OVERFLOW,
        _ => 0,
    }
}

fn code_exprs(b: &Body) -> Vec<ExprId> {
    let mut out = vec![];
    let mut stack = vec![b.value.0];
    while let Some(e) = stack.pop() {
        if e.is_none() || b.has_fact(e, fact::UNREACHABLE) {
            continue;
        }
        out.push(e);
        crate::visit::children(b, e, &mut |c| stack.push(c));
        let spec: Vec<ExprId> = match b.exprs[e].kind {
            ExprKind::While { invariants, decreases, .. } => b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).copied().collect(),
            ExprKind::For { invariants, .. } => b.expr_lists[invariants].to_vec(),
            ExprKind::Block { stmts, .. } => b.stmts[stmts]
                .iter()
                .flat_map(|s| match s.kind {
                    StmtKind::Assert { cond, by } => {
                        if !b.has_fact(cond, fact::HOLDS) {
                            out.push(cond);
                        }
                        vec![cond, by]
                    }
                    StmtKind::Assume(c) => vec![c],
                    _ => vec![],
                })
                .collect(),
            _ => vec![],
        };
        stack.retain(|s| !spec.contains(s));
    }
    out
}

pub fn describe(p: &Program, sm: &SourceMap, diags: &[Diag], assumptions: &[Assumption]) -> String {
    let line = |s: dream_base::Span| sm.loc(s.lo).map_or((0, 0), |l| (l.line, l.col));
    let mut out: Vec<((u32, u32), String)> = diags.iter().map(|d| (line(d.span), format!("{} {}", d.code, d.msg))).collect();
    out.extend(assumptions.iter().map(|a| (line(a.span), "assumed".to_string())));
    let sh = Shared::new(p);
    for (d, b) in p.bodies.iter_enumerated() {
        let Some(b) = b else { continue };
        if sh.is_std(d) {
            continue;
        }
        if let Some(l) = p.laws.get(&d) {
            let shapes: Vec<String> = l.shapes.iter().map(|s| format!("{s:?}").split('(').next().unwrap().to_string()).collect();
            out.push((line(p.defs[d].span), format!("law {} {}", if l.proven { "proven" } else { "open" }, shapes.join(" ")).trim_end().to_string()));
            continue;
        }
        if p.fns.get(&d).is_some_and(|s| s.flavor != FnFlavor::Normal) {
            continue;
        }
        for e in code_exprs(b) {
            let mut left = checks(b, &b.exprs[e]) & !b.facts.get(e.0 as usize).copied().unwrap_or(0);
            if b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { cond, .. } if cond == e)) && !b.has_fact(e, fact::HOLDS) {
                left |= fact::HOLDS;
            }
            for (bit, name) in NAMES {
                if left & bit != 0 {
                    out.push((line(b.exprs[e].span), format!("open {name}")));
                }
            }
        }
    }
    out.sort();
    out.dedup();
    let mut s = String::new();
    for ((l, _), t) in out {
        let _ = writeln!(s, "{l}: {t}");
    }
    s
}

pub fn run(name: &str, text: &str) -> (String, String) {
    let (mut p, sm, diags) = load(name, text, false);
    let rendered = |d: &[Diag]| d.iter().map(|d| d.render(&sm, false)).collect::<String>();
    assert!(diags.is_empty(), "{}", rendered(&diags));
    let (mut diags, mut assumptions, _) = prove_all(&mut p, Options { check_proofs: true, optimize: true }, None);
    let user = |s: dream_base::Span| sm.loc(s.lo).is_some_and(|l| l.file.module == "main");
    diags.retain(|d| user(d.span));
    assumptions.retain(|a| user(a.span));
    (describe(&p, &sm, &diags, &assumptions), rendered(&diags))
}

#[test]
fn programs() {
    let dir = root().join("tests/prove");
    let only = std::env::var("PROVE_ONLY").unwrap_or_default();
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream") && p.to_str().unwrap().contains(&only)).collect();
    files.sort();
    let results = dream_base::par::par_map(files.len(), 1, |i| {
        let f = &files[i];
        let (got, full) = run(f.to_str().unwrap(), &std::fs::read_to_string(f).unwrap());
        let want = std::fs::read_to_string(f.with_extension("expect")).unwrap_or_default();
        (got != want).then(|| format!("--- {}\nwanted:\n{want}got:\n{got}{full}", f.file_name().unwrap().display()))
    });
    let failed: Vec<String> = results.into_iter().flatten().collect();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
#[ignore]
fn show_std() {
    let (mut p, sm, diags) = load("empty", "fn main() {}", true);
    let rendered = |d: &[Diag]| d.iter().map(|d| d.render(&sm, false)).collect::<String>();
    println!("{} errors before", diags.len());
    let start = std::time::Instant::now();
    let (diags, assumptions, stats) = prove_all(&mut p, Options { optimize: true, ..Options::default() }, None);
    println!("{}\n{} assumed {stats:?} {:?}", rendered(&diags), assumptions.len(), start.elapsed());
}

#[test]
#[ignore]
fn show_file() {
    let f = std::env::var("PROVE_FILE").unwrap();
    let (got, full) = run(&f, &std::fs::read_to_string(&f).unwrap());
    println!("{got}\n{full}");
}


#[test]
#[ignore]
fn slowest() {
    let file = std::env::var("PROVE_FILE");
    let text = file.as_ref().map_or("fn main() {}".into(), |f| std::fs::read_to_string(f).unwrap());
    let (p, _, _) = load("program", &text, file.is_err());
    let only = std::env::var("PROVE_ONLY").ok();
    let sh = crate::shared::Shared::new(&p);
    let mut prover = crate::Prover::new(&sh, Options { optimize: std::env::var_os("PROVE_FAST").is_none(), ..Options::default() });
    let mut times: Vec<_> = p
        .bodies
        .iter_enumerated()
        .filter(|b| b.1.is_some())
        .filter(|b| only.as_ref().is_none_or(|o| p.path(b.0).contains(o.as_str())))
        .map(|(d, _)| {
            let start = std::time::Instant::now();
            let stats = prover.prove(d).stats;
            (start.elapsed(), d, stats)
        })
        .collect();
    times.sort_by_key(|t| std::cmp::Reverse(t.0));
    println!("{:?} in {} bodies", times.iter().map(|t| t.0).sum::<std::time::Duration>(), times.len());
    for (time, d, stats) in times.iter().take(16) {
        println!("{time:>10.2?} {} {stats:?}", p.path(*d));
    }
}

#[test]
fn std_is_proven_up_to_its_ledger() {
    let (mut p, sm, diags) = load("empty", "fn main() {}", true);
    assert!(diags.is_empty(), "{} errors in std", diags.len());
    let (mut diags, assumptions, _) = prove_all(&mut p, Options { check_proofs: true, optimize: true }, None);
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/dream.assume");
    let mut ledger = Ledger { of_std: true, ..Ledger::parse(&std::fs::read_to_string(path).unwrap_or_default()).unwrap() };
    let before = ledger.render();
    diags.extend(ledger.update(&p, &assumptions, std::env::var_os("ACCEPT_ASSUME").is_some()));
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    if std::env::var_os("ACCEPT_ASSUME").is_some() {
        std::fs::write(path, ledger.render()).unwrap();
    } else {
        assert_eq!(before, ledger.render(), "std has fewer assumptions than its ledger records");
    }
}

#[test]
#[ignore]
fn key_speed() {
    for optimize in [true, false] {
        let file = std::env::var("PROVE_FILE");
        let text = file.as_ref().map_or("fn main() {}".into(), |f| std::fs::read_to_string(f).unwrap());
        let (mut p, _, _) = load("program", &text, file.is_err());
        let sh = Shared::new(&p);
        let work: Vec<DefId> = p.bodies.iter_enumerated().filter(|b| b.1.is_some() && (optimize || !sh.is_std(b.0))).map(|b| b.0).collect();
        let exprs: usize = work.iter().map(|d| p.body(*d).unwrap().exprs.len()).sum();
        let start = std::time::Instant::now();
        crate::keys::keys(&sh, &work, 0);
        let keys = start.elapsed();
        drop(sh);
        let start = std::time::Instant::now();
        prove_all(&mut p, Options { optimize, ..Options::default() }, None);
        println!("{} bodies, {exprs} expressions: keys {keys:?}, proofs {:?}", work.len(), start.elapsed());
    }
}
