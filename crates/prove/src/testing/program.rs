use crate::audit::{checks, code_exprs};
use crate::ledger::{Ledger, OUTSIDE, Seen};
use crate::shared::Shared;
use crate::trails::Trails;
use crate::{Options, prove_all};
use dream_base::packages::{Member, Packages};
use dream_base::{Diag, SourceMap};
use dream_thir::*;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct Std {
    sources: SourceMap,
    asts: Vec<dream_ast::Sheet>,
    names: dream_expand::Known,
    checked: dream_sema::Known,
}

static STD: LazyLock<Std> = LazyLock::new(|| {
    let mut sources = SourceMap::default();
    add_std(&mut sources, |_, text| text);
    let (mut asts, diags) = parsed(&sources, 0);
    let expanded = dream_expand::expand_with(&mut asts, &mut sources, &Default::default(), dream_expand::Options::default());
    let (mut checked, found) = dream_sema::check_after(Default::default(), &asts, &sources, dream_sema::Options { check_all: true, hashes: true, ..Default::default() });
    let wrong: String = [diags, expanded.diags, found].iter().flatten().filter(|d| d.is_error()).map(|d| d.render(&sources, false)).collect();
    assert!(wrong.is_empty(), "{wrong}");
    checked.prepare_for_more(&asts, &sources);
    let (paths, doings) = (crate::paths_of_std(checked.program()), crate::doings_of_std(checked.program()));
    let library = &mut checked.program_mut().library;
    (library.paths, library.doings) = (paths, doings);
    Std { names: dream_expand::Known::new(&asts, &sources), sources, asts, checked }
});

pub const ANOTHER_FILE: &str = "\n=== ";

pub fn load(name: &str, text: &str, all: bool) -> (Program, SourceMap, Vec<Diag>) {
    if all {
        return load_with(name, text, all, |_, text| text);
    }
    let mut sources = STD.sources.copied();
    let mut asts = STD.asts.clone();
    let mut files = text.split(ANOTHER_FILE);
    sources.add(name, "main", files.next().unwrap());
    for file in files {
        let (module, text) = file.split_once('\n').unwrap();
        sources.add(format!("{module}.dream"), module, text);
    }
    let (own, mut diags) = parsed(&sources, asts.len());
    asts.extend(own);
    diags.extend(dream_expand::expand_with(&mut asts, &mut sources, &STD.names, dream_expand::Options::default()).diags);
    let (mut known, found) = dream_sema::check_after(STD.checked.clone(), &asts, &sources, dream_sema::Options { hashes: true, ..Default::default() });
    diags.extend(found);
    diags.retain(|d| d.is_error());
    (std::mem::take(known.program_mut()), sources, diags)
}
fn parsed(sm: &SourceMap, first: usize) -> (Vec<dream_ast::Sheet>, Vec<Diag>) {
    let mut diags = vec![];
    let sheet = |i: usize| {
        let id = dream_base::FileId(i as u32);
        let (a, d) = dream_parse::parse_file(id, sm.file(id));
        diags.extend(d);
        a.into()
    };
    let asts = (first..sm.files.len()).map(sheet).collect();
    (asts, diags)
}
pub fn load_with(name: &str, text: &str, all: bool, change: impl Fn(&str, String) -> String) -> (Program, SourceMap, Vec<Diag>) {
    let mut sm = SourceMap::default();
    sm.add(name, "main", text);
    add_std(&mut sm, change);
    checked(sm, all)
}
fn add_std(sm: &mut SourceMap, change: impl Fn(&str, String) -> String) {
    let mut std: Vec<PathBuf> = std::fs::read_dir(std::env::var_os("PROVE_STD").map_or_else(|| root().join("std"), PathBuf::from)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    std.sort();
    for p in std {
        let module = format!("std.{}", p.file_stem().unwrap().to_str().unwrap());
        let text = change(&module, std::fs::read_to_string(&p).unwrap());
        sm.add(&p, module, text);
    }
}
fn checked(mut sm: SourceMap, all: bool) -> (Program, SourceMap, Vec<Diag>) {
    let (mut asts, mut diags) = parsed(&sm, 0);
    let expanded = dream_expand::expand_with(&mut asts, &mut sm, &Default::default(), dream_expand::Options::default());
    diags.extend(expanded.diags);
    let (p, d) = dream_sema::check(&asts, &sm, dream_sema::Options { check_all: all, hashes: true, ..Default::default() });
    diags.extend(d);
    diags.retain(|d| d.is_error());
    (p, sm, diags)
}
fn modules_below(folder: &Path, before: &str, found: &mut Vec<(PathBuf, String)>) {
    let mut all: Vec<PathBuf> = std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()).collect();
    all.sort();
    for f in all {
        let name = format!("{before}{}", f.file_stem().unwrap().to_str().unwrap());
        if f.is_dir() {
            modules_below(&f, &format!("{name}."), found);
        } else if f.extension().is_some_and(|x| x == "dream") {
            found.push((f, name));
        }
    }
}
fn load_packages() -> (Program, SourceMap, Vec<Diag>, Vec<String>) {
    let mut sm = SourceMap::default();
    add_std(&mut sm, |_, text| text);
    let mut names: Vec<String> = std::fs::read_dir(root().join("packages")).unwrap().map(|p| p.unwrap()).filter(|p| p.path().join("dream.toml").is_file()).map(|p| p.file_name().into_string().unwrap()).collect();
    names.sort();
    let uses: Vec<(String, u32)> = names.iter().cloned().zip(0..).collect();
    let mut members = vec![];
    let mut public = vec![];
    for name in names {
        let folder = root().join("packages").join(&name);
        let mut modules = vec![];
        modules_below(&folder.join("src"), "", &mut modules);
        let all: Vec<String> = modules.iter().map(|m| m.1.clone()).collect();
        let said = std::fs::read_to_string(folder.join("dream.toml")).unwrap();
        let listed = said.lines().find_map(|l| l.strip_prefix("public = ")).map(|l| l.split('"').skip(1).step_by(2).map(String::from).collect::<Vec<_>>());
        public.extend(listed.unwrap_or_else(|| vec![name.clone()]));
        for (file, module) in modules {
            let text = std::fs::read_to_string(&file).unwrap();
            sm.add(file, module, text);
        }
        members.push(Member { global: name.clone(), name, version: String::new(), from: String::new(), files: Default::default(), is_ours: false, is_chosen: false, program: None, sources: "src", uses: uses.clone(), public: all, accepted: vec![], is_vouched_for: true, is_experimental: false, gives_back: Default::default() });
    }
    sm.packages = std::sync::Arc::new(Packages::new(Default::default(), String::new(), members, uses, vec![]));
    let (p, sm, diags) = checked(sm, true);
    (p, sm, diags, public)
}

const NAMES: [(u8, &str); 6] =
    [(fact::IN_BOUNDS, "bounds"), (fact::NO_OVERFLOW, "overflow"), (fact::NONZERO, "zero"), (fact::SHIFT_OK, "shift"), (fact::HOLDS, "assert"), (fact::CAST_EXACT, "cast")];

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
            let shapes: Vec<String> = l.shapes.iter().map(|s| format!("{:?}{}", s.kind, if s.defined_alike { "" } else { "?" }).split('(').next().unwrap().to_string()).collect();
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

pub fn prove_only_the_program(p: &mut Program, options: Options, trails: Option<&Trails>) -> (Vec<Diag>, Vec<Assumption>) {
    let work: Vec<DefId> = p.bodies.iter_enumerated().filter(|b| b.1.is_some() && !p.is_std(b.0)).map(|b| b.0).collect();
    let wide = Shared::that_certifies(p, options.check_proofs);
    let results = crate::prove_each(&crate::shared::Several::around(&wide), &work, options, None, trails).0;
    trails.into_iter().for_each(|t| t.note_what_is_there(p));
    let (mut diags, mut assumptions) = (vec![], vec![]);
    for (d, proof, _) in results {
        diags.extend(proof.diags);
        assumptions.extend(proof.assumptions);
        if let Some(b) = p.bodies[d].as_mut() {
            b.facts = proof.facts;
        }
        if let (Some(l), Some(slot)) = (proof.law, p.laws.get_mut(&d)) {
            *slot = l;
        }
    }
    (diags, assumptions)
}

pub fn run(name: &str, text: &str) -> (String, String) {
    let (mut p, sm, diags) = load(name, text, false);
    let rendered = |d: &[Diag]| d.iter().map(|d| d.render(&sm, false)).collect::<String>();
    assert!(diags.is_empty(), "{}", rendered(&diags));
    let (mut diags, mut assumptions) = prove_only_the_program(&mut p, Options { check_proofs: true, optimize: true, ..Options::default() }, None);
    let user = |s: dream_base::Span| sm.loc(s.lo).is_some_and(|l| l.file.module == "main");
    diags.retain(|d| user(d.span));
    assumptions.retain(|a| user(a.span));
    (describe(&p, &sm, &diags, &assumptions), rendered(&diags))
}

fn asked_for() -> Option<String> {
    std::env::var("DREAM_TEST").ok().filter(|all| !all.is_empty())
}

fn programs_below(dir: &str) -> Vec<PathBuf> {
    let wanted = asked_for();
    let is_wanted = |p: &Path| wanted.as_ref().is_none_or(|all| all.split(',').any(|part| p.to_str().unwrap().replace('\\', "/").contains(part)));
    let mut files: Vec<PathBuf> = std::fs::read_dir(root().join(dir)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream") && is_wanted(p)).collect();
    files.sort();
    files
}

fn compare(dir: &str, expectation: &str) {
    let only = std::env::var("PROVE_ONLY").unwrap_or_default();
    let files: Vec<PathBuf> = programs_below(dir).into_iter().filter(|p| p.to_str().unwrap().contains(&only)).collect();
    let results = dream_base::par::par_map(files.len(), 1, |i| {
        let f = &files[i];
        let (got, full) = run(f.to_str().unwrap(), &std::fs::read_to_string(f).unwrap());
        let want = std::fs::read_to_string(f.with_extension(expectation)).unwrap_or_default();
        if got != want && std::env::var_os("ACCEPT_PROOFS").is_some() {
            std::fs::write(f.with_extension(expectation), &got).unwrap();
            return None;
        }
        (got != want).then(|| format!("--- {}\nwanted:\n{want}got:\n{got}{full}", f.file_name().unwrap().display()))
    });
    let failed: Vec<String> = results.into_iter().flatten().collect();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn programs() {
    compare("tests/prove", "expect");
}

fn work_of(file: &Path) -> u64 {
    let (p, _, diags) = load(file.to_str().unwrap(), &std::fs::read_to_string(file).unwrap(), false);
    assert!(diags.is_empty(), "{}", file.display());
    let work: Vec<DefId> = p.bodies.iter_enumerated().filter(|b| b.1.is_some() && !p.is_std(b.0)).map(|b| b.0).collect();
    let wide = Shared::new(&p);
    let results = crate::prove_each(&crate::shared::Several::around(&wide), &work, Options { optimize: true, ..Options::default() }, None, None).0;
    results.iter().map(|r| r.1.stats.work).sum()
}

#[test]
fn proofs_take_no_more_work() {
    let recorded = root().join("tests/prove/solver.work");
    let known: std::collections::BTreeMap<String, u64> = std::fs::read_to_string(&recorded).unwrap_or_default().lines().map(|l| l.split_once(' ').unwrap()).map(|(name, work)| (name.into(), work.parse().unwrap())).collect();
    let files = programs_below("tests/prove");
    let now: Vec<(String, u64)> = dream_base::par::par_map(files.len(), 1, |i| (files[i].file_stem().unwrap().to_str().unwrap().into(), work_of(&files[i])));
    if std::env::var_os("ACCEPT_WORK").is_some() {
        let kept = known.into_iter().filter(|_| asked_for().is_some());
        let all: std::collections::BTreeMap<String, u64> = kept.chain(now).collect();
        std::fs::write(&recorded, all.iter().map(|(name, work)| format!("{name} {work}\n")).collect::<String>()).unwrap();
        return;
    }
    let grown: Vec<String> = now.iter().filter_map(|(name, work)| match known.get(name) {
        Some(before) if *work <= before + before / 4 + 5_000 => None,
        before => Some(format!("{name}: {work} instead of {before:?}")),
    }).collect();
    assert!(grown.is_empty(), "the solver works more than what is recorded in tests/prove/solver.work, or a program is new there (ACCEPT_WORK=1 writes it):\n{}", grown.join("\n"));
    if asked_for().is_some() {
        return;
    }
    let total = |all: &mut dyn Iterator<Item = u64>| all.sum::<u64>();
    let (before, after) = (total(&mut known.values().copied()), total(&mut now.iter().map(|n| n.1)));
    assert!(after <= before + before / 20, "all programs of tests/prove together: {after} instead of {before}");
}

#[test]
fn ordinary_code_needs_few_checks() {
    compare("tests/run/natural", "open");
}

#[test]
#[ignore = "a tool that shows something"]
fn show_std() {
    let (mut p, sm, diags) = load("empty", "fn main() {}", true);
    let rendered = |d: &[Diag]| d.iter().map(|d| d.render(&sm, false)).collect::<String>();
    println!("{} errors before", diags.len());
    let start = std::time::Instant::now();
    let (diags, assumptions, stats) = prove_all(&mut p, Options { optimize: true, ..Options::default() }, None);
    println!("{}\n{} assumed {stats:?} {:?}", rendered(&diags), assumptions.len(), start.elapsed());
}

#[test]
#[ignore = "a tool that shows something"]
fn show_conditions() {
    let file = std::env::var("PROVE_FILE");
    let text = file.as_ref().map_or("fn main() {}".into(), |f| std::fs::read_to_string(f).unwrap());
    let (mut p, sm, diags) = load("program", &text, file.is_err());
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let only = std::env::var("PROVE_ONLY").unwrap_or_default();
    let start = std::time::Instant::now();
    let c = crate::conditions(&p, |d| p.path(d).contains(&only));
    for a in &c.assumed {
        println!("{}: {}", p.path(a.owner), a.what);
        if std::env::var_os("PROVE_LINES").is_some() {
            println!("LINE {} {}", sm.loc(a.span.lo).map_or(0, |l| l.line), a.what);
        }
    }
    println!("stated {:?} proven {:?} assumed {} in {:?}", c.stated, c.proven, c.assumed.len(), start.elapsed());
    if only.is_empty() {
        let (diags, ..) = prove_all(&mut p, Options { optimize: true, ..Options::default() }, None);
        diags.iter().for_each(|d| print!("PLAIN {}", d.render(&sm, false)));
    }
}

#[test]
#[ignore = "a tool that shows something"]
fn show_file() {
    let f = std::env::var("PROVE_FILE").unwrap();
    let (got, full) = run(&f, &std::fs::read_to_string(&f).unwrap());
    println!("{got}\n{full}");
}


#[test]
#[ignore = "a tool that shows something"]
fn slowest() {
    let file = std::env::var("PROVE_FILE");
    let text = file.as_ref().map_or("fn main() {}".into(), |f| std::fs::read_to_string(f).unwrap());
    let (p, _, _) = load_with("program", &text, file.is_err(), |_, text| text);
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
    let (mut diags, mut assumptions, _) = prove_all(&mut p, Options { check_proofs: true, optimize: true, ..Options::default() }, None);
    assumptions.extend(crate::conditions_of_std(&p).assumed);
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/dream.assume");
    let mut ledger = Ledger { of_std: true, ..Ledger::parse(&std::fs::read_to_string(path).unwrap_or_default()) };
    let before = ledger.render();
    let accept = std::env::var_os("ACCEPT_ASSUME").is_some();
    diags.extend(ledger.update(&p, &assumptions, accept, true, &|s| s.to_owned(), |_, _| Seen::NoSuchModule));
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    if accept {
        std::fs::write(path, ledger.render()).unwrap();
    } else {
        assert_eq!(before, ledger.render(), "std has fewer assumptions than its ledger records");
    }
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/dream.budget");
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut most: std::collections::BTreeMap<&str, usize> = text.lines().filter_map(|l| l.split_once(' ')).map(|(m, n)| (m, n.parse().unwrap())).collect();
    let mut open: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for (site, all) in ledger.sites.iter().filter(|(site, _)| !site.starts_with(OUTSIDE)) {
        *open.entry(site.splitn(3, '.').take(2).collect::<Vec<_>>().join(".")).or_default() += all.len();
    }
    let over: Vec<String> = open.iter().filter(|(m, n)| most.get(m.as_str()).is_none_or(|most| *n > most)).map(|(m, n)| format!("{m}: {n} open conditions, {} allowed", most.get(m.as_str()).unwrap_or(&0))).collect();
    if accept {
        most.retain(|m, most| open.get(*m).is_some_and(|n| {
            *most = (*most).min(*n);
            true
        }));
        std::fs::write(path, most.iter().map(|(m, n)| format!("{m} {n}\n")).collect::<String>()).unwrap();
    }
    assert!(over.is_empty(), "nobody proved what these modules of std state about memory; `dream trust MODULE` lists it. The numbers in std/dream.budget only go down; a new module gets its line by hand:\n{}", over.join("\n"));
    let less: Vec<&&str> = most.iter().filter(|(m, most)| open.get(**m).is_none_or(|n| n < most)).map(|(m, _)| m).collect();
    assert!(less.is_empty(), "std/dream.budget allows more than is open, ACCEPT_ASSUME=1 lowers it: {less:?}");
}

fn addresses_taken_from_anybody(p: &Program, open: &[Assumption], is_open: impl Fn(DefId) -> bool) -> Vec<String> {
    let is_hidden = |d: DefId| {
        let def = &p.defs[d];
        !def.is_pub || def.internal || def.raw
    };
    let of = |d: DefId| p.impls.values().find(|i| matches!(i.of, ImplOf::Inherent) && i.methods.values().any(|m| *m == d)).and_then(|i| i.ty.as_adt()).map(|x| x.0);
    let is_sealed = |t: Ty| t.as_adt().is_some_and(|x| p.defs[x.0].sealed);
    let mut told = vec![];
    for (d, sig) in p.fns.iter() {
        let parent = p.defs[*d].parent;
        let own = of(*d);
        let is_reached = is_open(*d) && !is_hidden(*d) && (p.defs[parent].kind == DefKind::Module || own.is_some_and(|t| !is_hidden(t)));
        if !is_reached || sig.params.iter().any(|q| q.ty.any(&mut |t| matches!(t.kind(), TyKind::Ptr(_)))) {
            continue;
        }
        if p.contract(*d).is_some_and(|b| !b.raw_requires.is_empty()) {
            told.push(format!("{} asks its caller about memory", p.path(*d)));
        }
        for x in open.iter().filter(|x| x.owner == *d) {
            let what = x.what.as_str();
            let by_number = sig.params.iter().any(|q| q.name != dream_base::sym::SELF_VALUE && !is_sealed(q.ty) && ["int_to_ptr(", "aligned("].iter().any(|f| what.contains(&format!("{f}{}", q.name))));
            let breaks = what.ends_with("when left") && what.split_once(" keeps ").is_some_and(|(t, _)| sig.params.iter().any(|q| q.mode == Mode::Mut && q.name != dream_base::sym::SELF_VALUE && q.ty.as_adt().is_some_and(|x| p.defs[x.0].name.as_str() == t)));
            if by_number || breaks {
                told.push(format!("{}: {what}", p.path(*d)));
            }
        }
    }
    for (d, a) in p.adts.iter().filter(|(d, _)| is_open(**d) && !is_hidden(**d) && !p.defs[**d].sealed) {
        let has_memory = a.variants.iter().flat_map(|v| &v.fields).any(|f| p.holds_memory(f.ty));
        if !has_memory && a.invariant.is_some_and(|i| p.contract(i).is_some_and(|b| !b.raw_requires.is_empty())) {
            told.push(format!("anybody can make a {}, and it states something about memory", p.path(*d)));
        }
    }
    told.sort();
    told
}

#[test]
fn a_pointer_is_what_was_stored_only_until_somebody_writes() {
    let name = "pointers_read_back";
    let (p, sm, diags) = load(name, &std::fs::read_to_string(root().join(format!("tests/prove/{name}.dream"))).unwrap(), false);
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let open = crate::conditions(&p, |d| !p.is_std(d)).assumed;
    let mut lost: Vec<&str> = open.iter().filter(|x| x.what.as_str().contains("inside(ptr_load(")).map(|x| p.defs[x.owner].name.as_str()).collect();
    let mut wanted: Vec<&str> = p.fns.keys().filter(|d| !p.is_std(**d)).map(|d| p.defs[*d].name.as_str()).filter(|n| n.starts_with("lost_")).collect();
    lost.sort_unstable();
    wanted.sort_unstable();
    assert_eq!(lost, wanted, "what is read from a place somebody wrote to is not what was stored there before");
}

#[test]
fn no_program_hands_an_address_to_std() {
    let (p, _, diags) = load("empty", "fn main() {}", true);
    assert!(diags.is_empty(), "{} errors in std", diags.len());
    let told = addresses_taken_from_anybody(&p, &crate::conditions_of_std(&p).assumed, |d| p.is_std(d));
    assert!(told.is_empty(), "every program can call this with numbers of its own, and std takes them for addresses; `@internal`, `@sealed` or `@raw` before the first `use` keeps it in std:\n{}", told.join("\n"));
}

#[test]
fn no_program_hands_an_address_to_a_package() {
    let (p, sm, diags, public) = load_packages();
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let public: std::collections::HashSet<String> = public.into_iter().collect();
    let module = |d: DefId| {
        let mut at = d;
        while p.defs[at].kind != DefKind::Module {
            at = p.defs[at].parent;
        }
        p.path(at)
    };
    let seen: std::collections::HashSet<String> = p.fns.keys().map(|d| module(*d)).filter(|m| public.contains(m)).collect();
    assert_eq!(seen.len(), public.len(), "{public:?}");
    let told = addresses_taken_from_anybody(&p, &crate::conditions(&p, |d| !p.is_std(d)).assumed, |d| public.contains(&module(d)));
    assert!(told.is_empty(), "every program can call this with numbers of its own, and the package takes them for addresses:\n{}", told.join("\n"));
}

const MISTAKES: [(&str, &str, &str); 46] = [
    ("std.vec", "self.ptr.add(n).store(move value)", "self.ptr.add(n + 1).store(move value)"),
    ("std.vec", "if n == self.cap { self.grow_for(1) }", ""),
    ("std.vec", "p.add(1).move_from(p, self.len -% index)", "p.add(1).move_from(p, self.len -% index +% 1)"),
    ("std.vec", "p.move_from(p.add(1), self.len -% index)", "p.move_from(p.add(1), self.len +% 1 -% index)"),
    ("std.vec", "self.len = kept +% (n -% seen)", "self.len = kept +% (n -% seen) +% 1"),
    ("std.vec", "p.add(kept).move_from(p.add(seen), n -% seen)", "p.add(seen).move_from(p.add(kept), n -% seen)"),
    ("std.vec", "p.add(kept).move_from(p.add(seen), 1)", "p.add(kept).move_from(p.add(seen), 2)"),
    ("std.vec", "kept +%= stays as usize", "kept +%= 1 + stays as usize"),
    ("std.vec", "self.cap = cap\n", "self.cap = cap + 1\n"),
    ("std.vec", "Alloc.alloc(cap * size, align_of<T>())", "Alloc.alloc(cap, align_of<T>())"),
    ("std.vec", "Alloc.alloc(cap * size, align_of<T>())", "Alloc.alloc(cap * size, 1)"),
    ("std.vec", "for i in self.len..len", "for i in self.len + 1..len"),
    ("std.vec", "yield p.add(i).load()", "yield p.add(i + 1).load()"),
    ("std.slice", "v.ptr.copy_from(slice_ptr(self), self.len)", "v.ptr.copy_from(slice_ptr(self), self.len + 1)"),
    ("std.slice", "mut_slice_from_raw(p.add(index), self.len - index)", "mut_slice_from_raw(p.add(index), self.len)"),
    ("std.slice", "p.add(to).move_from(p.add(from.start)", "p.add(to + 1).move_from(p.add(from.start)"),
    ("std.string", "p.add(text.len).move_from(p, self.bytes.len - at)", "p.add(text.len + 1).move_from(p, self.bytes.len - at)"),
    ("std.string", "p.add(from).move_from(p.add(to), self.bytes.len - to)", "p.add(from).move_from(p.add(to), self.bytes.len - from)"),
    ("std.str", "simd_mask(simd_load<u8, 32>(slice_ptr(bytes).add(i)).lanes_eq(all))", "simd_mask(simd_load<u8, 32>(slice_ptr(bytes).add(i + 1)).lanes_eq(all))"),
    ("std.str", "slice_ptr(b).add(i + round * 128 + k * 32)", "slice_ptr(b).add(i + round * 128 + k * 32 + 1)"),
    ("std.collections", "(self.head +% index) & self.mask", "(self.head +% index)"),
    ("std.collections", "if self.len == self.cap { self.grow() }", ""),
    ("std.collections", "self.cap = cap\n        self.mask = cap - 1", "self.cap = cap\n        self.mask = cap"),
    ("std.collections", "Alloc.free(self.ptr.cast<u8>(), self.cap * size_of<T>(), align_of<T>())", "Alloc.free(self.ptr.cast<u8>(), self.mask * size_of<T>(), align_of<T>())"),
    ("std.map", "self.guess(hash) & self.mask", "self.guess(hash)"),
    ("std.map", "*% 32 +% GROUP) & self.mask", "*% 32 +% GROUP)"),
    ("std.map", "mask + mask / GROUP * 3 + 24", "mask + mask / GROUP + 24"),
    ("std.btree", "move_from(items.add(index), count - index)", "move_from(items.add(index), count - index + 1)"),
    ("std.btree", "move_from(items.add(index + 1), count - index - 1)", "move_from(items.add(index + 1), count - index)"),
    ("std.alloc", "self.pos = p +% taken", "self.pos = p"),
    ("std.alloc", "taken <= self.end -% p", "taken <= self.end"),
    ("std.alloc", "max((size +% 7) & ~7, SMALLEST_HOLE)", "max((size +% 7) & ~3, SMALLEST_HOLE)"),
    ("std.alloc", "addr_of(header.place().kind).store(kind)\n    addr_of(header.place().added)", "addr_of(header.place().added)"),
    ("std.alloc", "addr_of(header.place().previous).store(Large { at: 0 })\n", ""),
    ("std.lock", "atomic_load(state) != MADE", "atomic_peek(state) != MADE"),
    ("std.lock", "                    self.place.store(move value)\n                    settle(state, MADE)", "                    settle(state, MADE)\n                    self.place.store(move value)"),
    ("std.lock", "if atomic_xchg(state, end) == AWAITED { futex_wake(state, EVERYONE) }", "atomic_put(state, end)"),
    ("std.lock", "if atomic_cas(state, EMPTY, BEING_MADE).1 {", "if atomic_load(state) == EMPTY {"),
    ("std.lock", "                    settle(state, EMPTY)\n", "                    settle(state, MADE)\n"),
    ("std.lock", "atomic_replace<u32, ACQUIRE>(state, now, now + 1).1) {", "atomic_replace<u32, ACQUIRE>(state, now, now).1) {"),
    ("std.lock", "atomic_change<u32, SUBTRACT, RELEASE>(state, 1) - 1", "atomic_change<u32, SUBTRACT, RELEASE>(state, 2) - 2"),
    ("std.lock", "if unlikely(!atomic_replace<u32, ACQUIRE>(state, 0u32, CHANGED_BY_ONE).1)", "if unlikely(!atomic_replace<u32, ACQUIRE>(state, 0u32, 1u32).1)"),
    ("std.sync", "if now == 0 && atomic_cas(at, 0u32, 1u32).1 { return }", "if now == 0 { return }"),
    ("std.sync", "while atomic_xchg(at, 2u32) != 0 {", "while atomic_xchg(at, 2u32) == 2 {"),
    ("std.crew", "        let at = c.place().line.take_first()\n        if on_windows() && at != 0 { atomic_store(doing, at) }\n        end_turn(turn)\n", "        end_turn(turn)\n        let at = c.place().line.take_first()\n        if on_windows() && at != 0 { atomic_store(doing, at) }\n"),
    ("std.crew", "    take_turn(turn)\n    let was_there", "    let was_there"),
];

#[test]
fn a_mistake_in_std_leaves_a_condition_open() {
    let proofs = super::cache::Memory::default();
    let open = |module: &str, change: &dyn Fn(String) -> String| {
        let (mut p, sm, diags) = load_with("empty", "fn main() {}", true, |m, text| if m == module { change(text) } else { text });
        assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
        let mut open: Vec<String> = crate::conditions(&p, |d| p.path(d).starts_with(module)).assumed.iter().map(|a| format!("{}: {}", p.path(a.owner), a.what)).collect();
        let (diags, ..) = prove_all(&mut p, Options { optimize: true, ..Options::default() }, Some(&proofs));
        open.extend(diags.iter().map(|d| d.msg.to_string()));
        open.sort();
        open
    };
    let mut modules: Vec<&str> = MISTAKES.iter().map(|m| m.0).collect();
    modules.dedup();
    let known: std::collections::HashMap<&str, Vec<String>> = dream_base::par::par_map(modules.len(), 1, |i| (modules[i], open(modules[i], &|text| text))).into_iter().collect();
    let unseen = dream_base::par::par_map(MISTAKES.len(), 1, |i| {
        let (module, right, wrong) = MISTAKES[i];
        let before = &known[module];
        let after = open(module, &|text| {
            assert!(text.contains(right), "{module} no longer contains `{right}`");
            text.replacen(right, wrong, 1)
        });
        (after.iter().filter(|x| !before.contains(x)).count() == 0 && after.len() <= before.len()).then(|| format!("{module}: `{wrong}` instead of `{right}`"))
    });
    let unseen: Vec<String> = unseen.into_iter().flatten().collect();
    assert!(unseen.is_empty(), "no condition fails with\n{}", unseen.join("\n"));
}

#[test]
#[ignore = "a tool that shows something"]
fn key_speed() {
    for optimize in [true, false] {
        let file = std::env::var("PROVE_FILE");
        let text = file.as_ref().map_or("fn main() {}".into(), |f| std::fs::read_to_string(f).unwrap());
        let (mut p, _, _) = load_with("program", &text, file.is_err(), |_, text| text);
        let sh = Shared::new(&p);
        let work: Vec<DefId> = p.bodies.iter_enumerated().filter(|b| b.1.is_some() && (optimize || !sh.is_std(b.0))).map(|b| b.0).collect();
        let exprs: usize = work.iter().map(|d| p.body(*d).unwrap().exprs.len()).sum();
        let start = std::time::Instant::now();
        crate::keys::keys(&crate::shared::Several::around(&sh), &work, 0, crate::keys::Of { proofs: true, courses: true }, &Default::default());
        let keys = start.elapsed();
        drop(sh);
        let start = std::time::Instant::now();
        prove_all(&mut p, Options { optimize, ..Options::default() }, None);
        println!("{} bodies, {exprs} expressions: keys {keys:?}, proofs {:?}", work.len(), start.elapsed());
    }
}

#[test]
fn judgements_do_not_depend_on_what_was_asked_first() {
    let text = "struct Card { rank: i32, suit: i32 }

impl Eq for Card {
    fn eq(self, other: Self) -> bool {
        match self.cmp(other) { Equal => true, _ => false }
    }
}

impl Ord for Card {
    fn cmp(self, other: Self) -> Ordering {
        if self.rank < other.rank { Less } else if self.rank > other.rank { Greater } else { self.suit.cmp(other.suit) }
    }
}

struct Hand { best: Card, other: Card }

impl Eq for Hand {
    fn eq(self, other: Self) -> bool { self.best == other.best && self.other == other.other }
}

struct Tree { size: i32, below: Vec<Branch> }

impl Eq for Tree {
    fn eq(self, other: Self) -> bool { self.size == other.size && self.below == other.below }
}

struct Branch { at: i32, trees: Vec<Tree> }

impl Eq for Branch {
    fn eq(self, other: Self) -> bool { self.at == other.at || self.at == other.at && self.trees == other.trees }
}

fn main() {}
";
    let (p, sm, diags) = load("program", text, false);
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let own: Vec<DefId> = p.impls.iter().map(|i| *i.0).filter(|d| !Shared::new(&p).is_std(*d)).collect();
    let answers = |order: &mut dyn Iterator<Item = DefId>| {
        let sh = Shared::new(&p);
        let mut all: Vec<(DefId, bool)> = order.map(|d| (d, crate::law::lawful(&sh, d))).collect();
        all.sort_unstable();
        all
    };
    let first = answers(&mut own.iter().copied());
    for k in 0..own.len() {
        assert_eq!(first, answers(&mut own[k..].iter().chain(&own[..k]).copied()));
        assert_eq!(first, answers(&mut own[k..].iter().chain(&own[..k]).rev().copied()));
    }
}

#[test]
fn a_comparison_part_by_part_is_lawful_and_nothing_that_only_looks_like_one() {
    let variants: String = (0..300).map(|i| format!("    V{i} {{ a: u64, b: u32 }}\n")).collect();
    let arms: String = (0..300).map(|i| format!("            (V{i} {{ a: a0, b: a1 }}, V{i} {{ a: b0, b: b1 }}) => a0 == b0 && a1 == b1\n")).collect();
    let small = |name: &str, arms: &str| format!("enum {name} {{\n    A(u64, u64)\n    B(u64)\n    C\n}}\nimpl Eq for {name} {{\n    fn eq(self, other: {name}) -> bool {{\n        match (self, other) {{\n{arms}        }}\n    }}\n}}\n");
    let of = |arm: &str| format!("            {arm}\n            (B(x), B(y)) => x == y\n            _ => false\n");
    let mut text = format!("enum Large {{\n{variants}}}\nimpl Eq for Large {{\n    fn eq(self, other: Large) -> bool {{\n        match (self, other) {{\n{arms}            _ => false\n        }}\n    }}\n}}\n");
    text += &small("Whole", &of("(A(x, p), A(y, q)) => x == y && p == q"));
    text += &small("Partly", &of("(A(x, _), A(y, _)) => x == y"));
    text += &small("Crossed", &of("(A(x, p), A(y, q)) => x == q && p == y"));
    text += &small("Uneven", &of("(A(x, _), A(_, q)) => x == q"));
    text += &small("Guarded", &of("(A(x, p), A(y, q)) if p < 7 => x == y"));
    text += &small("Mixed", &of("(A(x, _), B(y)) => x == y"));
    text += &small("Open", "            (A(x, p), A(y, q)) => x == y && p == q\n            _ => true\n");
    text += "struct Near { at: i64 }\nimpl Eq for Near {\n    fn eq(self, other: Near) -> bool { self.at - other.at < 5 && other.at - self.at < 5 }\n}\n";
    text += "struct OfNear { at: i64, near: Near }\nimpl Eq for OfNear {\n    fn eq(self, other: OfNear) -> bool { self.at == other.at && self.near == other.near }\n}\n";
    text += "struct Turned { a: i64, b: i64 }\nimpl Eq for Turned {\n    fn eq(self, other: Turned) -> bool { self.a == other.b && self.b == other.a }\n}\n";
    text += "struct Alone { a: i64, b: i64 }\nimpl Eq for Alone {\n    fn eq(self, other: Alone) -> bool { self.a == self.b && self.b == other.b }\n}\nfn main() {}\n";
    let (p, sm, diags) = load("program", &text, false);
    assert!(diags.is_empty(), "{}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let sh = Shared::new(&p);
    let mut lawful: Vec<&str> = p.impls.iter().filter(|(d, _)| !sh.is_std(**d) && crate::law::lawful(&sh, **d)).map(|(_, i)| p.defs[i.ty.as_adt().unwrap().0].name.as_str()).collect();
    lawful.sort_unstable();
    assert_eq!(lawful, ["Large", "Partly", "Whole"]);
}

#[test]
fn a_folded_body_is_read_as_it_was_and_what_is_proven_lies_beside_it() {
    let text = "fn halved(xs: [u32], at: usize) -> u32 {\n    if at < xs.len { xs[at] / 2 } else { 0 }\n}\nfn main() needs Out { Out.println(\"{halved([1, 2, 3], 1)}\") }\n";
    let (mut p, _, diags) = load("folded", text, true);
    assert!(diags.is_empty());
    prove_all(&mut p, Options { optimize: true, ..Options::default() }, None);
    let half = p.defs.ids().find(|d| p.path(*d).ends_with(".halved")).unwrap();
    let shown = |p: &Program| format!("{:?}", p.contract(half));
    let before = shown(&p);
    assert!(p.contract(half).unwrap().facts.iter().any(|f| *f != 0));
    for _ in 0..2 {
        p.fold_bodies();
        assert!(matches!(p.bodies[half], Some(OwnBody::Folded(_))) && shown(&p) == before);
    }
    let facts = std::mem::take(&mut p.bodies[half].as_mut().unwrap().facts);
    p.fold_bodies();
    assert!(p.contract(half).unwrap().facts.is_empty());
    p.bodies[half].as_mut().unwrap().facts = facts;
    p.fold_bodies();
    assert!(shown(&p) == before);
    p.bodies[half].as_mut().unwrap().requires.clear();
    p.bodies[half].as_mut().unwrap().params.clear();
    p.fold_bodies();
    assert!(p.contract(half).unwrap().params.is_empty() && !p.contract(half).unwrap().facts.is_empty());
    p.bodies[half].as_mut().unwrap().forget_what_was_proven();
    p.fold_bodies();
    assert!(p.contract(half).unwrap().facts.is_empty());
}

#[test]
fn a_packed_body_is_read_as_it_was() {
    let (mut p, _, diags) = load("empty", "fn main() {}", true);
    assert!(diags.is_empty());
    prove_all(&mut p, Options { optimize: true, ..Options::default() }, None);
    let before = p.bodies.clone();
    p.pack_bodies();
    let size: usize = before.raw.iter().flatten().map(|b| b.exprs.len()).sum();
    let wrong: Vec<String> = p.defs.ids().filter(|d| format!("{:?}", p.contract(*d)) != format!("{:?}", before[*d].as_deref())).map(|d| p.path(d)).collect();
    assert!(wrong.is_empty() && size > 100_000, "{}", wrong.join("\n"));
    let changed = p.with_bodies().find(|d| before[*d].as_ref().is_some_and(|b| b.facts.iter().any(|f| *f != 0))).unwrap();
    let mut other = before[changed].clone().unwrap();
    other.facts.fill(0);
    p.bodies[changed] = Some(other);
    assert!(p.contract(changed).unwrap().facts.iter().all(|f| *f == 0));
}
