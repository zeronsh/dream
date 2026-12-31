use crate::analysis::Texts;
use crate::cli::{self, Options, Request};
use crate::driver::{self, Project};
use crate::library::Library;
use crate::modules::{Loaded, Loader};
use dream_base::par::{par_for, par_map};
use dream_base::{FxHashMap, SourceMap, Span};
use dream_obj::{Form, Target};
use dream_thir::{Body, Coercion, DefId, ExprKind, LocalId, PatKind, Program, Stmt, StmtKind, fact, holds};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

type Cuts = BTreeMap<PathBuf, Vec<(usize, usize)>>;

struct Made {
    loaded: Loaded,
    known: dream_sema::Known,
    first: usize,
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn options(file: &Path) -> Options {
    let args = ["build", "-O", file.to_str().unwrap()].map(Into::into);
    match cli::parse(args.into_iter()) {
        Ok(Request::Run(o)) => o,
        _ => panic!("no options for {}", file.display()),
    }
}

fn is_needed(b: &Body, s: &Stmt, inside: &dyn Fn(Span) -> bool) -> bool {
    let StmtKind::Let { pat, .. } = s.kind else { return false };
    let PatKind::Bind { local, .. } = b.pats[pat].kind else { return true };
    let names = |l: LocalId, at: Span| l == local && !inside(at);
    b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Local(l) if names(l, x.span)))
}

fn cuts(p: &Program, sources: &SourceMap, of: &[DefId]) -> Cuts {
    let written = |s: Span| !s.is_none() && !s.is_made() && ["ghost", "assert"].iter().any(|w| sources.text_at(s).starts_with(w));
    let all_are_lawful = !p.unlawful.iter().any(|d| of.contains(d));
    let found = par_map(of.len(), 16, |i| {
        let d = of[i];
        let Some(b) = p.body(d) else { return vec![] };
        if p.fns.get(&d).is_some_and(|s| s.flavor != dream_thir::FnFlavor::Normal) {
            return vec![];
        }
        let is_ghost = |s: &&Stmt| match s.kind {
            StmtKind::Ghost(_) => true,
            StmtKind::Let { init, .. } => init.is_some() && matches!(b.exprs[init].kind, ExprKind::Coerce(Coercion::ToGhost, _)),
            StmtKind::Assert { cond, .. } => holds(&b.facts, cond, fact::HOLDS) && (all_are_lawful || dream_lower::needs_no_laws(p, d)),
            _ => false,
        };
        let mut gone: Vec<Stmt> = b.stmts.raw.iter().filter(|s| written(s.span)).filter(is_ghost).copied().collect();
        loop {
            let spans: Vec<Span> = gone.iter().map(|s| s.span).collect();
            let inside = |at: Span| spans.iter().any(|s| s.lo <= at.lo && at.hi <= s.hi);
            let n = gone.len();
            let kept: Vec<Stmt> = gone.iter().filter(|s| !is_needed(b, s, &inside)).copied().collect();
            gone = kept;
            if gone.len() == n {
                return spans;
            }
        }
    });
    let mut all = Cuts::new();
    for s in found.into_iter().flatten() {
        let f = sources.file(sources.file_at(s.lo).unwrap());
        all.entry(f.path.clone()).or_default().push(((s.lo - f.base) as usize, (s.hi - f.base) as usize));
    }
    all
}

fn without(text: &str, cuts: &[(usize, usize)]) -> String {
    let mut bytes = text.as_bytes().to_vec();
    for (lo, hi) in cuts {
        bytes[*lo..*hi].iter_mut().filter(|b| !matches!(b, b'\n' | b'\r')).for_each(|b| *b = b' ');
        if text[..*lo].trim_end().ends_with("=>") {
            bytes[*lo..*lo + 2].copy_from_slice(b"{}");
        }
    }
    String::from_utf8(bytes).unwrap()
}

fn std_without(place: &Path, cuts: &Cuts) -> PathBuf {
    let to = std::env::temp_dir().join(format!("dream-spared-{}", std::process::id()));
    let mut waiting = vec![PathBuf::new()];
    while let Some(folder) = waiting.pop() {
        std::fs::create_dir_all(to.join(&folder)).unwrap();
        for entry in std::fs::read_dir(place.join(&folder)).unwrap().flatten() {
            let name = folder.join(entry.file_name());
            if entry.path().is_dir() {
                waiting.push(name);
            } else if let Ok(text) = std::fs::read_to_string(entry.path()) {
                let none = vec![];
                std::fs::write(to.join(&name), without(&text, cuts.get(&entry.path()).unwrap_or(&none))).unwrap();
            }
        }
    }
    to
}

fn copy_facts(from: &Program, to: &mut Program, defs: impl Iterator<Item = DefId>) -> Result<(), String> {
    for d in defs {
        let Some(old) = from.body(d) else { continue };
        let Some(new) = to.bodies[d].as_deref_mut() else { return Err(format!("{} lost its body", from.path(d))) };
        if old.facts.is_empty() {
            new.facts.clear();
            continue;
        }
        let mut facts = Vec::with_capacity(new.exprs.len());
        let mut at = old.exprs.iter().zip(&old.facts);
        for x in new.exprs.iter() {
            let before = at.clone();
            let same = at.find(|(o, _)| o.span.lo == x.span.lo && (o.span.hi == x.span.hi || matches!(x.kind, ExprKind::Block { .. })) && std::mem::discriminant(&o.kind) == std::mem::discriminant(&x.kind));
            match same {
                Some((_, f)) => facts.push(*f),
                None if matches!(x.kind, ExprKind::Block { .. }) => {
                    facts.push(0);
                    at = before;
                }
                None => return Err(format!("{}: {:?} is found nowhere", from.path(d), x.kind)),
            }
        }
        new.facts = facts;
    }
    to.laws = from.laws.clone();
    to.unlawful = from.unlawful.clone();
    to.made_here = from.made_here.clone();
    Ok(())
}

fn std_from(place: &Path, whole: &Program) -> Library {
    let mut loader = Loader::new(Path::new(""), Some(place.into()), Loaded::default());
    loader.load(&[], &crate::modules::all_of_std()).unwrap();
    let Loaded { mut sources, mut asts, stamps, std_is_built_in, .. } = loader.loaded;
    let diags = dream_expand::expand(&mut asts, &mut sources);
    assert!(diags.is_empty(), "{diags:?}");
    let (mut checked, diags) = dream_sema::check_after(Default::default(), &asts, &sources, dream_sema::Options { check_all: true, ..Default::default() });
    let told: Vec<String> = diags.iter().filter(|d| d.is_error()).map(|d| format!("{} {}", sources.text_at(d.span), sources.loc(d.span.lo).map_or(String::new(), |l| format!("{}:{}", l.file.path.display(), l.line)))).collect();
    assert!(told.is_empty(), "{told:?}");
    copy_facts(whole, checked.program_mut(), whole.defs.ids()).unwrap();
    checked.prepare_for_more(&asts, &sources);
    let names = dream_expand::Known::new(&asts, &sources);
    Library { loaded: Loaded { sources, asts, diags: vec![], stamps, std_is_built_in }, names, checked, made: None, missed: None }
}

fn check(std: &Library, o: &Options, texts: Texts) -> Result<(Made, Project), String> {
    let project = Project::locate(o)?;
    let Loaded { sources, asts, stamps, .. } = &std.loaded;
    let library = Loaded { sources: sources.copied(), asts: asts.clone(), diags: vec![], stamps: stamps.clone(), std_is_built_in: false };
    let mut loader = project.loader(library, o.access(), &texts)?.with_texts(texts);
    loader.load(&project.files(o)?, &[])?;
    let mut loaded = loader.loaded;
    let refused = |what: &str, diags: &[dream_base::Diag]| diags.iter().find(|d| d.is_error()).map_or(Ok(()), |d| Err(format!("{what}: {} {}", d.code, d.msg)));
    refused("read", &loaded.diags)?;
    refused("expanded", &dream_expand::expand_with(&mut loaded.asts, &mut loaded.sources, &std.names, Default::default()).diags)?;
    let first = std.checked.program().defs.len();
    let (known, diags) = dream_sema::check_after(std.checked.clone(), &loaded.asts, &loaded.sources, Default::default());
    refused("checked", &diags)?;
    Ok((Made { loaded, known, first }, project))
}

fn module(m: &Made, o: &Options) -> Result<dream_ir::Module, String> {
    let p = m.known.program();
    let (module, diags) = dream_lower::lower(p, &m.loaded.sources, driver::lower_options(o, p));
    diags.iter().find(|d| d.is_error()).map_or(Ok(module), |d| Err(format!("lowered: {} {}", d.code, d.msg)))
}

fn lowered(m: &Made, o: &Options) -> Result<String, String> {
    module(m, o).map(|m| m.to_string())
}

fn prove(m: &mut Made, o: &Options, project: &Project) -> Result<(), String> {
    let trailed = crate::proofs::Trailed::new(o, project, &m.loaded.sources);
    let options = dream_prove::Options { optimize: true, first: m.first, ..Default::default() };
    let proven = dream_prove::prove_and_keep(m.known.program_mut(), options, &|_, _| false, None, Some(&trailed.trails));
    proven.diags.iter().find(|d| d.1.is_error()).map_or(Ok(()), |d| Err(format!("proven: {}", d.1.msg)))
}

fn first_difference(a: &str, b: &str) -> String {
    let mut name = "";
    for (x, y) in a.lines().zip(b.lines()) {
        if !x.starts_with(' ') && !x.is_empty() && !x.ends_with([':', '}']) {
            name = x;
        }
        if x != y {
            return format!("in `{name}`\n  with proofs:    {x}\n  without proofs: {y}");
        }
    }
    "one has more lines".into()
}

fn programs(folders: &[&str]) -> Vec<PathBuf> {
    let mut found = vec![];
    let mut waiting: Vec<PathBuf> = folders.iter().map(|d| root().join(d)).collect();
    while let Some(path) = waiting.pop() {
        if path.is_dir() {
            waiting.extend(std::fs::read_dir(&path).unwrap().flatten().map(|e| e.path()));
        } else if path.extension().is_some_and(|e| e == "dream") && std::fs::read_to_string(&path).is_ok_and(|t| t.contains("fn main(")) {
            found.push(path);
        }
    }
    found.sort();
    let part = std::env::var("DREAM_SPARED").unwrap_or_default();
    found.retain(|p| p.to_str().unwrap().contains(&part));
    found
}

const LARGE: &str = "spineless";
const BROKEN: &str = "E0999";

struct Std {
    whole: Library,
    spared: Library,
    lines: usize,
}

fn std() -> &'static Std {
    static MADE: std::sync::OnceLock<Std> = std::sync::OnceLock::new();
    MADE.get_or_init(|| {
        let place = root().join("std");
        let whole = Library::build(Some(place.clone())).unwrap();
        let p = whole.checked.program();
        let all: Vec<DefId> = p.defs.ids().collect();
        let of_std = cuts(p, &whole.loaded.sources, &all);
        let blank = std_without(&place, &of_std);
        let spared = std_from(&blank, p);
        std::fs::remove_dir_all(&blank).unwrap();
        Std { whole, spared, lines: of_std.values().map(Vec::len).sum() }
    })
}

fn compare(folders: &[&str], least: (usize, usize)) {
    let Std { whole, spared, lines: of_std } = std();
    let (compared, lines, wrong) = (AtomicUsize::new(0), AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    let left_out: std::sync::Mutex<FxHashMap<String, usize>> = Default::default();
    let programs = programs(folders);
    let one = |file: &Path| -> Result<(), String> {
        let o = options(file);
        let (mut with, project) = check(whole, &o, Texts::default())?;
        prove(&mut with, &o, &project)?;
        let judge = |e: String| wrong.lock().unwrap().push(format!("{}: {e}", file.display()));
        let expected = match lowered(&with, &o) {
            Err(e) if e.contains(BROKEN) => return Ok(judge(e)),
            made => made?,
        };
        let p = with.known.program();
        let own: Vec<DefId> = p.defs.ids().skip(with.first).collect();
        let cuts = cuts(p, &with.loaded.sources, &own);
        lines.fetch_add(cuts.values().map(Vec::len).sum(), Ordering::Relaxed);
        let texts = with.loaded.sources.files.iter().filter_map(|f| Some((f.path.clone(), without(&f.text, cuts.get(&f.path)?).into()))).collect();
        let made = check(spared, &o, texts).and_then(|(mut m, _)| {
            copy_facts(p, m.known.program_mut(), own.into_iter())?;
            lowered(&m, &o)
        });
        match made {
            Ok(made) if made == expected => _ = compared.fetch_add(1, Ordering::Relaxed),
            Ok(made) => judge(first_difference(&expected, &made)),
            Err(e) => judge(e),
        }
        Ok(())
    };
    par_for(programs.len(), 1, |i| {
        if let Err(e) = one(&programs[i]) {
            *left_out.lock().unwrap().entry(e.chars().take(70).collect()).or_default() += 1;
        }
    });
    let wrong = wrong.into_inner().unwrap();
    let (compared, lines) = (compared.into_inner(), lines.into_inner());
    println!("{compared} programs with {lines} lines of proof, and {of_std} in std, are the same without them, {} differ; left out: {:#?}", wrong.len(), left_out.lock().unwrap());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(compared >= least.0 && lines >= least.1 && *of_std > 100, "only {compared} programs with {lines} lines of proof");
}

#[test]
fn what_the_prover_worked_out_is_what_each_system_holds() {
    let std = &std().whole;
    let hosted = Target { form: Form::Hosted, moves_tasks: true, ..Target::X64_LINUX };
    let targets = [Target::X64_LINUX, Target::A64_LINUX, Target::RV64_LINUX, Target::A64_MACOS, Target::X64_WINDOWS, Target::X64_FREEBSD, Target::A64_ANDROID, hosted];
    let (kept, wrong) = (AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    let programs: Vec<PathBuf> = programs(&["tests/run"]).into_iter().filter(|p| std::fs::read_to_string(p).unwrap().contains("const ")).collect();
    par_for(programs.len(), 1, |i| {
        let mut o = options(&programs[i]);
        let Ok((mut made, project)) = check(std, &o, Texts::default()) else { return };
        if prove(&mut made, &o, &project).is_err() {
            return;
        }
        let known = std::mem::take(&mut made.known.program_mut().worked_out);
        kept.fetch_add(known.len(), Ordering::Relaxed);
        for target in targets.into_iter().filter(|_| !known.is_empty()) {
            o.target = target;
            let Ok(fresh) = lowered(&made, &o) else { continue };
            made.known.program_mut().worked_out = known.clone();
            let used = lowered(&made, &o).unwrap();
            made.known.program_mut().worked_out.clear();
            if used != fresh {
                wrong.lock().unwrap().push(format!("{} for {}: {}", programs[i].display(), target.name(), first_difference(&used, &fresh).replace("proofs", "what the prover worked out")));
            }
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let kept = kept.into_inner();
    assert!(kept > 50, "the prover worked out only {kept} constants of {} programs", programs.len());
}

#[test]
fn a_proof_leaves_nothing_in_the_tests() {
    compare(&["tests/run", "tests/emit", "tests/prove", "tests/trusted", "tests/debug", "tests/std", "tests/packages", "tests/guide", "tests/programs"], (800, 100));
}

#[test]
fn a_proof_leaves_nothing_in_the_benchmarks() {
    compare(&["bench"], (100, 1));
}

#[test]
fn a_proof_leaves_nothing_in_the_examples() {
    let folders: Vec<String> = std::fs::read_dir(root().join("examples")).unwrap().flatten().map(|e| e.file_name().into_string().unwrap()).filter(|n| n != LARGE).map(|n| format!("examples/{n}")).collect();
    compare(&folders.iter().map(|f| f.as_str()).collect::<Vec<_>>(), (30, 50));
}

#[test]
#[ignore = "the proofs of the large example take minutes, for a machine with time"]
fn a_proof_leaves_nothing_in_the_large_example() {
    compare(&[&format!("examples/{LARGE}")], (2, 3_800));
}

fn written(proof_in_front: &str, proof_inside: &str) -> String {
    let mut text = format!(
        "struct Table {{ key: Vec<u32>, bit: Vec<u32>, rows: Vec<u64>, seen: u32 = 0 }}\n\nimpl Table {{\n    @inline\n    fn put(mut self, row: usize, id: u32)\n{proof_in_front}    {{\n{proof_inside}        let k = self.key[id as usize] as usize\n        self.rows[row] |= self.bit[k / 64] as u64\n        self.seen |= 1u32 << (id & 31)\n    }}\n}}\n\n"
    );
    let callers = 18;
    (0..callers).for_each(|k| text += &format!("@noinline\nfn f{k}(mut t: Table, n: u32) {{ t.put({}, n + {k}) }}\n", k % 4));
    text += "\nfn main()\n    needs Alloc, Out\n{\n    var t = Table { key: [], bit: [], rows: [] }\n    for i in 0..1000u32 { t.key.push(i) }\n    for i in 0..16u32 { t.bit.push(i) }\n    for _ in 0..4 { t.rows.push(0) }\n";
    (0..callers).for_each(|k| text += &format!("    f{k}(mut t, {})\n", 3 * k));
    text + "    Out.println(\"{t.rows[1]} {t.seen}\")\n}\n"
}

#[test]
fn a_function_is_copied_into_its_callers_whatever_is_proven_in_it() {
    let lines = |of: &dyn Fn(usize) -> String| (0..24).map(|k| of(k) + "\n").collect::<String>();
    let ghost = "        ghost let was = self\n".to_owned();
    let asserts = lines(&|k| format!("        assert id as u64 * {} <= {}", k + 3, (k as u64 + 3) * u32::MAX as u64));
    let requires = lines(&|k| format!("        requires row * row * (row + {k}) <= {}", 9 * (3 + k)));
    let ensures = lines(&|k| format!("        ensures id as u64 * {} <= {}", k + 3, (k as u64 + 3) * u32::MAX as u64));
    let folder = std::env::temp_dir().join(format!("dream-copied-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for (what, front, inside) in [("nothing", "", ""), ("a ghost let", "", &*ghost), ("asserts", "", &asserts), ("requires", &requires, ""), ("ensures", &ensures, "")] {
        let file = folder.join("table.dream");
        std::fs::write(&file, written(front, inside)).unwrap();
        let o = options(&file);
        let (mut made, project) = check(&std().whole, &o, Texts::default()).unwrap_or_else(|e| panic!("{what}: {e}"));
        prove(&mut made, &o, &project).unwrap_or_else(|e| panic!("{what}: {e}"));
        let mut module = module(&made, &o).unwrap();
        dream_opt::optimize(&mut module, &crate::generate::opt_options(&o));
        let left = module.decls.iter().zip(module.bodies.iter()).filter(|(d, b)| d.name.contains("Table.put") && b.is_some()).count();
        assert_eq!(left, 0, "with {what} `put` is called");
    }
    std::fs::remove_dir_all(&folder).unwrap();
}
