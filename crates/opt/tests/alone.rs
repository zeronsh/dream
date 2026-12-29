use dream_cpu::Cpu;
use dream_interp::diff::*;
use dream_interp::fuzz::Case;
use dream_interp::narrow::narrowed;
use dream_ir::{FuncId, Function, Module};
use dream_opt::pm::Pass;
use dream_opt::{Opts, optimize, optimize_with, pass_named, pipeline};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

type Counts = BTreeMap<String, u64>;

const SOURCES: [Source; 11] = [Source::Turns, Source::Corners, Source::Programs, Source::Kernels, Source::Edges, Source::Guarded, Source::Rings, Source::Laws, Source::Arms, Source::Scanners, Source::Tangles];
const PROGRAMS: u64 = 150;
const CHANGES_OF_AN_ASKED_PASS: u64 = 4000;
const LEAST_FOR_ASKED_PASSES: Duration = Duration::from_secs(25);
const LONGEST_FOR_ASKED_PASSES: Duration = Duration::from_secs(50);

fn setting(name: &str) -> Option<u64> {
    std::env::var(name).ok().and_then(|s| s.parse().ok())
}

fn of_the_optimizer() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src")
}

fn passes_of(file: &str) -> Option<BTreeSet<String>> {
    let inside = file.strip_prefix("crates/opt/src/")?;
    let named = |path: PathBuf| -> BTreeSet<String> {
        let text = std::fs::read_to_string(path).unwrap_or_default();
        let names = text.split("Pass { name: \"").skip(1).filter_map(|rest| Some(rest.split_once('"')?.0.to_owned()));
        names.filter(|n| pass_named(n).is_some()).collect()
    };
    let own = named(of_the_optimizer().join(inside));
    let folder = inside.split_once('/').map(|f| f.0).filter(|f| *f != "ipo");
    let of_folder = || folder.map(|f| named(of_the_optimizer().join(f).join("mod.rs"))).unwrap_or_default();
    Some(if own.is_empty() { of_folder() } else { own }).filter(|p| !p.is_empty())
}

fn asked() -> Option<BTreeSet<String>> {
    if let Ok(names) = std::env::var("DREAM_FUZZ_PASS") {
        return Some(names.split(',').map(str::to_owned).collect());
    }
    let files = std::env::var("DREAM_TEST").ok()?;
    files.split(',').map(passes_of).collect::<Option<Vec<_>>>().map(|all| all.into_iter().flatten().collect())
}

struct Check {
    asked: Option<BTreeSet<String>>,
    counts: Mutex<Counts>,
    tidy: Vec<Pass>,
}
impl Check {
    fn is_asked(&self, pass: &str) -> bool {
        self.asked.as_ref().is_none_or(|a| a.contains(pass))
    }

    fn followed(&self, source: Source, c: &Case, opts: &Opts, change: &dyn Fn(&mut Module, &Opts)) -> Result<(), String> {
        let after_trap = if opts.traps_return { AfterTrap::MemoryIsSeen } else { AfterTrap::NobodyLooks };
        let step = |m: &Module, id: FuncId, pass: &str, before: &Function, after: &Function| {
            if !self.is_asked(pass) {
                return Ok(());
            }
            let [old, new] = [before, after].map(|f| {
                let mut m = m.clone();
                m.bodies[id] = Some(f.clone());
                m
            });
            *self.counts.lock().unwrap().entry(pass.to_owned()).or_default() += 1;
            source.compare_for(after_trap, &run(&old, c.entry, &c.mem, FUZZ_LIMITS), &new, c)
        };
        let opts = Opts { verify: true, validate: Some(&step), small: opts.small, traps_return: opts.traps_return, cpu: opts.cpu, ..Opts::from_env() };
        let mut after = c.module.clone();
        guarded("a pass", || change(&mut after, &opts))?;
        let old = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
        source.compare_for(after_trap, &old, &after, c).map_err(|e| format!("the whole program: {e}"))
    }

    fn every_way(&self, source: Source, c: &Case) -> Result<(), String> {
        if source.expected(c).is_err() {
            return Ok(());
        }
        *self.counts.lock().unwrap().entry("programs".into()).or_default() += 1;
        for (small, traps_return) in [(false, false), (true, true)] {
            self.followed(source, c, &Opts { small, traps_return, ..Opts::from_env() }, &|m, opts| drop(optimize(m, opts)))?;
        }
        let narrow = Case { module: narrowed(c.module.clone()), ..c.clone() };
        if source.expected(&narrow).is_ok() {
            self.followed(source, &narrow, &Opts { cpu: Cpu::named("wasm").unwrap(), ..Opts::from_env() }, &|m, opts| drop(optimize(m, opts)))?;
        }
        let mut tidied = c.clone();
        optimize_with(&mut tidied.module, &Opts { verify: true, ..Opts::default() }, &self.tidy);
        for pass in pipeline::ALL.iter().filter(|p| self.is_asked(p.name)) {
            for c in [c, &tidied] {
                self.followed(source, c, &Opts::from_env(), &|m, opts| drop(optimize_with(m, opts, &[*pass, *pass])))?;
            }
        }
        Ok(())
    }

    fn has_enough(&self) -> bool {
        let counts = self.counts.lock().unwrap();
        self.asked.iter().flatten().all(|p| counts.get(p).is_some_and(|n| *n >= CHANGES_OF_AN_ASKED_PASS))
    }
}

#[test]
fn every_change_of_every_pass_keeps_the_meaning() {
    let check = Check { asked: asked(), counts: Mutex::default(), tidy: ["promote", "simplify", "clean-cfg"].map(|n| pass_named(n).unwrap()).to_vec() };
    let (from, programs) = (setting("DREAM_FUZZ_FROM").unwrap_or(0), setting("DREAM_FUZZ"));
    let only = std::env::var("DREAM_FUZZ_SOURCE").ok();
    let mut sources: Vec<Source> = SOURCES.into_iter().filter(|s| only.as_ref().is_none_or(|o| format!("{s:?}") == *o)).collect();
    let mut wrong = vec![];
    let start = Instant::now();
    let mut next = from;
    for round in 0.. {
        let mut gains = vec![];
        let most = if round == 0 { PROGRAMS } else { 4 * PROGRAMS };
        for source in &sources {
            let count = programs.unwrap_or(if *source == Source::Tangles { most / 3 } else { most });
            let begun = Instant::now();
            let before = check.counts.lock().unwrap().clone();
            let c = Campaign { reduce: setting("DREAM_FUZZ_REDUCE") != Some(0), ..Campaign::of(*source, next, count) };
            wrong.extend(c.run(&|c| check.every_way(*source, c)).into_iter().map(|f| format!("{source:?} {f}")));
            let now = check.counts.lock().unwrap();
            let gain = |p: &String| now.get(p).unwrap_or(&0) - before.get(p).unwrap_or(&0);
            gains.push(check.asked.iter().flatten().map(|p| gain(p) as f64 / begun.elapsed().as_secs_f64()).collect::<Vec<_>>());
            println!("{source:?}: {}", now.iter().map(|(p, n)| (p, n - before.get(p).unwrap_or(&0))).filter(|x| x.1 > 0).map(|(p, n)| format!("{p} {n}")).collect::<Vec<_>>().join(", "));
        }
        if !wrong.is_empty() || programs.is_some() || check.asked.is_none() || check.has_enough() && start.elapsed() > LEAST_FOR_ASKED_PASSES || start.elapsed() > LONGEST_FOR_ASKED_PASSES {
            break;
        }
        next += most;
        let best = |k: usize| gains.iter().map(|g| g[k]).fold(0.0, f64::max);
        let is_fruitful = |gains: &Vec<f64>| gains.iter().enumerate().any(|(k, g)| *g > 0.0 && *g * 8.0 >= best(k));
        let mut fruitful = gains.iter().map(is_fruitful);
        sources.retain(|s| fruitful.next().unwrap() || *s == Source::Turns);
        if sources.is_empty() {
            break;
        }
    }
    let counts = check.counts.lock().unwrap();
    println!("changes that were looked at: {}", counts.iter().map(|(p, n)| format!("{p} {n}")).collect::<Vec<_>>().join(", "));
    let never: Vec<&str> = pipeline::ALL.iter().map(|p| p.name).filter(|n| check.is_asked(n) && !counts.contains_key(*n)).collect();
    println!("passes that changed nothing: {never:?}");
    assert!(wrong.is_empty(), "{} wrong\n\n{}", wrong.len(), wrong.join("\n\n"));
}

#[test]
fn a_file_of_the_optimizer_says_which_passes_it_changes() {
    let of = |file: &str| passes_of(file).map(|p| p.into_iter().collect::<Vec<_>>());
    assert_eq!(of("crates/opt/src/skips.rs"), Some(vec!["skip-loops".into()]));
    assert_eq!(of("crates/opt/src/simplify/rules.rs"), Some(vec!["simplify".into(), "simplify-late".into()]));
    assert!(of("crates/opt/src/loops/bounds.rs").unwrap().contains(&"loops".into()));
    assert!(["crates/opt/src/edit.rs", "crates/opt/src/pipeline.rs", "crates/opt/src/ipo/merge.rs", "crates/ir/src/lib.rs"].iter().all(|f| of(f).is_none()));
}
