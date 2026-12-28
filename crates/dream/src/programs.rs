use crate::cli::Options;
use crate::driver::{Built, Whole, folder_of, store_of};
use crate::modules::{Loaded, Stamp, imports};
use crate::space::Merged;
use crate::timing::Timings;
use crate::{EXIT_FAILURE, diagnostics, fallback, fingerprint, foreign, own_program, process};
use dream_base::packages::Reach;
use dream_base::progress::{Busy, Counter, Work, counted};
use dream_base::system::{FORKS, leave};
use dream_ast::Sheet;
use dream_base::{BitSet, FileId, FxHashMap, FxHashSet, SourceMap, StrongHasher, Symbol, par};
use dream_obj::Os;
use dream_package::{Part, Workspace};
use dream_sema::PROOF;
use dream_store::{Kind, key};
use dream_thir::{DefId, DefKind, ImplOf, Program};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const FOLDER: &str = "build";

pub fn output(o: &Options, space: &Workspace, p: &Part) -> PathBuf {
    let has_twin = space.parts.iter().filter(|x| x.is_program() && x.name == p.name).count() > 1;
    let name = if has_twin { p.id().replace(['/', '\\'], "-") } else { p.name.clone() };
    let folder = folder(o, &space.root);
    match o.target.os {
        _ if o.target.is_wasm() => folder.join(name).with_added_extension("wasm"),
        Os::Windows => folder.join(name).with_added_extension("exe"),
        _ => folder.join(name),
    }
}

pub fn folder(o: &Options, root: &Path) -> PathBuf {
    let own = || {
        let all = folder_of(o, root).join(FOLDER);
        if o.target_given { all.join(o.target.name()) } else { all }
    };
    o.output.clone().unwrap_or_else(own)
}

pub struct Reached {
    pub files: Vec<(BitSet, Vec<usize>)>,
}
impl Reached {
    pub fn new(sources: &SourceMap, asts: &[Sheet], roots: &[usize]) -> Reached {
        let module = |i: usize| sources.files.get(asts[i].file.0.0 as usize).map(|f| &f.module[..]);
        let by_name: FxHashMap<&str, usize> = (0..asts.len()).filter_map(|i| Some((module(i)?, i))).collect();
        let next = par::par_map(asts.len(), 16, |i| {
            let Some(from) = module(i) else { return vec![] };
            let named = |path: Vec<&str>| {
                let Reach::Module(first) = sources.packages.reach(from, path[0]) else { return None };
                let whole = std::iter::once(&first[..]).chain(path[1..].iter().copied()).collect::<Vec<_>>();
                (1..=whole.len()).rev().find_map(|n| by_name.get(&whole[..n].join(".")[..]).copied())
            };
            imports(&asts[i], &asts[i].root).into_iter().filter_map(named).collect()
        });
        let proofs: Vec<Option<usize>> = (0..asts.len()).map(|i| by_name.get(&format!("{}{PROOF}", module(i)?)[..]).copied()).collect();
        let of_std: Vec<usize> = (0..asts.len()).filter(|i| module(*i).is_some_and(|m| m.starts_with("std."))).collect();
        let from = |root: &usize| {
            let mut seen = BitSet::new(asts.len());
            of_std.iter().for_each(|i| _ = seen.insert(*i));
            let (mut found, mut order) = (vec![*root], vec![]);
            while !found.is_empty() {
                found.retain(|i| seen.insert(*i));
                let more: Vec<usize> = found.iter().filter_map(|i| proofs[*i]).filter(|i| seen.insert(*i)).collect();
                found.extend(more);
                order.extend(&found);
                found = found.iter().flat_map(|i| &next[*i]).copied().collect();
            }
            (seen, order)
        };
        Reached { files: roots.iter().map(from).collect() }
    }
}

struct Job {
    main: Option<DefId>,
    files: BitSet,
    order: Vec<u32>,
    output: PathBuf,
    step: String,
    o: Options,
    key: Option<dream_base::Hash128>,
    size: usize,
}

impl Job {
    fn made(&self) -> Vec<Stamp> {
        [Stamp::of(&self.output)].into_iter().chain(crate::generate::made_with(&self.o, &self.output)).collect()
    }
}

fn bytes_of(stamps: &[Stamp]) -> Vec<u8> {
    stamps.iter().flat_map(fingerprint::bytes_of).collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ended {
    Made,
    MadeWithAMistake,
    Failed,
}
impl Ended {
    fn with(status: i32) -> Ended {
        match status {
            0 => Ended::Made,
            fallback::AFTER_A_MISTAKE => {
                fallback::note_a_mistake();
                Ended::MadeWithAMistake
            }
            _ => Ended::Failed,
        }
    }
}

pub struct Programs<'a> {
    pub o: &'a Options,
    pub merged: &'a Merged,
}

impl Programs<'_> {
    pub fn build(&self, program: &mut Program, loaded: &Loaded, first_file: usize, timings: &mut Timings) -> Result<Built, String> {
        if !self.merged.parts.iter().any(|p| p.is_program()) {
            return self.build_alone(program, loaded, first_file, timings);
        }
        let folder = folder(self.o, &self.merged.space.root);
        std::fs::create_dir_all(&folder).map_err(|e| format!("cannot make {}: {e}", folder.display()))?;
        own_program::alone_in(&folder, || self.build_alone(program, loaded, first_file, timings))
    }

    fn build_alone(&self, program: &mut Program, loaded: &Loaded, first_file: usize, timings: &mut Timings) -> Result<Built, String> {
        let sources = &loaded.sources;
        let (asts, jobs) = timings.phase("plan", || {
            let asts = as_they_are_now(loaded, first_file);
            let jobs = self.jobs(program, sources, &asts);
            (asts, jobs)
        });
        let store = || store_of(self.o, &self.merged.space.root);
        let known = store();
        let recorded = |j: &Job| known.as_ref()?.get(j.key?).map(<[u8]>::to_vec);
        let is_current = |j: &Job| j.output.is_file() && recorded(j) == Some(bytes_of(&j.made()));
        let (current, mut stale): (Vec<Job>, Vec<Job>) = jobs.into_iter().partition(is_current);
        stale.sort_by_key(|j| std::cmp::Reverse(j.size));
        for folder in stale.iter().filter_map(|j| j.output.parent()).collect::<BTreeSet<_>>() {
            std::fs::create_dir_all(folder).map_err(|e| format!("cannot make {}: {e}", folder.display()))?;
        }
        if !stale.is_empty() && FORKS {
            dream_base::kept::load_the_rest();
        }
        let ended = timings.phase("programs", || self.each(&stale, program, sources, &asts))?;
        timings.work(stale.len(), "programs");
        let mut written: Vec<Stamp> = current.iter().flat_map(Job::made).collect();
        if let Some(store) = store() {
            for (j, ended) in stale.iter().zip(&ended).filter(|x| *x.1 != Ended::Failed) {
                let made = j.made();
                if let Some(key) = j.key.filter(|_| *ended == Ended::Made) {
                    store.put(key, &bytes_of(&made));
                }
                written.extend(made);
            }
            crate::driver::keep(store, true);
        }
        let lost: Vec<String> = stale.iter().zip(&ended).filter(|x| *x.1 == Ended::Failed).map(|x| x.0.output.file_name().unwrap_or_default().display().to_string()).collect();
        if !lost.is_empty() {
            diagnostics::failure(&format!("{} not built: {}", if lost.len() == 1 { "a program was" } else { "programs were" }, lost.join(", ")));
            return Ok(Built::Counted(EXIT_FAILURE.into()));
        }
        diagnostics::release();
        self.tell(stale.len());
        Ok(Built::Programs(written))
    }

    pub fn tell(&self, built: usize) {
        let all = self.merged.parts.iter().filter(|p| p.is_program()).count();
        let count = |n: usize| if n == 1 { "1 program".to_owned() } else { format!("{n} programs") };
        let new = match built {
            0 => "nothing had changed".to_owned(),
            n if n == all => "built now".to_owned(),
            n => format!("{n} built now"),
        };
        match all {
            0 => println!("there is no program here: the packages were checked, and the programs that use them compile them"),
            _ => println!("{} in {}: {new}", count(all), folder(self.o, &self.merged.space.root).display()),
        }
    }

    fn jobs(&self, program: &Program, sources: &SourceMap, asts: &[Sheet]) -> Vec<Job> {
        let modules: BTreeMap<String, usize> = asts.iter().enumerate().filter_map(|(i, a)| Some((sources.files.get(a.file.0.0 as usize)?.module.clone(), i))).collect();
        let mains: BTreeMap<String, DefId> = program.mains.iter().map(|m| (program.path(program.module_of(*m)), *m)).collect();
        let parts: Vec<(&Part, Option<DefId>, usize)> = self.merged.parts.iter().filter(|p| p.is_program()).filter_map(|p| {
            let module = Merged::module_of(p);
            Some((p, mains.get(&module).copied(), *modules.get(&module)?))
        }).collect();
        let texts: Vec<(u64, u64, usize)> = par::par_map(asts.len(), 16, |i| {
            let Some(f) = sources.files.get(asts[i].file.0.0 as usize) else { return (0, 0, 0) };
            let h = StrongHasher::default().bytes(f.path.as_os_str().as_encoded_bytes()).str(&f.module).str(&f.text).finish();
            (h.0, h.1, f.text.len())
        });
        let reached = Reached::new(sources, asts, &parts.iter().map(|p| p.2).collect::<Vec<_>>());
        parts.into_iter().zip(reached.files).map(|((p, main, _), (files, order))| {
            let output = output(self.o, &self.merged.space, p);
            let o = Options { inputs: vec![self.merged.space.root.join(&p.file)], output: Some(output.clone()), systems: p.systems, ..self.o.clone() };
            let mut h = StrongHasher::default();
            files.iter().for_each(|f| _ = h.u64(texts[f].0).u64(texts[f].1));
            for s in foreign::stamps(&o, &sheets(asts, &files)) {
                h.bytes(&fingerprint::bytes_of(&s));
            }
            let members: BTreeSet<usize> = files.iter().filter_map(|f| sources.packages.number_of(&sources.files.get(asts[f].file.0.0 as usize)?.module)).collect();
            for m in members.into_iter().map(|m| &sources.packages.members[m]) {
                h.str(&m.global).str(&m.version).u64(m.gives_back as u64);
                m.files.stamps().iter().for_each(|s| _ = h.bytes(&fingerprint::bytes_of(s)));
            }
            let size = files.iter().map(|f| texts[f].2).sum();
            let key = fingerprint::build_key(&o, &o.inputs[0], &output).map(|k| key(Kind::Build, h.hash(k).finish()));
            Job { main, files, order: order.into_iter().map(|i| asts[i].file.0.0).collect(), output, step: p.path_to_name_it(), o, key, size }
        }).collect()
    }

    fn args_for(&self, j: &Job) -> Vec<OsString> {
        let inputs: Vec<_> = self.o.inputs.iter().map(|i| i.as_os_str()).collect();
        std::env::args_os().skip(1).filter(|a| !inputs.contains(&&a[..])).chain([self.merged.space.root.join(&j.step).into()]).collect()
    }

    fn each(&self, jobs: &[Job], program: &mut Program, sources: &SourceMap, asts: &[Sheet]) -> Result<Vec<Ended>, String> {
        if !FORKS {
            let mut all = vec![Ended::Failed; jobs.len()];
            crate::progress::stop();
            let compiler = std::env::current_exe().map_err(|e| format!("cannot find the compiler: {e}"))?;
            for (j, ended) in jobs.iter().zip(&mut all) {
                let status = own_program::tell_who_holds(std::process::Command::new(&compiler).args(self.args_for(j)).env(crate::space::STEP, &j.step).env(fallback::IS_ASKED, "1")).status().map_err(|e| format!("cannot start {}: {e}", compiler.display()))?;
                *ended = Ended::with(status.code().unwrap_or(EXIT_FAILURE.into()));
            }
            return Ok(all);
        }
        diagnostics::release();
        let at_once = par::threads().min(jobs.len()).max(1);
        let all = Work { names_all: true, ..Work::of(jobs.len(), "programs") };
        counted(all, &|j| jobs[j as usize].step.clone(), |count| self.each_apart(jobs, program, sources, asts, at_once, count))
    }

    fn each_apart(&self, jobs: &[Job], program: &mut Program, sources: &SourceMap, asts: &[Sheet], at_once: usize, count: &Counter) -> Result<Vec<Ended>, String> {
        let mut all = vec![Ended::Failed; jobs.len()];
        let mut running: Vec<Option<(i32, usize, Busy)>> = (0..at_once).map(|_| None).collect();
        let mut next = 0;
        while next < jobs.len() || running.iter().any(Option::is_some) {
            if next < jobs.len()
                && let Some(place) = running.iter().position(Option::is_none)
            {
                let child = par::with_the_room_of_helpers(par::fork_or_say).unwrap_or(-1);
                if child == 0 {
                    par::set_threads((par::threads() / at_once).max(1));
                    fallback::builds_a_part(self.args_for(&jobs[next]), &jobs[next].step);
                    leave(build_one(&jobs[next], program, sources, asts, self))
                }
                if child > 0 {
                    running[place] = Some((child, next, count.at_place(place, next as u32)));
                    next += 1;
                    continue;
                }
                if running.iter().all(Option::is_none) {
                    return Err("cannot start a process for a program".into());
                }
            }
            let Some((child, status)) = process::wait_for_any() else { return Err("a process that built a program is lost".into()) };
            let ended = running.iter_mut().find(|r| r.as_ref().is_some_and(|r| r.0 == child)).and_then(Option::take);
            if let Some((_, job, _)) = ended {
                all[job] = Ended::with(if status & 0x7f == 0 { status >> 8 & 0xff } else { EXIT_FAILURE.into() });
                if status & 0x7f != 0 {
                    crate::progress::tell(&format!("internal compiler error: the process that built {} was ended by signal {}\n", jobs[job].output.display(), status & 0x7f));
                }
            }
        }
        Ok(all)
    }
}

fn as_they_are_now(loaded: &Loaded, first_file: usize) -> Vec<Sheet> {
    let files = &loaded.sources.files;
    let (whole, parts) = loaded.asts.split_at(files.len().min(loaded.asts.len()));
    let edited: FxHashSet<FileId> = parts.iter().map(|a| a.file.0).collect();
    par::par_map(whole.len() - first_file, 16, |i| {
        let a = &whole[first_file + i];
        if edited.contains(&a.file.0) { dream_parse::parse_file(a.file.0, &files[a.file.0.0 as usize]).0.into() } else { a.clone() }
    })
}

fn sheets(asts: &[Sheet], files: &BitSet) -> Vec<Sheet> {
    files.iter().map(|f| asts[f].clone()).collect()
}

fn build_one(j: &Job, program: &mut Program, all_sources: &SourceMap, asts: &[Sheet], all: &Programs) -> i32 {
    let mut timings = Timings::start(false);
    let store = store_of(all.o, &all.merged.space.root);
    let made = (|| {
        let mut sources = all_sources.clone();
        let own: FxHashSet<u32> = j.files.iter().map(|f| asts[f].file.0.0).collect();
        narrow(program, j.main, &own.iter().map(|f| sources.files[*f as usize].module.clone()).collect());
        let loose: FxHashSet<u32> = asts.iter().map(|a| a.file.0.0).filter(|f| !sources.files[*f as usize].module.starts_with("std.")).collect();
        let files = Arc::make_mut(&mut sources.files);
        loose.difference(&own).for_each(|f| files[*f as usize].path = PathBuf::new());
        sources.order = (0..sources.files.len() as u32).filter(|f| !loose.contains(f)).chain(j.order.iter().copied()).collect();
        diagnostics::count_anew();
        sources.worlds = Default::default();
        let asts = sheets(asts, &j.files);
        let o = &foreign::formed(&j.o, &asts, &sources)?;
        crate::generate::check_target(o)?;
        let std_is_built_in = program.std_is_built_in;
        let loaded = &Loaded { sources: Default::default(), asts: vec![], diags: vec![], stamps: vec![], std_is_built_in };
        let whole = Whole { o, first_file: 0, tested: 0, loaded, store: store.as_ref(), output: &j.output, keep: false, shows_at_once: true, project: None, trails: None };
        let first = program.library.defs;
        whole.lower(program, Default::default(), &sources, first, &mut timings).map(|b| b.0)
    })();
    let is_made = matches!(made, Ok(Built::Program(_) | Built::Library(_)));
    diagnostics::release();
    if !is_made {
        diagnostics::summarize();
    }
    if let Err(e) = made {
        diagnostics::failure(&format!("{}: {e}", j.output.file_name().unwrap_or_default().display()));
    }
    std::mem::take(&mut { store }).into_iter().for_each(|s| _ = s.commit());
    if is_made { 0 } else { EXIT_FAILURE.into() }
}

pub fn narrow(p: &mut Program, main: Option<DefId>, modules: &FxHashSet<String>) {
    let library = p.library.defs;
    let all: Vec<DefId> = p.defs.ids().skip(library).filter(|d| p.defs[*d].kind == DefKind::Module && !p.is_std(*d)).collect();
    let others: FxHashSet<DefId> = all.iter().copied().filter(|d| !modules.contains(&p.path(*d))).collect();
    let is_other = |p: &Program, d: DefId| others.contains(&p.module_of(d));
    let gone: Vec<DefId> = p.impls.keys().copied().filter(|d| is_other(p, *d)).collect();
    let dead: FxHashSet<DefId> = gone.iter().copied().collect();
    for i in &gone {
        let listed = match p.impls[i].of {
            ImplOf::Trait(t) => p.impls_of_trait.get_mut(&t.def),
            ImplOf::Service(s, _) => p.impls_of_service.get_mut(&s),
            ImplOf::Inherent => None,
        };
        listed.into_iter().for_each(|l| l.retain(|d| !dead.contains(d)));
    }
    p.impls.remove_all(&gone);
    p.impl_index.values_mut().for_each(|l| l.retain(|d| !dead.contains(d)));
    p.impl_cache = Default::default();
    let functions: Vec<DefId> = p.fns.iter_from(p.library.fns).map(|f| *f.0).filter(|d| is_other(p, *d)).collect();
    p.fns.remove_all(&functions);
    let laws: Vec<DefId> = p.laws.keys().copied().filter(|d| is_other(p, *d)).collect();
    p.laws.remove_all(&laws);
    let lengths: Vec<_> = p.lengths.iter().copied().filter(|l| !is_other(p, l.0)).collect();
    p.lengths = lengths;
    p.trusting.retain(|m| !others.contains(m));
    (p.main, p.mains, p.tests) = (main, vec![], vec![]);
    (p.homes, p.worlds) = Default::default();
    let first = |m: &str| m.split('.').next().unwrap_or(m).to_owned();
    let reached: FxHashSet<String> = modules.iter().map(|m| first(m)).collect();
    for d in all {
        if p.defs[d].parent.is_none()
            && let Some((name, _)) = p.defs[d].name.as_str().split_once('@')
            && reached.contains(p.defs[d].name.as_str())
            && !reached.contains(name)
        {
            p.defs[d].name = Symbol::intern(name);
        }
    }
    p.rank_types(DefId(library as u32));
}
