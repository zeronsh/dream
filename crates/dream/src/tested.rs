use crate::cli::{Engine, Options};
use crate::driver::cache_of;
use crate::modules::Stamp;
use crate::{debugger, fingerprint, process};
use dream_base::{BitSet, FxHashMap, Hash128, StableHasher, par::par_map};
use dream_ir::{FuncId, GlobalId, Module, Sym};
use dream_lower::Test;
use dream_obj::{Code, EXTERN_PREFIX, RelocTarget};
use dream_store::{Kind, Store, key};
use dream_thir::{Program, TyKind};
use std::io::{Read as _, Seek as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::OnceLock;

const RESULTS_FILE: i32 = 201;
const PASSED: u8 = 2;
const HARMLESS: [&str; 3] = ["std.alloc.Alloc", "std.io.Out", "std.io.Err"];
const WITHOUT_A_TRACE: [&str; 12] = ["alloc", "cells", "cores", "crew", "fuzz", "io", "leaks", "line", "lock", "rt", "sync", "thread"];
const ASKS_THE_MACHINE: [&str; 4] = ["rt.args", "rt.env_block", "rt.cpu_count", "thread.most_workers"];

fn place(program: &Path) -> PathBuf {
    program.with_added_extension("tests")
}

pub fn knows(o: &Options) -> bool {
    o.engine == Engine::Fast && !o.target.is_wasm() && !(o.fuzz || o.orders || o.coverage || o.count_checks || o.no_run) && o.trace.is_empty()
}

pub fn note(o: &Options, program: &Program, tests: &[Test], module: &Module, code: &[Option<Code>], made: &Stamp) -> Result<(), String> {
    if !knows(o) {
        return Ok(());
    }
    let reached = Reached { module, code, touching: touching(module, code), functions: (0..code.len()).map(|_| OnceLock::new()).collect(), globals: (0..module.globals.len()).map(|_| OnceLock::new()).collect() };
    let keys = par_map(tests.len(), 8, |i| {
        let Test { def, functions } = &tests[i];
        let is_harmless = program.sig(*def).needs.iter().all(|n| matches!(n.kind(), TyKind::Service(s, _) if HARMLESS.contains(&&program.path(s)[..])));
        if is_harmless && !functions.is_empty() { reached.by(functions) } else { None }
    });
    let mut data = fingerprint::bytes_of(made);
    let len = data.len() as u64;
    data.splice(0..0, len.to_le_bytes());
    keys.iter().map(|k| k.unwrap_or_default()).for_each(|k| data.extend([k.0, k.1].map(u64::to_le_bytes).concat()));
    let file = place(&made.path);
    std::fs::write(&file, data).map_err(|e| format!("cannot write {}: {e}", file.display()))
}

fn touching(module: &Module, code: &[Option<Code>]) -> BitSet {
    let of_std = |f: usize| module.decls[FuncId(f as u32)].name.strip_prefix("std.");
    let is_quiet = |f: usize| of_std(f).is_some_and(|n| WITHOUT_A_TRACE.contains(&n.split('.').next().unwrap_or(n)));
    let is_a_way_out = |f: usize| of_std(f).is_some_and(|n| n.split('.').nth(1).and_then(|n| n.strip_prefix("Os")).is_some_and(|n| n.starts_with(|c: char| c.is_ascii_uppercase())));
    let asks_the_machine = |f: usize| of_std(f).is_some_and(|n| ASKS_THE_MACHINE.contains(&n));
    let is_made = |f: usize| code.get(f).is_some_and(Option::is_some);
    let targets = |c: &Code| c.relocs.iter().chain(&c.rodata_relocs).filter_map(|r| if let RelocTarget::Sym(s) = r.target { Some(s) } else { None }).collect::<Vec<_>>();
    let functions = module.decls.len();
    let number = |s: Sym| match s {
        Sym::Func(f) => f.0 as usize,
        Sym::Global(g) => functions + g.0 as usize,
    };
    let mut found = BitSet::new(functions + module.globals.len());
    let mut from: Vec<Vec<u32>> = vec![vec![]; functions + module.globals.len()];
    for (f, c) in code.iter().enumerate().filter_map(|(f, c)| Some((f, c.as_ref()?))) {
        let all = targets(c);
        let leaves = |s: &Sym| matches!(s, Sym::Func(g) if !is_made(g.0 as usize) && (of_std(f).is_none() || module.decls[*g].name.starts_with(EXTERN_PREFIX)));
        if asks_the_machine(f) || !is_quiet(f) && (c.looks_outside || is_a_way_out(f) || all.iter().any(leaves)) {
            found.insert(f);
        }
        all.into_iter().filter(|s| !is_quiet(f) || matches!(s, Sym::Global(_)) || matches!(s, Sym::Func(g) if of_std(g.0 as usize).is_none())).for_each(|s| from[number(s)].push(f as u32));
    }
    for (g, x) in module.globals.iter_enumerated() {
        x.relocs.iter().for_each(|r| from[number(r.1)].push((functions + g.0 as usize) as u32));
    }
    let mut open: Vec<usize> = found.iter().collect();
    while let Some(x) = open.pop() {
        open.extend(from[x].iter().map(|f| *f as usize).filter(|f| found.insert(*f)));
    }
    found
}

struct Reached<'a> {
    module: &'a Module,
    code: &'a [Option<Code>],
    touching: BitSet,
    functions: Vec<OnceLock<Option<Hash128>>>,
    globals: Vec<OnceLock<Hash128>>,
}
impl Reached<'_> {
    fn is_made(&self, f: FuncId) -> bool {
        self.code.get(f.0 as usize).is_some_and(Option::is_some)
    }
    fn function(&self, f: FuncId) -> Option<Hash128> {
        *self.functions.get(f.0 as usize)?.get_or_init(|| {
            let code = self.code[f.0 as usize].as_ref()?;
            let mut h = StableHasher::default();
            h.bytes(&code.bytes).bytes(&code.rodata);
            for r in code.relocs.iter().chain(&code.rodata_relocs) {
                h.u64(r.offset as u64 | (r.kind as u64) << 32).u64(r.addend as u64);
                match r.target {
                    RelocTarget::Rodata(at) => h.u64(at as u64),
                    RelocTarget::Code(at) => h.u64(at as u64 | 1 << 32),
                    RelocTarget::Sym(_) => h.u64(1 << 33),
                    RelocTarget::ThreadSlot => h.u64(1 << 34),
                    RelocTarget::TrapOfLibrary => h.u64(1 << 35),
                };
            }
            Some(h.finish())
        })
    }
    fn global(&self, g: GlobalId) -> Hash128 {
        *self.globals[g.0 as usize].get_or_init(|| {
            let g = &self.module.globals[g];
            let mut h = StableHasher::default();
            h.bytes(&g.data).u64(g.zeroed).u64(g.align_log2 as u64 | (g.writable as u64) << 8);
            g.relocs.iter().for_each(|r| _ = h.u64(r.0 as u64).u64(r.2 as u64));
            h.finish()
        })
    }
    fn by(&self, roots: &[FuncId]) -> Option<Hash128> {
        if roots.iter().any(|f| self.touching.contains(f.0 as usize)) {
            return None;
        }
        let mut h = StableHasher::default();
        let mut open: Vec<Sym> = roots.iter().map(|f| Sym::Func(*f)).collect();
        let mut seen: FxHashMap<Sym, u32> = open.iter().copied().zip(0..).collect();
        let mut at = 0;
        while let Some(s) = open.get(at).copied() {
            at += 1;
            let mut goes = |to: Sym| {
                let next = seen.len() as u32;
                h.u32(*seen.entry(to).or_insert_with(|| {
                    open.push(to);
                    next
                }));
            };
            let own = match s {
                Sym::Func(f) if !self.is_made(f) => {
                    let mut own = StableHasher::default();
                    own.str(&self.module.decls[f].name);
                    own.finish()
                }
                Sym::Func(f) => {
                    let code = self.code.get(f.0 as usize)?.as_ref()?;
                    code.relocs.iter().chain(&code.rodata_relocs).for_each(|r| if let RelocTarget::Sym(to) = r.target { goes(to) });
                    self.function(f)?
                }
                Sym::Global(g) => {
                    self.module.globals[g].relocs.iter().for_each(|r| goes(r.1));
                    self.global(g)
                }
            };
            h.hash(own);
        }
        Some(h.finish())
    }
}

fn of_the_corpus() -> Hash128 {
    let mut found: Vec<(PathBuf, Vec<u8>)> = vec![];
    let mut open: Vec<PathBuf> = std::env::var_os("DREAM_CORPUS").map(PathBuf::from).into_iter().collect();
    while let Some(folder) = open.pop() {
        for x in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            if x.path().is_dir() { open.push(x.path()) } else { found.push((x.path(), fingerprint::bytes_of(&Stamp::of(&x.path())))) }
        }
    }
    found.sort_unstable();
    let mut h = StableHasher::default();
    found.iter().for_each(|f| _ = h.bytes(&f.1));
    h.finish()
}

pub struct Results {
    store: Store,
    keys: Vec<Hash128>,
    file: Option<std::fs::File>,
}

pub fn run(o: &Options, home: &Path, program: &Path) -> Result<ExitCode, String> {
    let results = if knows(o) && o.program_args.is_empty() && o.chance.is_empty() { Results::expected(o, home, program) } else { None };
    let Some(results) = results else { return debugger::run(o, program) };
    let ended = if debugger::watches(o) {
        debugger::run(o, program)?
    } else {
        let status = process::when_written(|| process::command(program, &o.program_args).status()).map_err(|e| format!("cannot run {}: {e}", program.display()))?;
        ExitCode::from(status.code().unwrap_or(1) as u8)
    };
    results.keep(ended == ExitCode::SUCCESS)?;
    Ok(ended)
}

impl Results {
    fn expected(o: &Options, home: &Path, program: &Path) -> Option<Results> {
        let data = std::fs::read(place(program)).ok()?;
        let (len, rest) = data.split_at_checked(8)?;
        let (made, keys) = rest.split_at_checked(u64::from_le_bytes(len.try_into().ok()?) as usize)?;
        if made != fingerprint::bytes_of(&Stamp::of(program)) {
            return None;
        }
        let store = Store::open(cache_of(o, home)?.join("store"), dream_store::compiler_identity()?);
        let corpus = of_the_corpus();
        let mix = |k: &[u8; 16]| {
            let [a, b] = [&k[..8], &k[8..]].map(|x| u64::from_le_bytes(x.try_into().expect("eight bytes")));
            if a | b == 0 { Hash128::default() } else { key(Kind::Test, StableHasher::default().u64(a).u64(b).hash(corpus).finish()) }
        };
        let keys: Vec<Hash128> = keys.as_chunks::<16>().0.iter().map(mix).collect();
        let is_held = |k: &Hash128| !o.again && *k != Hash128::default() && store.get(*k).is_some();
        let held: String = keys.iter().map(|k| if is_held(k) { '1' } else { '0' }).collect();
        unsafe {
            if held.contains('1') && held.len() < 1 << 16 {
                std::env::set_var("DREAM_UNCHANGED", held);
            }
            std::env::set_var("DREAM_TESTED", "1");
        }
        let file = process::put_aside("").ok().filter(|f| process::give_file(f, RESULTS_FILE).is_ok());
        if file.is_none() {
            unsafe { std::env::remove_var("DREAM_TESTED") };
        }
        Some(Results { store, keys, file })
    }
    fn keep(mut self, all_passed: bool) -> Result<(), String> {
        let mut states = vec![];
        if let Some(file) = &mut self.file {
            file.rewind().and_then(|()| file.read_to_end(&mut states)).map_err(|e| format!("cannot read which tests passed: {e}"))?;
        }
        let has_passed = |i: usize| if self.file.is_some() { states.get(i) == Some(&PASSED) } else { all_passed };
        let passed: Vec<Hash128> = self.keys.iter().enumerate().filter(|(i, k)| **k != Hash128::default() && has_passed(*i)).map(|(_, k)| *k).collect();
        passed.iter().filter(|k| self.store.get(**k).is_none()).for_each(|k| self.store.put(*k, &[1]));
        self.store.commit().map_err(|e| format!("cannot write the definition store: {e}"))
    }
}
