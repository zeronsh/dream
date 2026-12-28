use crate::cli::Engine;
use crate::fallback;
use dream_base::{BitSet, StableHasher};
use dream_base::crash::within;
use dream_base::par::par_map;
use dream_base::progress::{Work, counted};
use dream_cpu::{Cpu, CpuName};
use dream_ir::{FuncId, Function, Module};
use dream_obj::{Arch, Form, Target};
use dream_opt::Kept;
use dream_opt::ipo::CallGraph;
use dream_opt::ipo::schedule::{bottom_up, bottom_up_some};
use dream_opt::kept::Again;
use dream_store::{FunctionKey, Store, decode_code, encode_code};
use dream_validate::{Machine, Report};
use dream_x64::obj::Code;
use std::sync::OnceLock;

const FUNCTIONS_PER_TASK: usize = 8;

pub fn is_before_avx(target: Target, cpu: CpuName) -> bool {
    cpu.is_before_avx() && target.arch == Arch::X64 && !target.is_wasm()
}

fn name_of(module: &Module, f: u32) -> String {
    module.decls[FuncId(f)].name.to_string()
}

pub fn compile(module: &Module, target: Target, engine: Engine, cpu: CpuName, small: bool, store: Option<&Store>) -> Result<Vec<Option<Code>>, String> {
    let is_before_avx = is_before_avx(target, cpu);
    match engine {
        Engine::Fast => Ok(counted(Work::of(module.bodies.len(), "functions"), &|f| name_of(module, f), |count| {
            par_map(module.bodies.len(), FUNCTIONS_PER_TASK, |i| {
                let _busy = count.at(i as u32);
                let id = FuncId(i as u32);
                module.bodies[id].as_ref().map(|f| dream_fast::compile_on(target, is_before_avx, module, id, f))
            })
        })),
        Engine::Optimizing => {
            let cpu = cpu.get();
            let plain = plain_functions(module, cpu);
            Ok(callees_first(module, |id, f, clobbers| {
                if plain.as_ref().is_some_and(|p| p.contains(id.0 as usize)) {
                    let _within = within(&module.decls[id].name, "plain");
                    return dream_fast::compile_on(target, is_before_avx, module, id, f);
                }
                let cx = dream_codegen::Ctx { clobbers, cpu, small, target, check: dream_opt::checks_itself(), ..Default::default() };
                cached(module, id, f, tuned_for(target, cpu, small), store, clobbers, || dream_codegen::compile(module, id, f, &cx))
            }))
        }
        Engine::Interpreter => Err("the interpreter does not produce code".into()),
    }
}

fn plain_functions(module: &Module, cpu: &Cpu) -> Option<BitSet> {
    if !fallback::has_plain_functions() || !cpu.has_vectors() {
        return None;
    }
    let mut without_vectors = BitSet::new(module.decls.len());
    let mut work: Vec<FuncId> = module.decls.iter_enumerated().filter(|(_, d)| d.attrs.scalar).map(|d| d.0).collect();
    while let Some(f) = work.pop() {
        if without_vectors.insert(f.0 as usize) {
            work.extend(module.bodies[f].iter().flat_map(|f| dream_opt::ipo::graph::scan(f).calls).map(FuncId));
        }
    }
    let mut plain = BitSet::new(module.decls.len());
    module.decls.iter().enumerate().filter(|(i, d)| fallback::is_plain(&d.name) && !without_vectors.contains(*i)).for_each(|(i, _)| _ = plain.insert(i));
    Some(plain)
}

pub fn keep_promises(module: &Module, target: Target, engine: Engine, code: &[Option<Code>]) -> Result<(), String> {
    if engine != Engine::Optimizing {
        return Ok(());
    }
    let vectors = dream_codegen::vectors_of(target.arch);
    let broken = module.decls.iter().zip(code).find(|(d, c)| d.attrs.scalar && c.as_ref().is_some_and(|c| c.clobbers & vectors != 0));
    match broken {
        Some((d, _)) => Err(format!("`{}` is `@without_vectors`, but it works with floating point numbers or vectors, or calls something that does", d.name)),
        None => Ok(()),
    }
}

pub fn validate(module: &Module, target: Target, engine: Engine, cpu: &Cpu, code: &[Option<Code>]) -> Result<Report, String> {
    let report = Report::default();
    let cx = dream_codegen::Ctx { cpu, ..Default::default() };
    let expand = |f: &Function| dream_codegen::expand(f, &cx);
    let before_avx = target.arch == Arch::X64 && !cpu.has_avx();
    let expand_fast = |f: &Function| dream_fast::expand(f, before_avx);
    let (name, expand): (_, Option<dream_validate::Expand>) = match engine {
        Engine::Optimizing => ("optimizing", Some(&expand)),
        _ => ("fast", Some(&expand_fast)),
    };
    let halved = before_avx.then(|| module.halved_to(16));
    let machine = Machine { m: module, code, helpers: &dream_fast::helpers(before_avx), expand, system: target.os, halved: halved.as_ref() };
    let check = |i: usize| machine.check(&report, name, FuncId(i as u32)).err();
    let checked = counted(Work::of(module.bodies.len(), "functions"), &|f| name_of(module, f), |count| {
        par_map(module.bodies.len(), 1, |i| {
            let _busy = count.at(i as u32);
            check(i)
        })
    });
    let failures: Vec<String> = checked.into_iter().flatten().collect();
    if failures.is_empty() { Ok(report) } else { Err(format!("{report}\nthe generated code is wrong\n{}", failures.join("\n"))) }
}

pub fn compile_again(module: &Module, target: Target, cpu: CpuName, functions: &[(FuncId, Function)]) -> Vec<Code> {
    par_map(functions.len(), FUNCTIONS_PER_TASK, |i| dream_fast::compile_on(target, is_before_avx(target, cpu), module, functions[i].0, &functions[i].1))
}

pub fn optimized_again(module: &Module, kept: &Kept, again: &Again, code: &mut Vec<Option<Code>>, target: Target, cpu: &Cpu, small: bool) -> Vec<FuncId> {
    let n = module.decls.len();
    code.resize_with(n, || None);
    let old = &*code;
    let done: Vec<OnceLock<Option<Code>>> = (0..n).map(|_| OnceLock::new()).collect();
    let before = |f: FuncId| old[f.0 as usize].as_ref().map(|c| c.clobbers);
    let clobbers = |f: FuncId| match done[f.0 as usize].get()? {
        Some(c) => Some(c.clobbers),
        None => before(f),
    };
    let Again { finished, places, resigned, .. } = again;
    let components = again.components();
    let same_input = |i: usize| kept.finished().get(i) == Some(&finished[i]) && kept.places().get(i) == Some(&places[i]) && old[i].is_some();
    let mut may_change = BitSet::new(n);
    let mut wanted = BitSet::new(components.len());
    for c in 0..components.len() {
        let members = components.members(c);
        let calls_changed = |f: &FuncId| kept.calls(finished[f.0 as usize]).iter().any(|g| may_change.contains(*g as usize) || resigned.contains(*g as usize));
        if members.iter().any(|f| !same_input(f.0 as usize) || resigned.contains(f.0 as usize) || calls_changed(f)) {
            wanted.insert(c);
            members.iter().for_each(|f| _ = may_change.insert(f.0 as usize));
        } else {
            members.iter().for_each(|f| _ = done[f.0 as usize].set(None));
        }
    }
    let work = Work::of(wanted.iter().map(|c| components.members(c).len()).sum(), "functions");
    counted(work, &|f| name_of(module, f), |count| bottom_up_some(components, &wanted, |c| {
        let mut anew = false;
        for &id in components.members(c) {
            let i = id.0 as usize;
            let same = |g: FuncId| !resigned.contains(g.0 as usize) && (components.members(c).contains(&g) || clobbers(g) == before(g));
            if !anew && same_input(i) && !resigned.contains(i) && kept.calls(finished[i]).iter().all(|g| same(FuncId(*g))) {
                let _ = done[i].set(None);
                continue;
            }
            anew = true;
            let _busy = count.at(id.0);
            let cx = dream_codegen::Ctx { clobbers: &clobbers, cpu, small, target, ..Default::default() };
            let _ = done[i].set(Some(dream_codegen::compile(module, id, kept.body(finished[i]), &cx)));
        }
    }));
    let mut changed = vec![];
    for (i, d) in done.into_iter().enumerate() {
        match d.into_inner() {
            Some(Some(c)) => {
                code[i] = Some(c);
                changed.push(FuncId(i as u32));
            }
            Some(None) => {}
            None => _ = std::mem::ManuallyDrop::new(code[i].take()),
        }
    }
    changed
}

fn callees_first(module: &Module, generate: impl Fn(FuncId, &Function, &(dyn Fn(FuncId) -> Option<u64> + Sync)) -> Code + Sync) -> Vec<Option<Code>> {
    let components = CallGraph::build(module).components();
    let done: Vec<OnceLock<Code>> = (0..module.bodies.len()).map(|_| OnceLock::new()).collect();
    let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(OnceLock::get).map(|c| c.clobbers);
    let all = Work::of(module.bodies.iter().flatten().count(), "functions");
    counted(all, &|f| name_of(module, f), |count| bottom_up(&components, |f| module.bodies[f].as_ref().map_or(0, |f| f.insts.len()), |c| {
        for &id in components.members(c) {
            let _busy = count.at(id.0);
            let f = module.bodies[id].as_ref().expect("components list functions with bodies");
            let first = done[id.0 as usize].set(generate(id, f, &clobbers));
            assert!(first.is_ok(), "a function is in one component");
        }
    }));
    done.into_iter().map(OnceLock::into_inner).collect()
}

fn tuned_for(target: Target, cpu: &Cpu, small: bool) -> u64 {
    let mut h = StableHasher::default();
    h.u64(Engine::Optimizing as u64).str(target.name()).str(&cpu.name);
    if small {
        h.str("small");
    }
    if target.form != Form::Static {
        h.u64(target.form as u64);
    }
    h.finish().0
}

fn cached(module: &Module, id: FuncId, f: &Function, tuned_for: u64, store: Option<&Store>, clobbers: &(dyn Fn(FuncId) -> Option<u64> + Sync), generate: impl FnOnce() -> Code) -> Code {
    let Some(store) = store else { return generate() };
    let key = FunctionKey::new(module, f, tuned_for, &module.decls[id].given, |callee| clobbers(callee).unwrap_or(u64::MAX));
    if let Some(code) = store.get(key.key).and_then(|data| decode_code(data, &key)) {
        return code;
    }
    let code = generate();
    if let Some(data) = encode_code(&code, &key) {
        store.put(key.key, &data);
    }
    code
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callers_see_what_their_callees_really_change() {
        let module = dream_ir::parse::parse_module(
            "func @top() export {\nb0:\n  call @middle()\n  call @loop_a()\n  ret\n}\nfunc @middle() {\nb0:\n  call @leaf()\n  ret\n}\nfunc @leaf() {\nb0:\n  ret\n}\nfunc @loop_a() {\nb0:\n  call @loop_b()\n  ret\n}\nfunc @loop_b() {\nb0:\n  call @loop_a()\n  ret\n}\n",
        )
        .unwrap();
        let id = |name: &str| module.decls.ids().find(|f| &*module.decls[*f].name == name).unwrap();
        let own = |f: FuncId| 1u64 << f.0;
        const UNKNOWN: u64 = 1 << 63;
        let callees = [(id("top"), vec![id("middle"), id("loop_a")]), (id("middle"), vec![id("leaf")]), (id("leaf"), vec![]), (id("loop_a"), vec![id("loop_b")]), (id("loop_b"), vec![id("loop_a")])];
        for _ in 0..50 {
            let code = callees_first(&module, |f, _, clobbers| {
                let below = &callees.iter().find(|c| c.0 == f).unwrap().1;
                Code { clobbers: below.iter().fold(own(f), |all, c| all | clobbers(*c).unwrap_or(UNKNOWN)), ..Code::default() }
            });
            let of = |name: &str| code[id(name).0 as usize].as_ref().unwrap().clobbers;
            assert_eq!(of("leaf"), own(id("leaf")));
            assert_eq!(of("middle"), own(id("middle")) | of("leaf"));
            assert_eq!(of("loop_b"), UNKNOWN | own(id("loop_b")));
            assert_eq!(of("loop_a"), of("loop_b") | own(id("loop_a")));
            assert_eq!(of("top"), own(id("top")) | of("middle") | of("loop_a"));
        }
    }
}
