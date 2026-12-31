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
use dream_opt::ipo::graph::{CallGraph, Links, scan};
use dream_opt::ipo::schedule::{bottom_up_begun, bottom_up_some};
use dream_opt::kept::Again;
use dream_store::{FunctionKey, Store, decode_code, encode_code};
use dream_validate::{Machine, Report};
use dream_x64::obj::Code;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

const FUNCTIONS_PER_TASK: usize = 8;
const VALUES_OF_A_BLOCK: usize = 2;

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
            let is_plain = |id: FuncId| plain.as_ref().is_some_and(|p| p.contains(id.0 as usize));
            let tuned_for = tuned_for(target, cpu, small);
            let (found, made) = (AtomicUsize::new(0), AtomicUsize::new(0));
            let begin = |id: FuncId, f: &Function| {
                let is_wanted = !is_plain(id) && found.load(Relaxed) <= made.load(Relaxed);
                is_wanted.then(|| dream_codegen::ahead(module, id, f, &dream_codegen::Ctx { cpu, small, target, ..Default::default() })).flatten()
            };
            Ok(callees_first(module, begin, |id, f, begun, clobbers, tell| {
                if is_plain(id) {
                    let _within = within(&module.decls[id].name, "plain");
                    return dream_fast::compile_on(target, is_before_avx, module, id, f);
                }
                let cx = dream_codegen::Ctx { clobbers, tell, cpu, small, target, check: dream_opt::checks_itself(), ..Default::default() };
                cached(module, id, f, tuned_for, store, clobbers, |was_found| {
                    if was_found {
                        found.fetch_add(1, Relaxed);
                        return None;
                    }
                    made.fetch_add(1, Relaxed);
                    Some(dream_codegen::compile_begun(module, id, f, &cx, begun))
                })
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

pub fn follow(module: &Module, target: Target, engine: Engine, cpu: &Cpu, code: &[Option<Code>]) -> Result<(), String> {
    let vectors = dream_follow::Vectors::passed_by(target, cpu, engine != Engine::Optimizing);
    let told = dream_follow::program(module, code, target, vectors, true);
    match &told.wrong[..] {
        [] => Ok(()),
        wrong => Err(format!("the generated code is wrong\n{}", wrong.iter().map(|(f, why)| format!("@{} {why}", module.decls[*f].name)).collect::<Vec<_>>().join("\n"))),
    }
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

fn callees_first<B: Send>(module: &Module, begin: impl Fn(FuncId, &Function) -> Option<B> + Sync, generate: impl Fn(FuncId, &Function, Option<B>, &(dyn Fn(FuncId) -> Option<u64> + Sync), &(dyn Fn(u64) + Sync)) -> Code + Sync) -> Vec<Option<Code>> {
    let outgoing = par_map(module.bodies.len(), FUNCTIONS_PER_TASK, |i| {
        let mut own = module.bodies.raw[i].as_ref().map(scan)?;
        own.calls.sort_unstable();
        own.calls.dedup();
        Some(own)
    });
    let links = |f: FuncId| outgoing[f.0 as usize].as_ref().map(|o| Links { calls: &o.calls, refs: &o.refs });
    let calls = |f: FuncId| links(f).map_or(&[][..], |l| l.calls);
    let components = CallGraph::of(module, None, links).components().one_by_one(calls);
    let mut place = vec![u32::MAX; module.bodies.len()];
    components.members.iter().enumerate().for_each(|(k, f)| place[f.0 as usize] = k as u32);
    let done: Vec<OnceLock<Code>> = (0..module.bodies.len()).map(|_| OnceLock::new()).collect();
    let known: Vec<OnceLock<u64>> = (0..module.bodies.len()).map(|_| OnceLock::new()).collect();
    let begun: Vec<Mutex<Option<B>>> = (0..module.bodies.len()).map(|_| Mutex::new(None)).collect();
    let clobbers = |f: FuncId, callee: FuncId| {
        let is_earlier = place[callee.0 as usize] < place[f.0 as usize] && calls(f).binary_search(&callee.0).is_ok();
        is_earlier.then(|| *known[callee.0 as usize].get().expect("what is called is finished before"))
    };
    let body = |id: FuncId| module.bodies[id].as_ref().expect("components list functions with bodies");
    let all = Work::of(module.bodies.iter().flatten().count(), "functions");
    counted(all, &|f| name_of(module, f), |count| bottom_up_begun(&components, |f| module.bodies[f].as_ref().map_or(0, |f| f.values.len() / 2 + VALUES_OF_A_BLOCK * f.blocks.len()), |c| {
        let id = components.members[c];
        *begun[id.0 as usize].lock().unwrap() = begin(id, body(id));
    }, |c, tell_callers| {
        let id = components.members[c];
        let _busy = count.at(id.0);
        let i = id.0 as usize;
        let tell = |changed: u64| {
            let _ = known[i].set(changed);
            tell_callers();
        };
        let begun = begun[i].lock().unwrap().take();
        let code = generate(id, body(id), begun, &|callee| clobbers(id, callee), &tell);
        assert!(*known[i].get_or_init(|| code.clobbers) == code.clobbers, "callers of @{} were told of other registers", name_of(module, id.0));
        let first = done[i].set(code);
        assert!(first.is_ok(), "a function is compiled once");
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
    if target.into_host {
        h.str("into a host");
    }
    h.finish().0
}

fn cached(module: &Module, id: FuncId, f: &Function, tuned_for: u64, store: Option<&Store>, clobbers: &(dyn Fn(FuncId) -> Option<u64> + Sync), generate: impl FnOnce(bool) -> Option<Code>) -> Code {
    const MADE: &str = "code that was not found is made";
    let Some(store) = store else { return generate(false).expect(MADE) };
    let key = FunctionKey::new(module, f, tuned_for, &module.decls[id].given, |callee| clobbers(callee).unwrap_or(u64::MAX));
    if let Some(code) = store.get(key.key).and_then(|data| decode_code(data, &key)) {
        generate(true);
        return code;
    }
    let code = generate(false).expect(MADE);
    if let Some(data) = encode_code(&code, &key) {
        store.put(key.key, &data);
    }
    code
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn right_code_is_not_told_as_wrong_on_any_system_nor_when_it_comes_from_the_store() {
        let text = "func @top(v0: i64, v1: ptr) -> i64 export {\n  slot s0 64 align 8\nb0:\n  v2 = slotaddr s0+0\n  store v0, v2 + 8 align 8\n  v3 = call @other(v2, v1)\n  v4 = load.i64 v2 + 16 align 8\n  v5 = add v3, v4\n  v6 = add v5, v0\n  v7 = cmp.slt v6, v0\n  br v7, b1, b2\nb1:\n  trap.bounds\nb2:\n  ret v6\n}\ndeclare @other(ptr, ptr) -> i64\n";
        let mut module = dream_ir::parse::parse_module(text).unwrap();
        let mut all = vec![];
        for target in [Target::X64_LINUX, Target::X64_WINDOWS, Target::A64_LINUX, Target::RV64_LINUX].into_iter().flat_map(|t| [t, t.with(Form::Library)]).chain([Target { into_host: true, ..Target::X64_WINDOWS.with(Form::Library) }]) {
            for engine in [Engine::Fast, Engine::Optimizing] {
                let mut code = compile(&module, target, engine, target.baseline_name(), false, None).unwrap();
                assert_eq!(follow(&module, target, engine, target.baseline_name().get(), &code), Ok(()), "{target:?}");
                code.iter_mut().flatten().for_each(|c| (c.knows_slots, c.slots) = (false, vec![]));
                assert_eq!(follow(&module, target, engine, target.baseline_name().get(), &code), Ok(()), "{target:?} from the store");
                all.push((target, engine, code));
            }
        }
        module.bodies.raw.clear();
        for (target, engine, code) in all {
            assert_eq!(follow(&module, target, engine, target.baseline_name().get(), &code), Ok(()), "{target:?} without bodies");
        }
    }

    #[test]
    fn a_length_that_fits_nowhere_is_no_mistake_of_the_code() {
        for (length, is_followed) in [("16", true), ("9223372036854775807", false), ("-1", false)] {
            let text = format!("func @top() -> i64 export {{\n  slot s0 16 align 16\nb0:\n  v0 = slotaddr s0+0\n  v1 = iconst.i64 {length}\n  v2 = iconst.i8 -1\n  memset v0, v2, v1 align 8\n  v3 = load.i64 v0 + 8 align 8\n  ret v3\n}}\n");
            let module = dream_ir::parse::parse_module(&text).unwrap();
            for target in [Target::X64_LINUX, Target::A64_LINUX, Target::RV64_LINUX] {
                let cpu = target.baseline_name();
                for engine in [Engine::Fast, Engine::Optimizing] {
                    let code = compile(&module, target, engine, cpu, false, None).unwrap();
                    assert_eq!(follow(&module, target, engine, cpu.get(), &code), Ok(()), "{length} on {target:?}");
                    let vectors = dream_follow::Vectors::passed_by(target, cpu.get(), engine != Engine::Optimizing);
                    let told = dream_follow::program(&module, &code, target, vectors, true);
                    assert!(!is_followed || told.not.is_empty(), "{length} on {target:?}");
                }
            }
        }
    }

    #[test]
    fn a_store_of_lanes_past_a_place_that_is_aligned_is_no_mistake_of_the_code() {
        for (align, lanes) in [(8, 4), (32, 4), (8, 8), (32, 8)] {
            let text = format!("func @top(v0: ptr, v1: b1) win64 -> i32 export {{\n  slot s0 16 align {align}\nb0:\n  v2 = slotaddr s0+0\n  v3 = sext.i32 v1\n  v4 = splat.i32x{lanes} v3\n  v5 = load.i32x{lanes} v0 + 0 align 1\n  maskstore v5, v4, v2 + 0 align 4\n  v6 = iconst.i32 0\n  ret v6\n}}\n");
            let module = dream_ir::parse::parse_module(&text).unwrap();
            for engine in [Engine::Fast, Engine::Optimizing] {
                let cpu = Target::X64_LINUX.baseline_name();
                let code = compile(&module, Target::X64_LINUX, engine, cpu, false, None).unwrap();
                assert_eq!(follow(&module, Target::X64_LINUX, engine, cpu.get(), &code), Ok(()), "{lanes} lanes, a place aligned to {align}");
            }
        }
    }

    #[test]
    fn code_that_destroys_what_its_caller_still_needs_is_told() {
        let module = dream_ir::parse::parse_module("func @top(v0: i64) -> i64 export {\nb0:\n  v1 = call @twice(v0)\n  v2 = add v1, v0\n  ret v2\n}\nfunc @twice(v0: i64) -> i64 noinline {\nb0:\n  v1 = mul v0, v0\n  v2 = xor v1, v0\n  v3 = mul v2, v1\n  ret v3\n}\n").unwrap();
        let (target, cpu) = (Target::X64_LINUX, Target::X64_LINUX.baseline_name());
        for engine in [Engine::Fast, Engine::Optimizing] {
            let mut code = compile(&module, target, engine, cpu, false, None).unwrap();
            assert_eq!(follow(&module, target, engine, cpu.get(), &code), Ok(()));
            let twice = module.decls.ids().find(|f| &*module.decls[*f].name == "twice").unwrap();
            code[twice.0 as usize].as_mut().unwrap().clobbers = 0;
            assert!(follow(&module, target, engine, cpu.get(), &code).is_err_and(|e| e.contains("@twice") && e.contains("tells nobody")));
        }
    }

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
        for turn in 0..50 {
            let code = callees_first(&module, |f, _| (turn % 3 != 0).then_some(f), |f, _, begun, clobbers, tell| {
                assert!(begun.is_none_or(|b| b == f));
                let below = &callees.iter().find(|c| c.0 == f).unwrap().1;
                let clobbers = below.iter().fold(own(f), |all, c| all | clobbers(*c).unwrap_or(UNKNOWN));
                if turn % 2 == 0 {
                    tell(clobbers);
                }
                Code { clobbers, ..Code::default() }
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
