use crate::cli::Engine;
use dream_base::StableHasher;
use dream_base::par::par_map;
use dream_cpu::Cpu;
use dream_ir::{FuncId, Function, Module};
use dream_opt::ipo::CallGraph;
use dream_opt::ipo::schedule::bottom_up;
use dream_store::{FunctionKey, Store, decode_code, encode_code};
use dream_validate::{Machine, Report};
use dream_x64::abi::{CALLER_SAVED, RegSet};
use dream_x64::obj::Code;
use std::sync::OnceLock;

const FUNCTIONS_PER_TASK: usize = 8;

pub fn compile(module: &Module, engine: Engine, cpu: &Cpu, store: Option<&Store>) -> Result<Vec<Option<Code>>, String> {
    match engine {
        Engine::Fast => Ok(par_map(module.bodies.len(), FUNCTIONS_PER_TASK, |i| {
            let id = FuncId(i as u32);
            module.bodies[id].as_ref().map(|f| dream_fast::compile(module, id, f))
        })),
        Engine::Optimizing => Ok(callees_first(module, |id, f, clobbers| {
            let cx = dream_codegen::Ctx { clobbers, cpu, check: dream_opt::checks_itself(), ..Default::default() };
            cached(module, f, cpu, store, clobbers, || dream_codegen::compile(module, id, f, &cx))
        })),
        Engine::Interpreter => Err("the interpreter does not produce code".into()),
    }
}

pub fn validate(module: &Module, engine: Engine, cpu: &Cpu, code: &[Option<Code>]) -> Result<Report, String> {
    let report = Report::default();
    let expand = |f: &Function| dream_codegen::expand(f, cpu);
    let (name, expand): (_, Option<dream_validate::Expand>) = match engine {
        Engine::Optimizing => ("optimizing", Some(&expand)),
        _ => ("fast", None),
    };
    let machine = Machine { m: module, code, helpers: &dream_fast::helpers(), expand };
    let failures: Vec<String> = par_map(module.bodies.len(), 1, |i| machine.check(&report, name, FuncId(i as u32)).err()).into_iter().flatten().collect();
    if failures.is_empty() { Ok(report) } else { Err(format!("{report}\nthe generated code is wrong\n{}", failures.join("\n"))) }
}

pub fn compile_again(module: &Module, functions: &[(FuncId, Function)], engine: Engine) -> Result<Vec<Code>, String> {
    match engine {
        Engine::Fast => Ok(par_map(functions.len(), FUNCTIONS_PER_TASK, |i| dream_fast::compile(module, functions[i].0, &functions[i].1))),
        _ => Err("only debug builds compile single functions again".into()),
    }
}

fn callees_first(module: &Module, generate: impl Fn(FuncId, &Function, &(dyn Fn(FuncId) -> RegSet + Sync)) -> Code + Sync) -> Vec<Option<Code>> {
    let components = CallGraph::build(module).components(module);
    let done: Vec<OnceLock<Code>> = (0..module.bodies.len()).map(|_| OnceLock::new()).collect();
    let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(OnceLock::get).map_or(CALLER_SAVED, |c| c.clobbers);
    bottom_up(&components, |c| {
        for &id in components.members(c) {
            let f = module.bodies[id].as_ref().expect("components list functions with bodies");
            let first = done[id.0 as usize].set(generate(id, f, &clobbers));
            assert!(first.is_ok(), "a function is in one component");
        }
    });
    done.into_iter().map(OnceLock::into_inner).collect()
}

fn target(cpu: &Cpu) -> u64 {
    let mut h = StableHasher::default();
    h.u64(Engine::Optimizing as u64).str(&cpu.name);
    h.finish().0
}

fn cached(module: &Module, f: &Function, cpu: &Cpu, store: Option<&Store>, clobbers: &(dyn Fn(FuncId) -> RegSet + Sync), generate: impl FnOnce() -> Code) -> Code {
    let Some(store) = store else { return generate() };
    let key = FunctionKey::new(module, f, target(cpu), |callee| clobbers(callee).0 as u64);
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
        let own = |f: FuncId| RegSet(1 << (20 + f.0));
        let callees = [(id("top"), vec![id("middle"), id("loop_a")]), (id("middle"), vec![id("leaf")]), (id("leaf"), vec![]), (id("loop_a"), vec![id("loop_b")]), (id("loop_b"), vec![id("loop_a")])];
        for _ in 0..50 {
            let code = callees_first(&module, |f, _, clobbers| {
                let below = &callees.iter().find(|c| c.0 == f).unwrap().1;
                Code { clobbers: below.iter().fold(own(f), |all, c| all.union(clobbers(*c))), ..Code::default() }
            });
            let of = |name: &str| code[id(name).0 as usize].as_ref().unwrap().clobbers;
            assert_eq!(of("leaf"), own(id("leaf")));
            assert_eq!(of("middle"), own(id("middle")).union(of("leaf")));
            assert_eq!(of("loop_a"), CALLER_SAVED.union(own(id("loop_a"))));
            assert_eq!(of("loop_b"), of("loop_a").union(own(id("loop_b"))));
            assert_eq!(of("top"), own(id("top")).union(of("middle")).union(of("loop_a")));
        }
    }
}
