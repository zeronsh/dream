use crate::cli::Engine;
use dream_base::par::par_map;
use dream_ir::{FuncId, Function, Module};
use dream_store::{FunctionKey, Store, decode_code, encode_code};
use dream_x64::obj::Code;

const FUNCTIONS_PER_TASK: usize = 8;

type CompileFunction = fn(&Module, FuncId, &Function) -> Code;

fn code_generator(engine: Engine) -> Result<CompileFunction, String> {
    match engine {
        Engine::Fast => Err("the debug backend is not part of this compiler yet".into()),
        Engine::Optimizing => Err("the optimizing backend is not part of this compiler yet".into()),
        Engine::Interpreter => Err("the interpreter does not produce code".into()),
    }
}

pub fn compile(module: &Module, engine: Engine, store: Option<&Store>) -> Result<Vec<Option<Code>>, String> {
    let generate = code_generator(engine)?;
    Ok(par_map(module.bodies.len(), FUNCTIONS_PER_TASK, |i| {
        let id = FuncId(i as u32);
        let f = module.bodies[id].as_ref()?;
        let Some(store) = store else { return Some(generate(module, id, f)) };
        let key = FunctionKey::new(module, f, engine as u64, |_| 0);
        if let Some(code) = store.get(key.key).and_then(|data| decode_code(data, &key)) {
            return Some(code);
        }
        let code = generate(module, id, f);
        if let Some(data) = encode_code(&code, &key) {
            store.put(key.key, &data);
        }
        Some(code)
    }))
}
