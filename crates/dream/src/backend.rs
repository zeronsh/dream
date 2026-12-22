use crate::cli::Engine;
use dream_ir::Module;
use dream_x64::obj::Code;

pub fn compile(_module: &Module, engine: Engine) -> Result<Vec<Option<Code>>, String> {
    let name = match engine {
        Engine::Fast => "debug",
        Engine::Optimizing => "optimizing",
        Engine::Interpreter => "interpreter",
    };
    Err(format!("the {name} backend is not part of this compiler yet"))
}
