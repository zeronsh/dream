mod legal;
mod places;
mod shader;
mod spirv;
mod text;
mod tree;
mod words;

pub use legal::{Refusal, TROUBLE, Trouble};
pub use shader::{Access, Input, Interface, Output, Stage};
pub use spirv::Vulkan;
pub use text::Tongue;

use dream_ir::{FuncId, Function, Module};
use dream_opt::{Opts, Pass, control, dce, memory, optimize_with, promote, ranges, simplify};
use shader::Shader;

const AFTER: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    dce::DCE,
    control::CLEAN_CFG,
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Text(Tongue),
    Vulkan(Vulkan),
}

pub enum Code {
    Text(String),
    Words(Vec<u32>),
}

pub struct Made {
    pub code: Code,
    pub troubles: Vec<Trouble>,
}

pub struct Ready {
    pub module: Module,
    pub troubles: Vec<Trouble>,
}

pub fn ready(m: &Module, id: FuncId) -> Result<Ready, Refusal> {
    let mut troubles = vec![];
    let mut module = legal::legal(m, id, &mut troubles)?;
    optimize_with(&mut module, &Opts::default(), AFTER);
    let mut module = legal::legal(&module, FuncId(0), &mut troubles)?;
    optimize_with(&mut module, &Opts::default(), &[dce::DCE]);
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    tree::settle_edges(f);
    f.compact();
    Ok(Ready { module, troubles })
}

impl Ready {
    pub fn function(&self) -> &Function {
        self.module.bodies[FuncId(0)].as_ref().unwrap()
    }
    pub fn write(&self, face: &Interface, name: &str, to: &Target) -> Result<Code, Refusal> {
        let f = self.function();
        let tree = tree::tree(f);
        let text = matches!(to, Target::Text(_));
        let s = Shader::new(&self.module, f, face, tree, if text { &text::repeats } else { &spirv::repeats }, text)?;
        Ok(match to {
            Target::Text(tongue) => Code::Text(text::print(&s, *tongue, name)?),
            Target::Vulkan(v) => Code::Words(spirv::print(&s, v, name)?),
        })
    }
}

pub fn make(m: &Module, id: FuncId, face: &Interface, name: &str, to: &Target) -> Result<Made, Refusal> {
    let ready = ready(m, id)?;
    Ok(Made { code: ready.write(face, name, to)?, troubles: ready.troubles })
}
