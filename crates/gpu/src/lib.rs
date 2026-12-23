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

use dream_base::Span;
use dream_ir::{Callee, FuncId, Function, Inst, Module};
use dream_opt::ipo::inline;
use dream_opt::{Opts, Pass, control, dce, memory, optimize_with, promote, ranges, simplify};
use shader::Shader;

pub const BEFORE: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    dream_opt::loops::WRITE_OUT,
    control::CLEAN_CFG,
    promote::PROMOTE,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    promote::PROMOTE,
    dream_opt::words::SHORTEN_WORDS,
    simplify::SIMPLIFY,
];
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

const DEEPEST: usize = 120;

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

pub fn joined(m: &Module, id: FuncId, tells: &dyn Fn(Span) -> bool) -> Result<Module, Refusal> {
    let whole = inline::joined(m, id, tells).map_err(|endless| Refusal { message: format!("calls `{}`, which calls itself", m.decls[endless.0].name), span: m.decls[endless.0].span })?;
    let mut out = Module { narrow: m.narrow, globals: m.globals.clone(), decls: m.decls.clone(), sigs: m.sigs.clone(), ..Module::default() };
    out.bodies = dream_base::IndexVec::from_raw(m.bodies.iter().map(|_| None).collect());
    out.bodies[id] = Some(whole);
    optimize_with(&mut out, &Opts::default(), BEFORE);
    Ok(out)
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
    pub fn uses(&self) -> Vec<Option<Access>> {
        let f = self.function();
        let mut found = vec![None; f.sig.params.len()];
        let mut note = |mut p, how| {
            while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
                p = base;
            }
            if let dream_ir::Def::Param(Function::ENTRY, k) = f.values[p].def {
                let old = &mut found[k as usize];
                *old = Some(match (*old, how) {
                    (Some(Access::Shares), _) | (_, Access::Shares) => Access::Shares,
                    (Some(Access::Writes), _) | (_, Access::Writes) => Access::Writes,
                    _ => Access::Reads,
                });
            }
        };
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            match f.insts[*i].op {
                Inst::Load(_, p, ..) => note(p, Access::Reads),
                Inst::Store(_, p, ..) => note(p, Access::Writes),
                Inst::AtomicLoad(_, p, _) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) => note(p, Access::Shares),
                Inst::Call(Callee::Func(_), args) => f.vals[args].iter().filter(|v| f.ty(**v).is_ptr()).for_each(|v| note(*v, Access::Reads)),
                _ => {}
            }
        }
        found
    }
    pub fn function(&self) -> &Function {
        self.module.bodies[FuncId(0)].as_ref().unwrap()
    }
    pub fn write(&self, face: &Interface, name: &str, to: &Target) -> Result<Code, Refusal> {
        let f = self.function();
        let tree = tree::tree(f);
        let text = matches!(to, Target::Text(_));
        if text && tree::depth(&tree.steps) > DEEPEST {
            let decl = &self.module.decls[FuncId(0)];
            return Err(Refusal { message: format!("has more than {DEEPEST} conditions and loops inside of each other, browsers do not take that"), span: decl.span });
        }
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
