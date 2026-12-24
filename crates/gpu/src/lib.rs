mod checks;
mod legal;
mod lent;
mod places;
mod shader;
mod spirv;
mod text;
mod tree;
mod turn;
mod words;

pub use legal::{Refusal, TROUBLE, Trouble};
pub use shader::{Access, Input, Interface, Output, Stage};
pub use spirv::Vulkan;
pub use text::Tongue;

use dream_base::Span;
use dream_ir::{Block, Builder, Callee, FuncId, Function, Inst, InstId, Module, Term, Type, Value};
use dream_opt::ipo::inline;
use dream_opt::{Opts, Pass, control, dce, memory, optimize_with, promote, ranges, simplify};
use shader::Shader;

const BEFORE: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
];
const MIDDLE: &[Pass] = &[
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::IF_CONVERT,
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
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    dce::DCE,
    control::CLEAN_CFG,
];

const KNOWN: &str = "gpu.known";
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
    simplified(&mut out);
    Ok(out)
}

pub fn simplified(m: &mut Module) {
    m.bodies.iter_mut().flatten().for_each(|f| f.attrs.near = true);
    optimize_with(m, &Opts::default(), BEFORE);
    let known: Vec<bool> = m.decls.iter().map(|d| d.name == KNOWN).collect();
    for f in m.bodies.iter_mut().flatten() {
        for i in 0..f.insts.len() {
            let i = InstId(i as u32);
            if let Inst::Call(Callee::Func(g), args) = f.insts[i].op
                && known[g.0 as usize]
            {
                let is_const = f.vals[args].iter().all(|v| f.def_inst(*v).is_some_and(|op| op.is_const()));
                f.insts[i].op = Inst::Iconst(Type::B1, is_const as i64);
            }
        }
    }
    m.bodies.iter_mut().flatten().for_each(lent::read_in_place);
    optimize_with(m, &Opts::default(), MIDDLE);
    m.bodies.iter_mut().flatten().for_each(turn::ask_at_the_end);
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
}

pub fn ready(m: &Module, id: FuncId) -> Result<Ready, Refusal> {
    let mut troubles = vec![];
    let mut module = legal::legal(m, id, &mut troubles)?;
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    checks::twins(f);
    checks::either(f);
    optimize_with(&mut module, &Opts::default(), AFTER);
    let mut module = legal::legal(&module, FuncId(0), &mut troubles)?;
    optimize_with(&mut module, &Opts::default(), &[dce::DCE]);
    let mut f = module.bodies[FuncId(0)].take().unwrap();
    checks::together(&module, &mut f);
    let f = module.bodies[FuncId(0)].insert(f);
    tree::settle_edges(f);
    f.compact();
    Ok(Ready { module, troubles })
}

impl Ready {
    pub fn leaves_early(&mut self, kept: usize) {
        let f = self.module.bodies[FuncId(0)].as_mut().unwrap();
        while f.blocks.ids().collect::<Vec<_>>().into_iter().any(|b| leaves_at_once(f, b, kept)) {}
        f.compact();
    }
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

fn leaves_at_once(f: &mut Function, b: Block, kept: usize) -> bool {
    let Term::Jump(t) = f.blocks[b].term else { return false };
    let Term::Ret(all) = f.blocks[t.block].term else { return false };
    let is_kept = f.vals[all][kept];
    let own = f.blocks[t.block].params.iter().position(|p| *p == is_kept).map_or(is_kept, |k| f.vals[t.args][k]);
    if f.as_iconst(own).is_none_or(|k| k & 1 != 0) || t.block == b {
        return false;
    }
    let rets = f.sig.rets.clone();
    f.blocks[b].term = Term::None;
    let mut to = Builder::at(f, b);
    let nothing: Vec<Value> = rets.iter().map(|ty| if *ty == Type::F32 { to.f32(0.0) } else { to.iconst(*ty, 0) }).collect();
    to.ret(&nothing);
    true
}

pub fn make(m: &Module, id: FuncId, face: &Interface, name: &str, to: &Target) -> Result<Made, Refusal> {
    let ready = ready(m, id)?;
    Ok(Made { code: ready.write(face, name, to)?, troubles: ready.troubles })
}

