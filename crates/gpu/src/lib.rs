mod ahead;
mod alike;
mod bits;
mod checks;
mod dxil;
mod brief;
mod early;
mod few;
mod halves;
mod known;
mod later;
mod legal;
mod meet;
mod module;
mod lent;
mod numbers;
mod past;
mod places;
mod rounds;
mod sealed;
mod shader;
mod shapes;
mod spirv;
mod sums;
mod text;
mod top;
mod tree;
mod turn;
mod whole;
mod words;

pub use early::{Early, done_early};
pub use few::choose_among_few;
pub use legal::{Refusal, TROUBLE, Trouble};
pub use shader::{Access, Input, Interface, Output, Stage};
pub use spirv::Vulkan;
pub use text::Tongue;

use dream_base::Span;
use dream_ir::{Block, Builder, Callee, FuncId, Function, Inst, InstId, Module, Term, Type, Value};
use dream_opt::ipo::inline;
use dream_opt::pm::Change;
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
const CHOOSING: &[Pass] = &[
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
];
const MIDDLE: &[Pass] = &[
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

const MENDED: &[Pass] = &[
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    simplify::SIMPLIFY,
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    dce::DCE,
    control::CLEAN_CFG,
];

const WRITTEN_OUT: Pass = Pass { name: "write-out-for-cards", run: |b| Change::cfg(ahead::write_out_what_asks(&mut b.f)) };
const KNOWN: &str = "gpu.known";
const DEEPEST: usize = 120;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Text(Tongue),
    Vulkan(Vulkan),
    Direct,
}

pub enum Code {
    Text(String),
    Words(Vec<u32>),
    Bytes(Vec<u8>),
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
    let mut whole = whole;
    let shares = meet::takes_rooms(m, &whole) || meet::meets(m, &whole);
    if shares {
        meet::let_phases_be_skipped(&mut out, &mut whole)?;
    }
    out.bodies = dream_base::IndexVec::from_raw(m.bodies.iter().map(|_| None).collect());
    out.bodies[id] = Some(whole);
    if shares {
        optimize_with(&mut out, &Opts::default(), BEFORE);
        brief::copy_what_is_read(out.bodies[id].as_mut().unwrap());
        meet::give_rooms(&mut out, id)?;
    }
    simplified(&mut out);
    Ok(out)
}

pub fn simplified(m: &mut Module) {
    m.bodies.iter_mut().flatten().for_each(|f| f.attrs.near = true);
    optimize_with(m, &Opts::default(), BEFORE);
    let limits: Vec<ahead::Limits> = m.bodies.iter().flatten().map(ahead::limits).collect();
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
    optimize_with(m, &Opts::default(), CHOOSING);
    m.bodies.iter_mut().flatten().for_each(whole::parts_at_once);
    optimize_with(m, &Opts::default(), MIDDLE);
    m.bodies.iter_mut().flatten().zip(&limits).for_each(|(f, l)| ahead::ask_for_all(f, l));
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
    for _ in 0..ahead::LEVELS_WRITTEN_OUT {
        optimize_with(m, &Opts::default(), &[WRITTEN_OUT, simplify::SIMPLIFY, control::CLEAN_CFG, memory::MEMORY, ranges::RANGES, simplify::SIMPLIFY, control::CLEAN_CFG]);
    }
    m.bodies.iter_mut().flatten().for_each(ahead::ask_before_loops);
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
    m.bodies.iter_mut().flatten().for_each(|f| later::store_after_checks(f, false));
    m.bodies.iter_mut().flatten().for_each(turn::ask_at_the_end);
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
}

pub fn ready(m: &Module, id: FuncId, for_metal: bool) -> Result<Ready, Refusal> {
    let mut troubles = vec![];
    let mut own;
    let m = if for_metal {
        own = m.clone();
        own.bodies.iter_mut().flatten().for_each(|f| later::store_after_checks(f, true));
        &own
    } else {
        m
    };
    let mut module = legal::legal(m, id, for_metal, &mut troubles)?;
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    few::choose_among_few(f);
    checks::twins(f);
    checks::either(f);
    optimize_with(&mut module, &Opts::default(), AFTER);
    let mut module = legal::legal(&module, FuncId(0), for_metal, &mut troubles)?;
    optimize_with(&mut module, &Opts::default(), &[dce::DCE]);
    let mut f = module.bodies[FuncId(0)].take().unwrap();
    if for_metal {
        checks::near_loads_are_sure(&mut f);
    }
    checks::together(&module, &mut f);
    f.blocks.iter_mut().for_each(|b| {
        if let Term::Br { then, els, .. } = b.term
            && then.block == els.block
            && then.args.is_empty()
        {
            b.term = Term::Jump(then);
        }
    });
    numbers::take_no_more_than_there_is(&mut f);
    let shares = meet::meets(&module, &f);
    if shares {
        meet::skip_what_failed(&module, &mut f);
    }
    module.bodies[FuncId(0)] = Some(f);
    if shares {
        optimize_with(&mut module, &Opts::default(), MENDED);
        module = legal::legal(&module, FuncId(0), for_metal, &mut troubles)?;
    }
    optimize_with(&mut module, &Opts::default(), &[dce::DCE]);
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    past::ask_for_the_last_past_the_end(f);
    past::ask_what_ends_past_the_words(f);
    numbers::carry_as_numbers(f);
    tree::settle_edges(f);
    f.compact();
    Ok(Ready { module, troubles })
}

impl Ready {
    pub fn settled(&self, inputs: &[Input]) -> Result<Option<Ready>, Refusal> {
        if !meet::meets(&self.module, self.function()) {
            return Ok(None);
        }
        let mut module = self.module.clone();
        let mut f = module.bodies[FuncId(0)].take().unwrap();
        meet::settle(&module, &mut f, inputs)?;
        module.bodies[FuncId(0)] = Some(f);
        Ok(Some(Ready { module, troubles: self.troubles.clone() }))
    }
    pub fn leaves_early(&mut self, kept: usize) {
        let f = self.module.bodies[FuncId(0)].as_mut().unwrap();
        while f.blocks.ids().collect::<Vec<_>>().into_iter().any(|b| leaves_at_once(f, b, kept)) {}
        f.compact();
    }
    pub fn colors_all(&self, kept: usize) -> bool {
        let f = self.function();
        f.blocks.iter().all(|b| {
            let Term::Ret(all) = b.term else { return true };
            let tells = |i: &InstId| matches!(f.insts[*i].op, Inst::Call(Callee::Func(g), _) if self.module.decls[g].name == TROUBLE);
            f.as_iconst(f.vals[all][kept]).is_some_and(|k| k & 1 != 0) || b.insts.iter().any(tells)
        })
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
                Inst::Call(Callee::Func(g), args) => {
                    let how = if legal::PUT.contains(&&self.module.decls[g].name[..]) { Access::Writes } else { Access::Reads };
                    f.vals[args].iter().filter(|v| f.ty(**v).is_ptr()).for_each(|v| note(*v, how));
                }
                _ => {}
            }
        }
        found
    }
    pub fn reads_of(&self, param: usize, all: u32) -> u32 {
        let f = self.function();
        let mut read = 0;
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let Inst::Load(ty, mut p, off, _) = f.insts[*i].op else { continue };
            let mut end = ty.bytes() as u64 + off as u64;
            let mut is_known = true;
            while let Some(Inst::Addr { base, index, disp, .. }) = f.def_inst(p) {
                is_known &= index.is_none() && disp >= 0;
                end += disp.max(0) as u64;
                p = base;
            }
            if f.values[p].def == dream_ir::Def::Param(Function::ENTRY, param as u32) {
                read = read.max(if is_known { end.min(all as u64) as u32 } else { all });
            }
        }
        read
    }
    pub fn function(&self) -> &Function {
        self.module.bodies[FuncId(0)].as_ref().unwrap()
    }
    pub fn write(&self, face: &Interface, name: &str, to: &Target) -> Result<Code, Refusal> {
        let text = matches!(to, Target::Text(_));
        let mut f = self.function().clone();
        sums::ask_once_for_a_sum(&mut f, *to == Target::Text(Tongue::Metal));
        top::ask_at_the_top(&mut f);
        let f = &f;
        let tree = tree::tree(f);
        if text && tree::depth(&tree.steps) > DEEPEST {
            let decl = &self.module.decls[FuncId(0)];
            return Err(Refusal { message: format!("has more than {DEEPEST} conditions and loops inside of each other, browsers do not take that"), span: decl.span });
        }
        let s = Shader::new(&self.module, f, face, tree, if text { &text::repeats } else if *to == Target::Direct { &dxil::repeats } else { &spirv::repeats }, text, *to == Target::Text(Tongue::Metal))?;
        Ok(match to {
            Target::Text(tongue) => Code::Text(text::print(&s, *tongue, name)?),
            Target::Vulkan(v) => Code::Words(spirv::print(&s, v, name)?),
            Target::Direct => Code::Bytes(dxil::print(&s)?),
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
    let ready = ready(m, id, *to == Target::Text(Tongue::Metal))?;
    Ok(Made { code: ready.write(face, name, to)?, troubles: ready.troubles })
}

