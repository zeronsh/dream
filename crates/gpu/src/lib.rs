mod ahead;
mod alike;
mod apart;
mod beforehand;
mod behind;
mod beside;
mod bits;
mod bounds;
mod checks;
mod dxil;
pub mod dense;
mod ends;
mod brief;
mod capped;
mod carried;
mod chosen;
mod clamped;
mod doubts;
mod dropped;
mod drops;
mod early;
mod endless;
mod few;
mod fetched;
mod filled;
mod fused;
mod grows;
mod guards;
pub mod half;
mod halves;
mod known;
mod last;
mod later;
mod leaves;
mod least;
mod given;
mod inside;
mod legal;
mod meet;
mod module;
mod lent;
mod names;
mod needs;
mod near;
mod numbers;
mod odd;
mod onward;
mod own;
mod past;
mod places;
mod quiet;
mod rare;
mod rounds;
mod row;
mod rows;
mod sealed;
mod shader;
mod shapes;
mod slim;
mod small;
mod spirv;
mod steady;
mod steps;
mod sooner;
mod sums;
mod sure;
mod text;
mod top;
mod tree;
mod turn;
mod walk;
mod whole;
mod within;
mod words;

pub use near::take_least;
pub use early::{Early, done_early};
pub use few::choose_among_few;
pub use inside::Within;
pub use fused::{add_products_to_what_is_there, leave_out_nothing};
pub use legal::{Refusal, TROUBLE, Trouble};
pub use rare::work_out_where_it_is_told;
pub use sealed::seal;
pub use shader::{Access, Input, Interface, Output, Stage};
pub use sooner::Count;
pub use spirv::Vulkan;
pub use sums::ask_once_for_a_sum;
pub use text::Tongue;

use dream_ir::{RmwOp, Block, Builder, Callee, FuncId, Function, Inst, InstId, Module, Term, Type, Value};
use dream_opt::ipo::inline::{self, Told};
use dream_opt::loops::canon;
use dream_opt::pm::Change;
use dream_opt::{Opts, Pass, calls, control, dce, memory, optimize_with, promote, ranges, simplify, views};
use shader::Shader;
use std::sync::Arc;

const BEFORE: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    views::READ_IN_PLACE,
    promote::PROMOTE,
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
    views::READ_IN_PLACE,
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
    calls::CALLS,
    calls::HOIST_CALLS,
];
const AFTER: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::THREAD,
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
const ASKS_FOR_TEXELS: &str = "gpu.asks_for_texels";
const PACKED: &str = "gpu.near_packed";
const DEEPEST: usize = 120;
const DEEPEST_IN_BROWSERS: usize = 60;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Text(Tongue),
    Vulkan(Vulkan),
    Direct { exact: bool },
}

pub enum Code {
    Text(String),
    Words(Vec<u32>),
    Bytes(Vec<u8>, Vec<u32>),
}

pub struct Made {
    pub code: Code,
    pub troubles: Vec<Trouble>,
}

#[derive(Clone)]
pub struct Ready {
    pub module: Module,
    pub troubles: Vec<Trouble>,
    pub own: Arc<Vec<(u32, Ready)>>,
    pub counts: Vec<Count>,
    pub within: Vec<Within>,
    pub is_exact: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fails {
    Tells,
    Drops,
    Stops,
}

pub fn joined(m: &Module, id: FuncId, inputs: &[Input], told: Told, to: &Target, fails: Fails) -> Result<Module, Refusal> {
    joined_for(m, id, inputs, &[], told, to, fails).map(|(m, _)| m)
}

pub fn joined_for(m: &Module, id: FuncId, inputs: &[Input], outputs: &[Output], told: Told, to: &Target, fails: Fails) -> Result<(Module, u32), Refusal> {
    let mut calls;
    let (m, kept) = if let Target::Text(tongue) = to {
        calls = m.clone();
        if *tongue == Tongue::Wgsl {
            calls.bodies.iter_mut().flatten().for_each(|f| f.choose_in_loops(|o| matches!(o, RmwOp::SMin | RmwOp::SMax)));
        }
        let kept = own::leave_apart(&mut calls, id, inputs, told, *tongue, fails == Fails::Tells);
        (&calls, kept)
    } else {
        (m, vec![])
    };
    let whole = inline::joined_but(m, id, told, &|g| kept.iter().any(|k| k.0 == g)).map_err(|endless| Refusal { message: format!("calls `{}`, which calls itself", m.decls[endless.0].name), span: m.decls[endless.0].span })?;
    let mut out = Module { narrow: m.narrow, globals: m.globals.clone(), decls: m.decls.clone(), sigs: m.sigs.clone(), ..Module::default() };
    let mut whole = whole;
    let mut kept = kept;
    let known = [(ASKS_FOR_TEXELS, *to == Target::Text(Tongue::Wgsl), !matches!(to, Target::Vulkan(_))), (PACKED, true, !matches!(to, Target::Direct { .. }))];
    for (name, answer, _) in known.iter().filter(|k| k.2) {
        std::iter::once(&mut whole).chain(kept.iter_mut().map(|k| &mut k.1)).for_each(|f| answer_by_interface(m, f, name, *answer));
    }
    let shares = meet::takes_rooms(m, &whole) || meet::meets(m, &whole);
    if shares {
        meet::let_phases_be_skipped(&mut out, &mut whole)?;
        near::write_out_joins(&mut out, &mut whole);
    }
    out.bodies = dream_base::IndexVec::from_raw(m.bodies.iter().map(|_| None).collect());
    out.bodies[id] = Some(whole);
    if shares {
        optimize_with(&mut out, &Opts::default(), BEFORE);
        let mut whole = out.bodies[id].take().unwrap();
        near::count_side_by_side(&out, &mut whole, *to != Target::Text(Tongue::Wgsl));
        let settled = near::settle_joins(&out, &mut whole);
        out.bodies[id] = Some(whole);
        if settled {
            optimize_with(&mut out, &Opts::default(), BEFORE);
            without_unused(&mut out);
        }
        tell_runs_apart(&mut out, id, inputs)?;
        let mut whole = out.bodies[id].take().unwrap();
        brief::copy_what_is_read(&out, &mut whole);
        out.bodies[id] = Some(whole);
        meet::give_rooms(&mut out, id)?;
    } else {
        tell_runs_apart(&mut out, id, inputs)?;
    }
    let mut is_at_rest = false;
    if let Some(given) = inputs.iter().position(|i| *i == Input::Given).filter(|_| *to != Target::Text(Tongue::Wgsl)) {
        out.bodies[id].as_mut().unwrap().attrs.near = true;
        optimize_with(&mut out, &Opts::default(), BEFORE);
        is_at_rest = !given::read_first(out.bodies[id].as_mut().unwrap(), given);
    }
    let steady = if inputs.contains(&Input::Vertex) { steady::locations_that_are_steady(&out, out.bodies[id].as_ref().unwrap(), inputs, outputs) } else { 0 };
    let keeps_its_words = *to == Target::Text(Tongue::Metal) && near::reads_again_what_it_writes_out(&out, out.bodies[id].as_ref().unwrap());
    let group = inputs.iter().position(|i| *i == Input::Group).filter(|_| !keeps_its_words).map(|k| (id, k as u32));
    if *to == Target::Text(Tongue::Metal) {
        half::leave_out_conversions(&mut out);
    }
    simplify_further(&mut out, is_at_rest, group, *to != Target::Text(Tongue::Metal));
    if !kept.is_empty() {
        if own::write_out_what_is_told(&mut out, id, &kept) {
            optimize_with(&mut out, &Opts::default(), BEFORE);
        }
        let own: Vec<(FuncId, usize)> = kept.iter().map(|k| (k.0, k.2)).collect();
        kept.into_iter().for_each(|(g, f, _)| out.bodies[g] = Some(f));
        if let (Fails::Drops, Target::Text(tongue)) = (fails, to) {
            drops::drop_where_it_fails(&mut out, id, &own, *tongue);
        }
    }
    Ok((out, steady))
}

fn answer_by_interface(m: &Module, f: &mut Function, name: &str, answer: bool) {
    for node in f.insts.iter_mut() {
        if matches!(node.op, Inst::Call(Callee::Func(g), _) if m.decls[g].name == name) {
            node.op = Inst::Iconst(Type::B1, answer as i64);
        }
    }
}

fn tell_runs_apart(m: &mut Module, id: FuncId, inputs: &[Input]) -> Result<(), Refusal> {
    if !apart::asks(m, m.bodies[id].as_ref().unwrap()) {
        let mut whole = m.bodies[id].take().unwrap();
        apart::forget_what_is_beyond(m, &mut whole);
        m.bodies[id] = Some(whole);
        return Ok(());
    }
    optimize_with(m, &Opts::default(), BEFORE);
    let mut whole = m.bodies[id].take().unwrap();
    let rooms = meet::rooms(m, &whole);
    lent::read_in_place(&mut whole, &rooms);
    apart::say_what_is_exact(m, &mut whole);
    let settled = apart::settle(m, &mut whole, inputs);
    m.bodies[id] = Some(whole);
    settled?;
    optimize_with(m, &Opts::default(), BEFORE);
    Ok(())
}

fn without_unused(m: &mut Module) {
    let mut drops = true;
    while drops {
        optimize_with(m, &Opts::default(), &[dce::DCE]);
        drops = false;
        for id in m.bodies.ids().collect::<Vec<_>>() {
            if let Some(mut f) = m.bodies[id].take() {
                drops |= near::drop_unused(m, &mut f);
                m.bodies[id] = Some(f);
            }
        }
    }
}

fn write_out_what_works_together(m: &mut Module) {
    let mut is_any = false;
    for id in m.bodies.ids().collect::<Vec<_>>() {
        let Some(mut f) = m.bodies[id].take() else { continue };
        is_any |= near::asks(m, &f) && near::write_out(m, &mut f);
        m.bodies[id] = Some(f);
    }
    if is_any {
        optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
    }
}

fn answer_what_is_sure(m: &mut Module) {
    for id in m.bodies.ids().collect::<Vec<_>>() {
        if let Some(mut f) = m.bodies[id].take() {
            sure::answer_what_is_sure(m, &mut f);
            m.bodies[id] = Some(f);
        }
    }
}

pub fn simplified(m: &mut Module) {
    simplify_further(m, false, None, true);
}

pub fn simplified_for_metal(m: &mut Module) {
    simplify_further(m, false, None, false);
}

pub fn simplified_in_groups(m: &mut Module, id: FuncId, group: u32) {
    simplify_further(m, false, Some((id, group)), true);
}

fn simplify_further(m: &mut Module, mut is_at_rest: bool, group: Option<(FuncId, u32)>, asks_alone: bool) {
    m.bodies.iter_mut().flatten().for_each(|f| f.attrs.near = true);
    for id in m.bodies.ids().collect::<Vec<_>>() {
        if let Some(mut f) = m.bodies[id].take() {
            is_at_rest &= !near::ask_once(m, &mut f);
            m.bodies[id] = Some(f);
        }
    }
    if !is_at_rest {
        optimize_with(m, &Opts::default(), BEFORE);
    }
    without_unused(m);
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
    m.bodies.iter_mut().flatten().for_each(|f| lent::read_in_place(f, &[]));
    answer_what_is_sure(m);
    optimize_with(m, &Opts::default(), CHOOSING);
    m.bodies.iter_mut().flatten().for_each(whole::parts_at_once);
    for _ in 0..near::LEVELS_TOGETHER {
        write_out_what_works_together(m);
    }
    optimize_with(m, &Opts::default(), MIDDLE);
    let decls = &m.decls;
    let ids: Vec<FuncId> = m.bodies.ids().filter(|id| m.bodies[*id].is_some()).collect();
    for ((f, l), id) in m.bodies.iter_mut().flatten().zip(&limits).zip(ids) {
        let group = group.filter(|g| g.0 == id).map(|g| g.1);
        ahead::ask_for_all(f, l, group, &|op| near::only_tells(decls, op));
    }
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
    const EACH_LEVEL: [Pass; 7] = [WRITTEN_OUT, simplify::SIMPLIFY, control::CLEAN_CFG, memory::MEMORY, ranges::RANGES, simplify::SIMPLIFY, control::CLEAN_CFG];
    optimize_with(m, &Opts::default(), &[EACH_LEVEL; ahead::LEVELS_WRITTEN_OUT].concat());
    if m.bodies.iter_mut().flatten().fold(false, |any, f| row::ask_once_for_a_row(f) | any) {
        optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG, memory::MEMORY, simplify::SIMPLIFY, control::CLEAN_CFG]);
    }
    let decls = &m.decls;
    m.bodies.iter_mut().flatten().for_each(|f| ahead::ask_before_loops(f, &|op| meet::is_meeting(decls, op), asks_alone));
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
    m.bodies.iter_mut().flatten().for_each(|f| later::store_after_checks(f, false));
    m.bodies.iter_mut().flatten().for_each(turn::ask_at_the_end);
    answer_what_is_sure(m);
    m.bodies.iter_mut().flatten().for_each(filled::leave_out_what_is_written_first);
    optimize_with(m, &Opts::default(), &[simplify::SIMPLIFY, control::CLEAN_CFG]);
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Sizes {
    pub given: usize,
    pub from: i32,
    pub to: i32,
}

pub fn ready(m: &Module, id: FuncId, to: &Target) -> Result<Ready, Refusal> {
    ready_with(m, id, to, None, vec![])
}

pub fn ready_with(m: &Module, id: FuncId, to: &Target, sizes: Option<Sizes>, counts: Vec<Count>) -> Result<Ready, Refusal> {
    let for_metal = *to == Target::Text(Tongue::Metal);
    let mut troubles = vec![];
    let mut changed;
    let m = if for_metal {
        changed = m.clone();
        half::leave_out_conversions(&mut changed);
        changed.bodies.iter_mut().flatten().for_each(|f| later::store_after_checks(f, true));
        if let Some(mut f) = changed.bodies[id].take() {
            near::settle_for_metal(&changed, &mut f);
            changed.bodies[id] = Some(f);
        }
        &changed
    } else {
        m
    };
    let mut own = vec![];
    for (g, d) in m.decls.iter_enumerated().filter(|(g, _)| *g != id && !m.decls[id].name.starts_with(own::OWN) && m.bodies.get(*g).is_some_and(|f| f.is_some())) {
        if let Some(k) = d.name.strip_prefix(own::OWN) {
            own.push((k.split(':').next().unwrap().parse().unwrap(), ready(m, g, to)?));
        }
    }
    own.sort_by_key(|x: &(u32, Ready)| x.0);
    let mut is_exact = true;
    let mut module = legal::legal(m, id, for_metal, &mut troubles, &mut is_exact)?;
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    steps::steps_of_nothing(f, |f, i| {
        let (Some(s), Inst::Load(Type::I32, p, at, _)) = (sizes, f.insts[i].op) else { return false };
        early::place(f, p, s.given).is_some_and(|k| (s.from..s.to).contains(&(k + at)))
    });
    few::choose_among_few(f);
    capped::cap_before_it_is_whole(f);
    checks::twins(f);
    checks::either(f, checks::is_cheap(for_metal));
    if !matches!(to, Target::Text(_)) {
        let mut f = module.bodies[FuncId(0)].take().unwrap();
        grows::ask_before_loops(&module, &mut f);
        module.bodies[FuncId(0)] = Some(f);
    }
    optimize_with(&mut module, &Opts::default(), AFTER);
    let mut module = legal::legal(&module, FuncId(0), for_metal, &mut troubles, &mut is_exact)?;
    optimize_with(&mut module, &Opts::default(), &[dce::DCE]);
    let mut f = module.bodies[FuncId(0)].take().unwrap();
    if for_metal {
        checks::near_loads_are_sure(&mut f);
    }
    checks::sure_way_first(&mut f);
    checks::together(&module, &mut f, if *to == Target::Text(Tongue::Wgsl) { &[] } else { &counts });
    f.blocks.iter_mut().for_each(|b| {
        if let Term::Br { then, els, .. } = b.term
            && then.block == els.block
            && then.args.is_empty()
        {
            b.term = Term::Jump(then);
        }
    });
    chosen::go_where_it_leads(&mut f);
    numbers::take_no_more_than_there_is(&mut f);
    chosen::choose_without_branches(&module, &mut f);
    if for_metal {
        chosen::choose_between_two_that_exclude_each_other(&module, &mut f);
    }
    chosen::begin_with_what_both_ways_do(&module, &mut f);
    let shares = meet::meets(&module, &f);
    if shares {
        meet::skip_what_failed(&module, &mut f);
    }
    module.bodies[FuncId(0)] = Some(f);
    if shares {
        optimize_with(&mut module, &Opts::default(), MENDED);
        module = legal::legal(&module, FuncId(0), for_metal, &mut troubles, &mut is_exact)?;
    }
    let mut f = module.bodies[FuncId(0)].take().unwrap();
    past::nothing_lies_outside(&module, &mut f);
    module.bodies[FuncId(0)] = Some(f);
    if m.decls[id].name.starts_with(own::OWN) && !troubles.is_empty() {
        let name = &m.decls[id].name;
        if name.ends_with(own::DROPS) || name.ends_with(own::GOES_ON) {
            drops::drop_in_trouble(&mut module);
            if name.ends_with(own::GOES_ON) {
                drops::go_on_after_trouble(&mut module);
            }
        } else {
            own::give_troubles_back(&mut module)?;
        }
    }
    if for_metal {
        chosen::say_in_one(&mut module);
        chosen::take_colors_apart_at_once(&mut module);
    }
    without_unused(&mut module);
    let names: Vec<String> = module.decls.iter().map(|d| d.name.clone()).collect();
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    past::ask_for_the_last_past_the_end(f);
    past::ask_what_ends_past_the_words(f);
    numbers::carry_as_numbers(f);
    if *to != Target::Text(Tongue::Wgsl) {
        ends::return_from_loops(f);
    }
    ends::end_where_it_is_left(f);
    if !matches!(to, Target::Text(_)) {
        ends::end_where_nothing_follows(f);
    }
    sure::ask_before_the_sum(f);
    checks::either(f, bounds::asks_the_same_values);
    bounds::ask_once(f);
    if for_metal || !matches!(to, Target::Text(_)) {
        within::ask_no_more_what_was_asked_before_it_was_kept(f);
    }
    if matches!(to, Target::Vulkan(_)) {
        within::ask_the_first_and_the_last_at_once(f);
    }
    if for_metal && doubts::do_doubtful_turns_again(&names, f, &own) {
        optimize_with(&mut module, &Opts::default(), &[promote::PROMOTE, dce::DCE]);
    }
    let f = module.bodies[FuncId(0)].as_mut().unwrap();
    bounds::add_before_loops(f);
    if for_metal || matches!(to, Target::Direct { .. }) {
        beside::ask_beside_a_way_out(f, for_metal);
    }
    bounds::leave_loops_straight(f);
    if !matches!(to, Target::Text(_)) {
        leaves::leave_inner_loops_one_way(f);
    }
    tree::settle_edges(f);
    f.compact();
    Ok(Ready { module, troubles, own: Arc::new(own), counts, within: vec![], is_exact })
}

impl Ready {
    pub fn settled(&self, inputs: &mut [Input]) -> Result<Option<Ready>, Refusal> {
        if !meet::meets(&self.module, self.function()) && !near::asks(&self.module, self.function()) && !inputs.iter().any(|i| matches!(i, Input::Shared { .. })) {
            return Ok(None);
        }
        let mut module = self.module.clone();
        let mut f = module.bodies[FuncId(0)].take().unwrap();
        meet::settle(&mut module, &mut f, inputs)?;
        meet::share_rooms(&module, &mut f, inputs)?;
        module.bodies[FuncId(0)] = Some(f);
        Ok(Some(Ready { module, troubles: self.troubles.clone(), own: self.own.clone(), counts: self.counts.clone(), within: vec![], is_exact: self.is_exact }))
    }
    pub fn leaves_early(&mut self, kept: usize) {
        let f = self.module.bodies[FuncId(0)].as_mut().unwrap();
        while f.blocks.ids().collect::<Vec<_>>().into_iter().any(|b| leaves_at_once(f, b, kept)) {}
        dropped::colors_only_where_kept(f, kept);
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
            if let Inst::Call(_, args) = f.insts[*i].op
                && f.vals[args].iter().any(|v| f.values[*v].def == dream_ir::Def::Param(Function::ENTRY, param as u32))
            {
                return all;
            }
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
    fn with_own_elements_at_once(&self, face: &Interface, by_own: &shader::Reads) -> Option<Function> {
        let mut f = self.function().clone();
        let apart: Vec<u32> = by_own.iter().map(|r| r.0).collect();
        let own = self.function();
        let stop = |i: InstId| matches!(own.insts.raw.get(i.0 as usize).map(|i| i.op), Some(Inst::Call(Callee::Func(g), _)) if self.module.decls[g].name == TROUBLE);
        if !carried::own_elements_at_once(&mut f, &face.inputs, &apart, &stop) {
            return None;
        }
        let mut module = self.module.clone();
        module.bodies[FuncId(0)] = Some(f);
        optimize_with(&mut module, &Opts::default(), &[promote::PROMOTE, dce::DCE]);
        let mut f = module.bodies[FuncId(0)].take().unwrap();
        tree::settle_edges(&mut f);
        f.compact();
        Some(f)
    }
    pub fn write(&self, face: &Interface, name: &str, to: &Target) -> Result<Code, Refusal> {
        let text = matches!(to, Target::Text(_));
        let by_own = if let Target::Text(tongue) = to { own::reads(&self.own, self, *tongue, &face.inputs)? } else { vec![] };
        let mut f = self.with_own_elements_at_once(face, &by_own).unwrap_or_else(|| self.function().clone());
        sums::ask_once_for_a_sum(&mut f, *to == Target::Text(Tongue::Metal));
        let names: Vec<String> = self.module.decls.iter().map(|d| d.name.clone()).collect();
        if *to == Target::Text(Tongue::Metal) {
            onward::count_from_the_first_place(&mut f);
            least::ask_for_the_least(&mut f);
            quiet::tell_behind_a_quiet_turn(&names, &self.own, &mut f);
            last::ask_at_the_very_end(&names, &self.own, &mut f);
        }
        top::ask_at_the_top(&mut f);
        if *to == Target::Text(Tongue::Metal) {
            behind::tell_behind_loops(&self.module, &mut f);
            guards::let_the_loop_ask_first(&names, &self.own, &mut f);
        }
        clamped::hold_once(&mut f);
        fetched::elements_at_once(&mut f, &face.inputs);
        near::meet_once(&self.module, &mut f);
        sooner::wait_once(&self.module, &mut f, &face.inputs, &self.counts);
        tree::ask_nothing_in_vain(&mut f);
        if *to == (Target::Direct { exact: false }) {
            fused::leave_out_nothing(&mut f);
            fused::add_products_to_what_is_there(&mut f);
        }
        if matches!(to, Target::Direct { .. }) {
            places::tell_addresses_where_they_are_used(&mut f);
            if canon::ask_at_the_end_what_is_begun_anyway(&mut f) {
                tree::settle_edges(&mut f);
            }
            endless::every_loop_has_a_way_out(&mut f);
            f.compact();
        }
        rare::work_out_where_it_is_told(&mut f);
        let f = &f;
        let jumps = match to {
            Target::Vulkan(_) => tree::Jumps::Merged,
            Target::Text(tongue) => tongue.jumps(),
            Target::Direct { .. } => tree::Jumps::None,
        };
        let mut tree = tree::tree(f, jumps);
        let deepest = if *to == Target::Text(Tongue::Metal) { DEEPEST } else { DEEPEST_IN_BROWSERS };
        if (!text || matches!(face.stage, Stage::Kernel(_))) && tree::depth(&tree.steps) > deepest {
            tree = tree::tree_that_asks_ways_in_a_row(f, jumps);
        }
        if text && tree::depth(&tree.steps) > deepest {
            let decl = &self.module.decls[FuncId(0)];
            return Err(Refusal { message: format!("has more than {deepest} conditions and loops inside of each other, browsers do not take that"), span: decl.span });
        }
        let mut s = Shader::new(&self.module, f, face, tree, if text { &text::repeats } else if matches!(to, Target::Direct { .. }) { &dxil::repeats } else { &spirv::repeats }, text, *to == Target::Text(Tongue::Metal), &by_own)?;
        s.is_exact = self.is_exact;
        Ok(match to {
            Target::Text(tongue) => Code::Text(text::print(&s, *tongue, name, own::all_written(&self.own, self, *tongue, &face.inputs, &s.reads)?)?),
            Target::Vulkan(v) => Code::Words(spirv::print(&s, v, name)?),
            Target::Direct { exact } => dxil::print(&s, *exact).map(|(code, places)| Code::Bytes(code, places))?,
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
    let ready = ready(m, id, to)?;
    Ok(Made { code: ready.write(face, name, to)?, troubles: ready.troubles })
}

