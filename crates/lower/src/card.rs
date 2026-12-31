use crate::cx::*;
use crate::layout::*;
use crate::finished::Finished;
use crate::{Opts, Returning};
use dream_base::written::base_name;
use dream_base::{Diag, FxHashSet, Span, Symbol};
use dream_gpu::half::{TO_HALF, TO_WIDE};
use dream_gpu::{Access, Code, Count, Input, Interface, Output, Ready, Refusal, Sizes, Stage, Target, Tongue, Vulkan, Within};
use dream_ir::describe::Describe;
use dream_ir::{Builder, Callee, CastOp, Cc, FuncAttrs, FuncId, Function, Inst, Module, Param, Sig, TrapCode, Type, Value};
use dream_obj::{Arch, Os};
use dream_thir::reads::{Read, Reads, What, note, replay, tracked};
use dream_thir::{DefId, DefKind, FloatTy, IntTy, Ty, TyKind};
use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Default, PartialEq, Debug)]
pub struct Made {
    pub code: Vec<u8>,
    pub facts: Vec<u8>,
}

#[derive(Default)]
pub struct Card {
    pub made: Made,
    pub least: u8,
    pub otherwise: Option<(u32, Made)>,
    pub troubles: String,
    pub early: Option<Function>,
    pub reads: Reads,
}

const DONE_EARLY: [usize; 3] = [8, 4, 4];
const DONE_EARLY_ON_PAGES: usize = 4;

const NEAR: &str = "near";
const LEAST_NEAR: i64 = 4;
const REFUSED: &str = "E0911";
const PICTURES: u32 = 8;
const CANVAS: u32 = 24;
const GIVEN: u32 = 18;
const TROUBLE: u32 = 7;
const TROUBLE_DRAWN: u32 = 20;
const TROUBLE_DIRECT: u32 = 6;
const NOWHERE: u8 = 255;
const MOST_BUFFERS: [u32; 3] = [7, 4, 4];
const MOST_PICTURES: [u32; 3] = [4, 4, 4];
const MOST_PUSHED: [u32; 3] = [128, 64, 64];
const MOST_GIVEN: u64 = 4096;
const MOST_LEAVES: usize = 60;
const MOST_LOCATIONS: u32 = 15;
const MOST_TARGETS: u32 = 8;

#[derive(Clone, Copy)]
pub(crate) struct Leaf {
    pub ty: Type,
    pub at: u32,
    pub rest: u8,
    pub is_half: bool,
}

impl Leaf {
    fn is_float(&self) -> bool {
        self.is_half || self.ty == Type::F32
    }
    fn handed_on(&self) -> Type {
        if self.is_float() { Type::F32 } else { Type::I32 }
    }
}

fn is_shown(name: &str) -> bool {
    ["picture", "shadow", "numbers"].iter().any(|k| name.starts_with(k))
}

const OR: &str = ", or ";
const MOVED: u32 = 1;

type Moved = RefCell<Vec<(Span, Span)>>;

fn before_the_move(moved: &Moved, span: Span) -> (Span, Span) {
    if span.hi != MOVED { (span, span) } else { moved.borrow().get((u32::MAX - span.lo) as usize).copied().unwrap_or((span, span)) }
}

#[derive(Clone, Copy)]
enum Sort {
    Kernel,
    Vertex,
    Fragment,
}

fn told(code: TrapCode) -> &'static str {
    match code {
        TrapCode::Bounds => "index out of bounds",
        TrapCode::Overflow => "integer overflow",
        TrapCode::DivZero => "division by zero",
        TrapCode::Assert => "assertion failed",
        TrapCode::Shift => "shift amount out of range",
        TrapCode::Cast => "value does not fit the target type",
        TrapCode::Expect => "expected a value",
        TrapCode::Unfit => "two runs could write one place",
        _ => "panic",
    }
}

pub(crate) fn leaves(l: Lay, at: u32, out: &mut Vec<Leaf>) -> Result<(), String> {
    if out.len() > MOST_LEAVES {
        return Err("more numbers than a vertex can pass on".into());
    }
    match &l.kind {
        _ if l.zero() => {}
        Kind::Scalar if l.n() == 1 && !l.comps[0].ty.is_vector() && !l.comps[0].ty.is_ptr() && l.comps[0].ty.scalar_bits() <= 32 => out.push(Leaf { ty: l.comps[0].ty, at, rest: 0, is_half: crate::half::is_half(l.ty) }),
        Kind::Struct(fields) => {
            for f in fields {
                leaves(f.lay, at + f.off, out)?;
            }
        }
        Kind::Array { elem, count } => {
            let from = out.len();
            for k in 0..*count {
                leaves(elem, at + k as u32 * elem.size as u32, out)?;
            }
            if matches!(elem.kind, Kind::Scalar) && out.len() - from <= 4 {
                out[from..].iter_mut().rev().enumerate().for_each(|(k, l)| l.rest = k as u8);
            }
        }
        _ => return Err("something else than numbers of 32 bits or less".into()),
    }
    Ok(())
}

fn half_call(m: &mut Module, name: &str) -> FuncId {
    let (from, to) = if name == TO_WIDE { (Type::I16, Type::F32) } else { (Type::F32, Type::I16) };
    m.find(name).unwrap_or_else(|| m.declare(name, Sig { params: vec![Param::new(from)], rets: vec![to], ..Sig::default() }, FuncAttrs::default()))
}

fn seats(all: &[Leaf]) -> Vec<(u32, u8)> {
    let apart = seated(all, true);
    if apart.last().is_some_and(|l| l.0 >= MOST_LOCATIONS) { seated(all, false) } else { apart }
}

fn seated(all: &[Leaf], keeps_together: bool) -> Vec<(u32, u8)> {
    let (mut location, mut part, mut old) = (0, 0, None);
    let mut within = 0;
    let place = |l: &Leaf| {
        let kind = l.is_float();
        let starts = within == 0;
        within = l.rest;
        if old.is_some_and(|o| o != kind) || part == 4 || keeps_together && starts && part + l.rest >= 4 {
            (location, part) = (location + 1, 0);
        }
        old = Some(kind);
        part += 1;
        (location, part - 1)
    };
    all.iter().map(place).collect()
}

fn is_wanted(shaders: &str) -> bool {
    std::env::var_os("DREAM_SHADERS").is_some_and(|s| s == shaders)
}

impl<'a> Cx<'a> {
    pub(crate) fn card(&self, asks: DefId, glue: DefId, stage: &str, group: u32, span: Span) -> Option<Arc<Card>> {
        let known = self.cards.lock().unwrap().get(&glue).cloned();
        if let Some(known) = known {
            known.iter().for_each(|c| replay(&c.reads));
            return known;
        }
        let (made, reads) = tracked(|| {
            self.p.changeable.note(asks);
            self.make_card(glue, stage, group, span)
        });
        let made = made.map(|c| Arc::new(Card { reads, ..c }));
        self.cards.lock().unwrap().entry(glue).or_insert(made).clone()
    }

    fn note_all(&self, bodies: &crate::Lowered) {
        for read in bodies.iter().flat_map(|b| &b.1.reads[..]) {
            if let What::Summary(d) = read.what()
                && *read != Read::tests()
            {
                self.p.changeable.note(d);
            }
            note(*read);
        }
        for id in 0..self.inst_count() {
            let inst = self.inst_of(FuncId(id as u32));
            replay(&inst.reads);
            if inst.key.def.is_some() {
                self.p.changeable.note(inst.key.def);
            }
        }
    }

    fn make_card(&self, glue: DefId, stage: &str, group: u32, span: Span) -> Option<Card> {
        let target = self.opts.target;
        let to = match target.os {
            Os::Web => Target::Text(Tongue::Wgsl),
            os if os.is_apple() || is_wanted("metal") => Target::Text(Tongue::Metal),
            _ if is_wanted("direct3d") => Target::Direct { exact: false },
            Os::Windows if !self.draws_with_vulkan() => Target::Direct { exact: false },
            Os::Windows => Target::Vulkan(Vulkan::default()),
            Os::Linux | Os::Android | Os::FreeBsd if target.arch != Arch::Wasm32 => Target::Vulkan(Vulkan::default()),
            _ => {
                self.error(REFUSED, span, format!("functions for graphics cards are not made for {target} yet"));
                return None;
            }
        };
        let near = stage == NEAR;
        let opts = Opts { near, target, laws: self.opts.laws, contracts: self.opts.contracts, inline: self.opts.inline, card: true, returning: Returning::Never, ..Opts::default() };
        let child = self.beside(opts);
        let (root, _) = child.inst(InstKey { def: glue, part: Part::Fn, args: &[] });
        let bodies = crate::run_queue(&child);
        child.note_all(&bodies);
        if near && !child.asked_near.load(std::sync::atomic::Ordering::Relaxed) {
            return Some(Card::default());
        }
        let found = std::mem::take(&mut *child.diags.lock().unwrap());
        if !found.is_empty() {
            self.diags.lock().unwrap().extend(found);
            return None;
        }
        let module = crate::assemble(&child, bodies, root).module;
        let sort = match stage {
            "vertex" => Sort::Vertex,
            "fragment" => Sort::Fragment,
            _ => Sort::Kernel,
        };
        child.translated(module, glue, sort, group, to).map_err(|r| self.refuse(span, r)).ok()
    }

    fn draws_with_vulkan(&self) -> bool {
        self.has_host("vulkan") && !self.has_host("direct")
    }

    pub fn has_host(&self, name: &str) -> bool {
        self.p.defs.iter().any(|d| d.kind == DefKind::Module && d.name.as_str() == name && d.parent.is_some() && self.p.defs[d.parent].name.as_str() == "gpu")
    }

    fn refuse(&self, span: Span, r: Refusal) {
        let at = if r.span.is_none() { span } else { self.sources.called(r.span) };
        let d = Diag::error(REFUSED, at, format!("this function runs on the graphics card, but {}", r.message));
        let d = if let Some(instead) = instead_of(&r.message) { d.note(instead) } else { d };
        self.error_once(if at == span { d } else { d.label(span, "the function for the graphics card") });
    }

    pub(crate) fn say_on_card(&self, at: Span, text: String) {
        let mut said = self.said_on_card.lock().unwrap();
        let all = said.entry(at).or_default();
        if all.is_empty() {
            *all = text;
        } else if !all.split(OR).any(|x| x == text) {
            *all = [std::mem::take(all), text].join(OR);
        }
    }

    fn is_told(&self, span: Span) -> bool {
        !span.is_none() && !self.sources.file_of(span.lo).is_some_and(|f| self.sources.file(f).module.starts_with("std."))
    }

    fn translated(&self, module: Module, glue: DefId, sort: Sort, group: u32, by: Target) -> Result<Card, Refusal> {
        let moved = RefCell::new(vec![]);
        self.translated_with(module, glue, sort, group, by, &moved).map_err(|r| Refusal { span: before_the_move(&moved, r.span).1, ..r })
    }

    fn told(&self, moved: &Moved, own: Span, site: Span) -> Span {
        let (from, now) = before_the_move(moved, own);
        if self.is_told(now) {
            return own;
        }
        if site.is_none() || !self.said_on_card.lock().unwrap().contains_key(&from) {
            return site;
        }
        let mut all = moved.borrow_mut();
        let k = all.iter().position(|x| *x == (from, site)).unwrap_or_else(|| {
            all.push((from, site));
            all.len() - 1
        });
        Span { lo: u32::MAX - k as u32, hi: MOVED }
    }

    fn passes_no_promise(&self, t: Ty) -> Result<(), String> {
        let (mut open, mut seen) = (vec![t], FxHashSet::default());
        while let Some(t) = open.pop() {
            if !seen.insert(t) {
                continue;
            }
            match t.kind() {
                TyKind::Array(x, _) => open.push(x),
                TyKind::Tuple(ts) => open.extend(ts),
                TyKind::Adt(d, args) => {
                    let Some(a) = self.p.adts.get(&d) else { continue };
                    if a.invariant.is_some() && !self.p.is_std(d) {
                        return Err(format!("a vertex passes on a `{}`, and its `invariant` is not sure to hold between the vertices, or beside them: pass on the numbers, and build it from them after a check", self.p.ty_str(t)));
                    }
                    open.extend(args);
                    open.extend(a.variants.iter().flat_map(|v| &v.fields).map(|f| f.ty.subst(args)).filter(|t| !matches!(t.kind(), TyKind::Ptr(_))));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn counts_of(&self, params: &[dream_thir::Param]) -> Vec<Count> {
        let at = |name: &str| params.iter().position(|p| base_name(p.name) == name);
        let Some(given) = at("given") else { return vec![] };
        let TyKind::Adt(_, [own]) = params[given].ty.kind() else { return vec![] };
        let TyKind::Adt(d, _) = own.kind() else { return vec![] };
        let l = self.layout(*own);
        let size = |k: usize| if let TyKind::Adt(_, [t]) = params[k].ty.kind() { self.layout(*t).size as u32 } else { 0 };
        let fields = &self.p.adts[&d].variants[0].fields;
        fields.iter().zip(l.fields()).filter_map(|(f, lay)| {
            let buffer = at(&format!("b{}", f.name.as_str().strip_prefix('n')?))?;
            (lay.lay.size == 4).then(|| Count { buffer: buffer as u32, given: given as u32, at: lay.off, size: size(buffer) })
        }).collect()
    }

    fn translated_with(&self, mut module: Module, glue: DefId, sort: Sort, group: u32, by: Target, moved: &Moved) -> Result<Card, Refusal> {
        let (group, down) = (group & 0xffff, (group >> 16).max(1));
        let wrong = |message: String| Refusal { message, span: Span::NONE };
        let own = module.entry.unwrap();
        let k = sort as usize;
        let by_metal = by == Target::Text(Tongue::Metal);
        let first = if matches!(sort, Sort::Fragment) { MOST_BUFFERS[1] } else { 0 };
        let first_picture = PICTURES + if matches!(sort, Sort::Fragment) { MOST_PICTURES[1] } else { 0 };
        let (mut buffers, mut pictures, mut given) = (0, 0, 0u64);
        let mut early_at = 0;
        let mut inputs = vec![];
        let mut sig = Sig::default();
        let (mut seen, mut to) = (vec![], None);
        let pointee = |t: Ty| match t.kind() {
            TyKind::Adt(_, [t]) => self.layout(*t),
            _ => self.layout(Ty::UNIT),
        };
        let params = &self.p.sig(glue).params;
        for p in params {
            let name = base_name(p.name);
            let pointer = Param { flags: Param::NOALIAS | Param::NONNULL, ..Param::new(self.pointer()) };
            match name {
                "given" => {
                    let l = pointee(p.ty);
                    given = l.size;
                    early_at = l.fields().iter().rev().nth(params.iter().filter(|p| is_shown(base_name(p.name))).count()).map_or(0, |f| f.off);
                    inputs.push(Input::Given);
                    sig.params.push(Param { deref: given as u32, ..pointer });
                }
                "vertex" | "instance" | "index" => {
                    inputs.push(match name {
                        "vertex" => Input::Vertex,
                        "instance" => Input::Instance,
                        _ => Input::Index,
                    });
                    sig.params.push(Param::new(Type::I32));
                }
                "column" | "row" => {
                    inputs.push(if name == "column" { Input::Column } else { Input::Row });
                    sig.params.push(Param::new(Type::I32));
                }
                "canvas" => {
                    inputs.push(Input::Canvas { place: CANVAS });
                    sig.params.push(pointer);
                }
                "lane" | "group" => {
                    inputs.push(if name == "lane" { Input::Lane } else { Input::Group });
                    sig.params.push(Param::new(Type::I32));
                }
                "x" | "y" => {
                    inputs.push(Input::Pixel((name == "y") as u8));
                    sig.params.push(Param::new(Type::F32));
                }
                "front" => {
                    inputs.push(Input::Front);
                    sig.params.push(Param::new(Type::B1));
                }
                "seen" => {
                    self.passes_no_promise(p.ty).map_err(wrong)?;
                    leaves(pointee(p.ty), 0, &mut seen).map_err(|e| wrong(format!("a vertex passes on {e}; it can be a struct of numbers and arrays of them")))?;
                    for ((location, part), l) in seats(&seen).into_iter().zip(&seen) {
                        inputs.push(Input::Seen { location, part });
                        sig.params.push(Param::new(l.handed_on()));
                    }
                }
                "to" => {
                    if matches!(sort, Sort::Vertex) {
                        self.passes_no_promise(p.ty).map_err(wrong)?;
                    }
                    to = Some(pointee(p.ty));
                }
                _ if is_shown(name) => {
                    let place = first_picture + pictures;
                    inputs.push(match &name[..1] {
                        "s" => Input::Shadow { place },
                        "n" => Input::Numbers { place },
                        _ => Input::Picture { place },
                    });
                    sig.params.push(pointer);
                    pictures += 1;
                }
                _ => {
                    let size = pointee(p.ty).size as u32;
                    inputs.push(Input::Buffer { place: first + buffers, access: Access::Reads, size });
                    sig.params.push(Param { align_log2: size.trailing_zeros().min(2) as u8, ..pointer });
                    buffers += 1;
                }
            }
        }
        if buffers > MOST_BUFFERS[k] {
            return Err(wrong(format!("it takes {buffers} buffers; it can take {}", MOST_BUFFERS[k])));
        }
        if pictures > MOST_PICTURES[k] {
            return Err(wrong(format!("it takes {pictures} pictures; it can take {}", MOST_PICTURES[k])));
        }
        if given > MOST_GIVEN {
            return Err(wrong(format!("the values given to it take {given} bytes; it can take {MOST_GIVEN}, and more in a slice")));
        }
        let mut outputs = vec![];
        let mut made = vec![];
        if let Some(l) = to {
            match sort {
                Sort::Vertex => {
                    let [at, rest] = l.fields() else { return Err(wrong("a vertex has no place".into())) };
                    leaves(at.lay, at.off, &mut made).map_err(wrong)?;
                    outputs.extend((0..4).map(Output::Position));
                    let mut passed = vec![];
                    leaves(rest.lay, rest.off, &mut passed).map_err(|e| wrong(format!("a vertex passes on {e}; it can be a struct of numbers and arrays of them")))?;
                    outputs.extend(seats(&passed).into_iter().map(|(location, part)| Output::Seen { location, part }));
                    made.extend(passed);
                }
                _ => {
                    outputs.push(Output::Keeps);
                    self.painted_by(l, &mut outputs, &mut made).map_err(wrong)?;
                }
            }
            sig.rets = made.iter().map(Leaf::handed_on).collect();
            if !matches!(sort, Sort::Vertex) {
                sig.rets.insert(0, Type::B1);
            }
        }
        let shader = self.entry(&mut module, own, sig, params, &seen, to, &made, sort, group);
        if by_metal { dream_gpu::half::stay(&mut module) } else { dream_gpu::half::write_out(&mut module) }
        let is_free = matches!(by, Target::Vulkan(_) | Target::Direct { .. }) || !self.opts.contracts;
        let may_tell = matches!(sort, Sort::Kernel) || is_free && !(matches!(sort, Sort::Vertex) && by == Target::Text(Tongue::Wgsl));
        let given_param = params.iter().position(|p| base_name(p.name) == "given").unwrap_or(0);
        let counts = if matches!(sort, Sort::Kernel) { self.counts_of(params) } else { vec![] };
        let stands_in = matches!(by, Target::Vulkan(_) | Target::Text(Tongue::Metal)) && !self.opts.near && self.asked_near.load(std::sync::atomic::Ordering::Relaxed);
        let narrow = self.opts.target.is_narrow();
        let (key, spans) = {
            let mut d = Describe::of_all(&module, |name| name.starts_with("gpu."));
            for span in &d.spans.items {
                d.out.write_u8(self.is_told(*span) as u8 | (self.said_on_card.lock().unwrap().contains_key(span) as u8) << 1);
            }
            let made: Vec<(Type, bool, u32)> = made.iter().map(|l| (l.ty, l.is_half, l.at)).collect();
            (shader, k, group, down, by, &inputs, &outputs, made, &counts).hash(&mut d.out);
            (buffers, pictures, given, given_param, early_at, may_tell, stands_in, narrow).hash(&mut d.out);
            (d.finish(), d.spans)
        };
        if let Some(found) = self.bodies.finished_shader(key).and_then(|f| Finished::unpacked(f, &spans.items)) {
            return Ok(self.with_places(found));
        }
        let between = seats(&seen).iter().zip(&seen).filter(|((location, _), l)| l.is_float() && *location < 32).fold(0u32, |all, ((location, _), _)| all | 1 << location);
        let (mut joined, steady) = dream_gpu::joined_for(&module, shader, &inputs, &outputs, &|own, site| self.told(moved, own, site), &by, if may_tell { dream_gpu::Fails::Tells } else if matches!(sort, Sort::Fragment) { dream_gpu::Fails::Drops } else { dream_gpu::Fails::Stops })?;
        let least = dream_gpu::take_least(&mut joined).max(LEAST_NEAR) as u8;
        let shared = joined.bodies[shader].as_ref().unwrap().sig.params[inputs.len()..].iter();
        inputs.extend(shared.enumerate().map(|(k, p)| Input::Shared { place: k as u32, access: Access::Reads, size: p.deref }).collect::<Vec<_>>());
        let sizes = Sizes { given: given_param, from: early_at as i32 + DONE_EARLY[k] as i32 * 4, to: given as i32 };
        let mut ready = dream_gpu::ready_with(&joined, shader, &by, Some(sizes), counts)?;
        if matches!(sort, Sort::Kernel) {
            if by != Target::Text(Tongue::Wgsl) {
                let at = |i: &Input| match i {
                    Input::Index | Input::Column => Some(0),
                    Input::Row => Some(4),
                    _ => None,
                };
                ready.within = inputs.iter().enumerate().filter_map(|(input, i)| Some(Within { input, at: at(i)? })).collect();
            }
        }
        if matches!(sort, Sort::Fragment) {
            ready.leaves_early(0);
        }
        let early = match by {
            Target::Vulkan(_) => ready.done_early_below(MOST_PUSHED[k], given_param, early_at, DONE_EARLY[k], narrow, !stands_in),
            Target::Text(Tongue::Wgsl) => ready.done_early(given_param, early_at, DONE_EARLY_ON_PAGES, narrow, !stands_in),
            _ => ready.done_early(given_param, early_at, DONE_EARLY[k], narrow, !stands_in),
        };
        let (early, other) = early.map_or((None, None), |e| (Some(e.f), e.otherwise));
        let name = if by_metal { "shader" } else { "main" };
        let touched = [Some(&ready), other.as_ref().map(|o| &o.1)].map(|r| r.map(Ready::uses));
        let made = |ready: &Ready| -> Result<Made, Refusal> {
            let given = ready.reads_of(given_param, given as u32).next_multiple_of(16).min(given as u32);
            let pushed = given <= MOST_PUSHED[k];
            let to = match by {
                Target::Vulkan(v) => Target::Vulkan(Vulkan { given_is_pushed: pushed, given_offset: if matches!(sort, Sort::Fragment) { MOST_PUSHED[1] } else { 0 }, ..v }),
                other => other,
            };
            let mut inputs = inputs.clone();
            let mut facts = vec![0, NOWHERE, NOWHERE, buffers as u8, pictures as u8, given.div_ceil(16).min(255) as u8];
            for (k, (i, used)) in inputs.iter_mut().zip(ready.uses()).enumerate() {
                if let Input::Buffer { access, .. } = i {
                    *access = used.unwrap_or(Access::Reads);
                    let told = |used: Option<Access>| match used {
                        None => 0,
                        Some(Access::Reads) => 1,
                        Some(Access::Writes) => 2,
                        Some(Access::Shares) => 3,
                    };
                    facts.push(touched.iter().flatten().map(|all| told(all[k])).max().unwrap());
                }
                if let Input::Shared { access, .. } = i {
                    *access = used.unwrap_or(Access::Reads);
                }
            }
            facts.extend(inputs.iter().filter_map(|i| match i {
                Input::Picture { .. } => Some(0),
                Input::Shadow { .. } => Some(1),
                Input::Numbers { .. } => Some(2),
                _ => None,
            }));
            if matches!(sort, Sort::Fragment) {
                let kinds: Vec<u8> = outputs[1..].iter().zip(&made).filter_map(|(o, l)| matches!(o, Output::Color { part: 0, .. }).then_some(!l.is_float() as u8)).collect();
                facts.push(kinds.len() as u8);
                facts.extend(kinds);
                facts.push(outputs.contains(&Output::Depth) as u8);
            }
            let settled = ready.settled(&mut inputs)?;
            let ready = settled.as_ref().unwrap_or(ready);
            let given_at = GIVEN + matches!(sort, Sort::Fragment) as u32;
            let tells = may_tell && (!matches!(sort, Sort::Fragment) || ready.colors_all(0) && !outputs.contains(&Output::Depth));
            let trouble = (tells && ready.stops() > 0).then_some(match (sort, by) {
                (Sort::Kernel, _) => TROUBLE,
                (_, Target::Direct { .. }) => TROUBLE_DIRECT + matches!(sort, Sort::Fragment) as u32,
                _ => TROUBLE_DRAWN + matches!(sort, Sort::Fragment) as u32,
            });
            facts[0] = pushed as u8;
            facts[1] = if given == 0 { NOWHERE } else { given_at as u8 };
            facts[2] = trouble.map_or(NOWHERE, |t| t as u8);
            let face = Interface {
                stage: match sort {
                    Sort::Kernel => Stage::Kernel(group),
                    Sort::Vertex => Stage::Vertex,
                    Sort::Fragment => Stage::Fragment,
                },
                down,
                group: 0,
                inputs,
                outputs: outputs.clone(),
                given,
                given_at,
                count_at: (matches!(sort, Sort::Kernel) && down == 1).then_some(0),
                trouble,
            };
            let code = match ready.write(&face, name, &to)? {
                Code::Text(mut t) => {
                    if by == Target::Text(Tongue::Wgsl) {
                        t = dream_gpu::dense::wgsl(&t);
                    }
                    t.extend(std::iter::repeat_n(' ', t.len().next_multiple_of(4) - t.len()));
                    t.into_bytes()
                }
                Code::Bytes(b, places) => {
                    facts.extend(places.iter().flat_map(|p| p.to_le_bytes()));
                    b
                }
                Code::Words(w) => w.iter().flat_map(|w| w.to_le_bytes()).collect(),
            };
            if !matches!(sort, Sort::Kernel) && by != Target::Text(Tongue::Wgsl) {
                facts.extend((steady | between).to_le_bytes());
            }
            Ok(Made { code, facts })
        };
        let otherwise = other.map(|(at, r)| Ok((at, made(&r)?))).transpose()?;
        let made = made(&ready)?;
        let troubles = ready.troubles.iter().map(|t| {
            let (own, site) = before_the_move(moved, t.span);
            (t.code, own, site)
        }).collect();
        let finished = Finished { made, least, otherwise, early, troubles };
        if let Some(packed) = finished.packed(&spans) {
            self.bodies.keep_shader(key, &packed);
        }
        Ok(self.with_places(finished))
    }

    fn with_places(&self, finished: Finished) -> Card {
        let Finished { made, least, otherwise, early, troubles } = finished;
        let told = |(code, own, site): (TrapCode, Span, Span)| {
            let place = self.place_of(self.sources.called(site));
            let said = self.said_on_card.lock().unwrap().get(&own).filter(|_| code == TrapCode::Panic).map(|s| s.replace('\n', " "));
            let what = said.unwrap_or_else(|| told(code).to_string());
            if place.is_empty() { what } else { format!("{place}: {what}") }
        };
        let troubles: Vec<String> = troubles.into_iter().map(told).collect();
        Card { made, least, otherwise, troubles: troubles.join("\n"), early, reads: Reads::default() }
    }

    fn painted_by(&self, l: Lay, outputs: &mut Vec<Output>, made: &mut Vec<Leaf>) -> Result<(), String> {
        let is_depth = |l: Lay| matches!(l.ty.kind(), TyKind::Adt(d, _) if self.p.defs[d].name.as_str() == "Depth" && self.p.path(d) == "std.shader.Depth");
        let several = match &l.kind {
            Kind::Struct(all) if !is_depth(l) => all.iter().map(|f| (f.lay, f.off)).collect(),
            _ => vec![(l, 0)],
        };
        let mut target = 0;
        for (l, off) in several {
            let from = made.len();
            leaves(l, off, made)?;
            let parts = made.len() - from;
            if is_depth(l) {
                if outputs.contains(&Output::Depth) {
                    return Err("it sets the depth twice".into());
                }
                outputs.push(Output::Depth);
                continue;
            }
            let of = if let TyKind::Array(of, _) = l.ty.kind() { of } else { l.ty };
            let is_number = matches!(of.kind(), TyKind::Float(FloatTy::F16 | FloatTy::F32) | TyKind::Int(IntTy::U32));
            if !is_number || !(1..=4).contains(&parts) {
                return Err(format!("it returns `{}` for a picture: a pixel is one to four `f32`, `f16` or `u32`, `[f32; 4]` or `[u32; 2]`", self.p.ty_str(l.ty)));
            }
            outputs.extend((0..parts as u8).map(|part| Output::Color { target, part }));
            target += 1;
        }
        match target {
            0 => Err("it returns nothing for a picture".into()),
            1..=MOST_TARGETS => Ok(()),
            _ => Err(format!("it draws into {target} pictures at once; it can draw into {MOST_TARGETS}")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn entry(&self, module: &mut Module, own: FuncId, sig: Sig, params: &[dream_thir::Param], seen: &[Leaf], to: Option<Lay>, made: &[Leaf], sort: Sort, group: u32) -> FuncId {
        let id = module.declare("shader", sig.clone(), FuncAttrs::default());
        let narrow = module.narrow;
        let rets = module.decls[own].sig.rets.clone();
        let halves = [TO_WIDE, TO_HALF].map(|name| seen.iter().chain(made).any(|l| l.is_half).then(|| half_call(module, name)));
        let converted = |b: &mut Builder, name: &str, v: Value, to: Type| b.call(Callee::Func(halves[(name == TO_HALF) as usize].unwrap()), &[to], &[v])[0];
        let mut f = Function { sig, attrs: FuncAttrs { narrow, ..FuncAttrs::default() }, ..Function::default() };
        let mut b = Builder::start(&mut f);
        let room = |b: &mut Builder, l: Lay| {
            let s = b.slot((l.size as u32).max(4), l.align.max(4));
            b.ins(Inst::SlotAddr(s, 0))
        };
        let (mut at, mut args, mut result) = (0, vec![], Value::NONE);
        for p in params {
            match base_name(p.name) {
                "seen" => {
                    let TyKind::Adt(_, [t]) = p.ty.kind() else { unreachable!() };
                    let place = room(&mut b, self.layout(*t));
                    for l in seen {
                        let v = b.param(at);
                        at += 1;
                        let v = match () {
                            _ if l.is_half => converted(&mut b, TO_HALF, v, Type::I16),
                            _ if l.ty.is_int() && l.ty != Type::I32 => b.cast(CastOp::Trunc, l.ty, v),
                            _ => v,
                        };
                        b.store(v, place, l.at as i32);
                    }
                    args.push(place);
                }
                "to" => {
                    result = room(&mut b, to.unwrap());
                    args.push(result);
                }
                name => {
                    let v = b.param(at);
                    if name == "lane" {
                        let n = b.iconst(Type::I32, group as i64);
                        let c = b.ins(Inst::Cmp(Cc::Ult, v, n));
                        b.emit(Inst::Assume(c));
                    }
                    args.push(v);
                    at += 1;
                }
            }
        }
        let mut given = b.call(Callee::Func(own), &rets, &args);
        for l in made {
            let v = b.load(l.ty, result, l.at as i32);
            given.push(match () {
                _ if l.is_half => converted(&mut b, TO_WIDE, v, Type::F32),
                _ if l.ty.is_int() && l.ty != Type::I32 => b.cast(CastOp::Zext, Type::I32, v),
                _ => v,
            });
        }
        if matches!(sort, Sort::Kernel) {
            given.clear();
        }
        b.ret(&given);
        module.define(id, f);
        id
    }

    pub(crate) fn card_call(&self, name: Symbol, params: Vec<Type>, rets: &[Type]) -> FuncId {
        let sig = Sig { params: params.into_iter().map(Param::new).collect(), rets: rets.to_vec(), ..Sig::default() };
        self.inst(InstKey { def: DefId::NONE, part: Part::Import(name, crate::c::kept(sig)), args: &[] }).0
    }
}

fn instead_of(what: &str) -> Option<&'static str> {
    const ALL: [(&str, &str); 11] = [
        ("which calls itself", "write it as a loop; what it has to remember goes into an array of a fixed length, such as `[u32; 32]`"),
        ("`f64`", "write `f32`, or calculate it on the processor and hand over the result"),
        ("the address of a function", "call each function by its name, and choose between them with a `match` over a number"),
        ("chooses between two pictures", "read both and choose between the colors"),
        ("which part of a picture", "write the number of the part as a constant, one call for each in a `match`"),
        ("how a picture is read", "write one call for each way, in the two branches of an `if`"),
        ("which programs change while they run", "hand its value over as a parameter"),
        ("which holds addresses", "a table of numbers can be read there, a table of texts or of slices cannot: write all values in one array and where each part begins in a second one"),
        ("fails with an error", "write what went wrong into a buffer, and read it after the card has finished"),
        ("an address out of memory", "keep the place of a value as a `u32`, and take it out of the slice with that"),
        ("an address in memory", "keep the place of a value as a `u32`, and take it out of the slice with that"),
    ];
    ALL.iter().find(|x| what.contains(x.0)).map(|x| x.1)
}
