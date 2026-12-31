use crate::behind::Content;
use crate::scan::Until;
use crate::call::Operand;
use crate::cx::*;
use crate::fx::*;
use crate::layout::*;
use crate::made::{Within, is_within};
use crate::ssa::*;
use dream_base::{Diag, FxHashMap, FxHashSet, List, SourceMap, Span, Symbol};
use dream_interp::comptime::{self, Case, Count, Field, Shape};
use dream_interp::{Host, HostMem, Limits, NoHost, Stop, Val, Vm};
use dream_ir::{BinOp as B, Cc, Global, Hint, Inst, Sym, Type, Value};
use crate::Assembled;
use dream_thir::reads::{Reads, What, replay, tracked};
use dream_thir::*;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::Ordering;

pub const WHOLE: u32 = u32::MAX;
const STATIC_BYTES: u64 = 1 << 26;
pub(crate) const FUEL: u64 = 4_000_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstLink {
    Blob(usize),
    Func(InstKey),
    Table(Content, Option<Ty>),
}
#[derive(Clone, Debug)]
pub struct ConstBlob {
    pub data: Vec<u8>,
    pub align_log2: u8,
    pub links: Vec<(u32, ConstLink, i64)>,
}
pub type ConstImage = Vec<ConstBlob>;


pub const READ_PACKAGE: i64 = 1 << 30;

#[derive(Clone)]
pub struct Failure {
    pub code: &'static str,
    pub span: Span,
    pub stopped_at: Span,
    pub message: String,
    pub inside: Vec<Diag>,
}
impl Failure {
    fn plain(message: String) -> Failure {
        Failure { code: "E0903", span: Span::NONE, stopped_at: Span::NONE, message, inside: vec![] }
    }
}
struct Sandbox<'a> {
    sources: &'a SourceMap,
    has_files: bool,
    refused: Rc<RefCell<Option<Failure>>>,
}
impl Sandbox<'_> {
    fn read_package(&mut self, mem: &mut dyn HostMem, a: &[i64]) -> Result<i64, Stop> {
        let name = mem.read(a[2] as u64, a[3] as u64)?;
        let name = String::from_utf8_lossy(&name);
        let (package, source) = self.sources.files_for(self.sources.writer(a[5] as u32));
        let source = source.as_path();
        let answer = match a[1] {
            0 => package.text(source, &name).and_then(|t| place(mem, &t)),
            1 => package.bytes(source, &name).and_then(|t| place(mem, &t)),
            2 => package.list(source, &name).and_then(|names| {
                let mut table = vec![];
                for n in names.iter() {
                    table.extend(words(place(mem, n.as_bytes())?));
                }
                Ok([place(mem, &table)?[0], names.len() as u64])
            }),
            _ => package.has(source, &name).map(|found| [found as u64, 0]),
        };
        match answer {
            Ok(answer) => {
                mem.write(a[4] as u64, &words(answer))?;
                Ok(0)
            }
            Err(message) => {
                *self.refused.borrow_mut() = Some(Failure { code: "E0318", span: Span::new(a[5] as u32, a[6] as u32), ..Failure::plain(message.clone()) });
                Err(Stop::Unsupported(message))
            }
        }
    }
}
fn words(two: [u64; 2]) -> Vec<u8> {
    two.iter().flat_map(|w| w.to_le_bytes().into_iter().take(dream_base::word::bytes() as usize)).collect()
}
fn place(mem: &mut dyn HostMem, bytes: &[u8]) -> Result<[u64; 2], String> {
    let at = mem.alloc(bytes.len().max(1) as u64, 16).and_then(|at| mem.write(at, bytes).map(|()| at));
    at.map(|at| [at, bytes.len() as u64]).map_err(|_| "there is not enough memory for the file".into())
}
impl Host for Sandbox<'_> {
    fn call(&mut self, mem: &mut dyn HostMem, f: dream_ir::FuncId, name: &str, args: &[Val]) -> Result<Result<Vec<Val>, Vec<Val>>, Stop> {
        let name = dream_interp::wasm::plain(name);
        if name == "extern.panic@dream" {
            let text = mem.read(args[0].w[0], args[1].w[0])?;
            return Err(Stop::Unsupported(String::from_utf8_lossy(&text).to_string()));
        }
        match dream_interp::wasm::memory(mem, name, args) {
            Some(answer) => answer.map(Ok),
            None if name.ends_with("@dream") => Err(Stop::Unsupported("the host cannot be used at compile time".into())),
            None => NoHost.call(mem, f, name, args),
        }
    }
    fn syscall(&mut self, mem: &mut dyn HostMem, a: &[i64]) -> Result<i64, Stop> {
        const WRITE: i64 = 1;
        const MMAP: i64 = 9;
        const MUNMAP: i64 = 11;
        const MREMAP: i64 = 25;
        const STAYS_MAPPED: i64 = 4;
        const MADVISE: i64 = 28;
        const CLOCK: i64 = 228;
        const ONLY_FOR_MEMORY: i64 = 4;
        const LIMITS: i64 = 302;
        match a[0] {
            MMAP if a[2] >= 1 << 31 => Ok(-12),
            MMAP => Ok(mem.alloc(a[2] as u64, 4096)? as i64),
            MUNMAP | MADVISE => Ok(0),
            CLOCK if a[1] == ONLY_FOR_MEMORY => mem.write(a[2] as u64, &[0; 16]).map(|()| 0),
            LIMITS if a[3] == 0 && a[4] != 0 => {
                mem.write(a[4] as u64, &[0xff; 16])?;
                Ok(0)
            }
            MREMAP if a[4] & STAYS_MAPPED != 0 => Ok(-22),
            MREMAP => {
                let (at, old, new) = (a[1] as u64, a[2] as u64, a[3] as u64);
                let p = mem.alloc(new, 4096)?;
                let d = mem.read(at, old.min(new))?;
                mem.write(p, &d)?;
                Ok(p as i64)
            }
            READ_PACKAGE if self.has_files => self.read_package(mem, a),
            WRITE if a[1] == 2 => {
                let text = mem.read(a[2] as u64, a[3] as u64)?;
                Err(Stop::Unsupported(String::from_utf8_lossy(&text).trim_end().to_string()))
            }
            _ => Err(Stop::Unsupported("the operating system cannot be used at compile time".into())),
        }
    }
}

struct Shapes<'c, 'a> {
    cx: &'c Cx<'a>,
    list: Vec<Shape>,
    index: FxHashMap<Ty, usize>,
    hidden: &'c [(Content, Option<Ty>, dream_ir::GlobalId)],
    varies: bool,
    with_numbers: bool,
}
fn varies(cx: &Cx, ty: Ty) -> bool {
    let mut shapes = Shapes { cx, list: vec![], index: FxHashMap::default(), hidden: &[], varies: false, with_numbers: false };
    shapes.of(ty);
    shapes.varies
}
impl Shapes<'_, '_> {
    fn of(&mut self, ty: Ty) -> usize {
        if let Some(i) = self.index.get(&ty) {
            return *i;
        }
        let l = self.cx.layout(ty);
        let i = self.list.len();
        self.list.push(Shape { size: l.size, align_log2: l.align.trailing_zeros() as u8, fields: vec![] });
        self.index.insert(ty, i);
        let mut f = vec![];
        self.fields(l, 0, &mut f);
        self.list[i].fields = f;
        i
    }
    fn fields(&mut self, l: Lay, at: u64, out: &mut Vec<(u64, Field)>) {
        if l.zero() {
            return;
        }
        self.varies |= l.varies();
        let elements = |s: &mut Self, t: Ty, d: i64| Field::Ptr { to: s.of(t), count: Count::At(d) };
        let handed_as = match l.ty.kind() {
            TyKind::Fn(f) if f.kind == FnKind::Owned => Some(Some(l.ty)),
            TyKind::Any(_) => Some(None),
            TyKind::View(t) if matches!(t.kind(), TyKind::Any(_)) => Some(None),
            _ => None,
        };
        if let Some(handed_as) = handed_as {
            let all = self.hidden;
            let cases = all.iter().filter(|t| t.1 == handed_as).map(|t| {
                let x = if let Content::Value(x) = t.0 { x } else { Ty::UNIT };
                Case { table: t.2, shape: self.of(x), in_place: self.cx.lies_in_place(x) }
            }).collect();
            return out.push((at, Field::Hidden { cases }));
        }
        match (l.ty.kind(), &l.kind) {
            (TyKind::Fn(f), _) if f.kind == FnKind::Address => out.push((at, Field::Func)),
            (TyKind::Ptr(_), _) => out.push((at, Field::Null)),
            (TyKind::Str, _) => out.push((at, elements(self, Ty::U8, self.cx.word()))),
            (TyKind::Slice(t), _) => out.push((at, elements(self, t, self.cx.word()))),
            (TyKind::View(t), _) if !self.cx.layout(t).ssa => {
                let to = self.of(t);
                out.push((at, Field::Ptr { to, count: Count::Fixed(1) }));
            }
            (TyKind::Adt(d, args), Kind::Struct(f)) if d == self.cx.lang.vec => {
                let p = elements(self, args[0], f[1].off as i64 - f[0].off as i64);
                out.push((at + f[0].off as u64, p));
            }
            (TyKind::Adt(d, _), _) if let Some(unit) = self.cx.p.unit_of_c_text(d) => {
                let to = self.of(unit);
                out.push((at, Field::Ptr { to, count: Count::ToZero }));
            }
            (TyKind::Adt(d, _), _) if self.cx.p.lang.items.get(&dream_base::sym::C_FUNCTION) == Some(&d) => out.push((at, Field::Func)),
            (_, Kind::Struct(fs)) => fs.iter().for_each(|f| self.fields(f.lay, at + f.off as u64, out)),
            (_, Kind::Array { elem, count }) => {
                let of = self.of(elem.ty);
                if !self.list[of].fields.is_empty() {
                    out.push((at, Field::Array { of, count: *count }));
                }
            }
            (_, Kind::Enum { tag, variants }) => match *tag {
                Tag::None { only } => variants[only as usize].fields.iter().for_each(|f| self.fields(f.lay, at + f.off as u64, out)),
                Tag::Direct { ty } => self.variants(l, variants, ty, 0, None, at, out),
                Tag::Niche { ty, off, dataful, .. } => self.variants(l, variants, ty, off as u64, Some(dataful), at, out),
            },
            (TyKind::Int(_), _) if self.with_numbers && l.size >= self.cx.word() as u64 => out.push((at, Field::Number)),
            (TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..), _) => {}
            _ => {
                let t = self.cx.p.ty_str(l.ty);
                out.push((at, Field::Refused(format!("a constant cannot hold a value of type `{t}`, but a function can make it"))));
            }
        }
    }
    fn variants(&mut self, l: Lay, variants: &[VariantLay], tag: Type, tag_at: u64, dataful: Option<u32>, at: u64, out: &mut Vec<(u64, Field)>) {
        let mut cases = vec![];
        let mut other = None;
        for (i, v) in variants.iter().enumerate().filter(|(_, v)| !v.absent) {
            let mut inner = vec![];
            v.fields.iter().for_each(|f| self.fields(f.lay, f.off as u64, &mut inner));
            let shape = (!inner.is_empty()).then(|| {
                self.list.push(Shape { size: l.size, align_log2: l.align.trailing_zeros() as u8, fields: inner });
                self.list.len() - 1
            });
            if dataful == Some(i as u32) { other = shape } else { cases.push((v.tag, shape)) }
        }
        if other.is_some() || cases.iter().any(|c| c.1.is_some()) {
            out.push((at, Field::Variant { tag, at: tag_at, cases, other }));
        }
    }
}

pub(crate) const DEPENDS_ON_ITSELF: &str = "E0902";
const LITTLE_STACK: u64 = 16 << 10;
const HOLDS_AN_ADDRESS: &str = "it holds the address of something as a number, and where something lies is not known while compiling: keep the pointer or the text itself, and take its address in a function";

#[derive(Default)]
struct Ran {
    called: bool,
    steps: u64,
}

fn evaluate(cx: &Cx, key: (DefId, Tys, u32), ty: Ty, is_owner: bool) -> Result<ConstImage, Failure> {
    if let Some(known) = known_of_std(cx, key) {
        return Ok(known);
    }
    if let Some(known) = key.1.is_empty().then(|| cx.p.worked_out(key.0)).flatten().filter(|_| key.2 == WHOLE && is_usual(&cx.opts)) {
        replay(&known.reads);
        return Ok(image_from(&known.constant.pieces));
    }
    if !cx.p.left_out.is_empty() && rests_on_what_is_left_out(cx, key.0) {
        return Err(Failure::plain("what this constant holds has errors".to_string()));
    }
    evaluate_now(cx, key, ty, is_owner).map(|e| e.0)
}

fn rests_on_what_is_left_out(cx: &Cx, def: DefId) -> bool {
    let (mut met, mut open) = (FxHashSet::from_iter([def]), vec![def]);
    while let Some(d) = open.pop() {
        let Some(b) = cx.bodies.body(d) else {
            if d == def || cx.p.left_out.contains(&d) {
                return true;
            }
            continue;
        };
        let mut leads_to = |d: DefId| {
            if !cx.p.is_std(d) && met.insert(d) {
                open.push(d);
            }
        };
        for e in &b.exprs.raw {
            match e.kind {
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) | ExprKind::Const(def, _) => leads_to(def),
                ExprKind::Call { callee: Callee::Trait { method, .. }, .. } => {
                    let name = cx.p.defs[method].name;
                    leads_to(method);
                    cx.p.impls.values().filter_map(|i| i.methods.get(&name)).for_each(|m| leads_to(*m));
                }
                _ => {}
            }
        }
    }
    false
}

fn image_from(pieces: &[program::Bytes]) -> ConstImage {
    let piece = |p: &program::Bytes| ConstBlob { data: p.data.clone(), align_log2: p.align_log2, links: p.links.iter().map(|(o, to, add)| (*o, ConstLink::Blob(*to as usize), *add)).collect() };
    pieces.iter().map(piece).collect()
}
fn pieces_of(image: &ConstImage) -> Option<Vec<program::Bytes>> {
    let link = |(o, to, add): &(u32, ConstLink, i64)| if let ConstLink::Blob(k) = to { Some((*o, *k as u32, *add)) } else { None };
    let piece = |b: &ConstBlob| Some(program::Bytes { data: b.data.clone(), align_log2: b.align_log2, links: b.links.iter().map(link).collect::<Option<_>>()? });
    image.iter().map(piece).collect()
}
fn is_quiet(cx: &Cx) -> bool {
    cx.diags.lock().unwrap().is_empty() && cx.t.behind.lock().unwrap().is_empty()
}
fn evaluate_now(cx: &Cx, key: (DefId, Tys, u32), ty: Ty, is_owner: bool) -> Result<(ConstImage, u64), Failure> {
    let mut ran = Ran::default();
    let image = evaluate_with(cx, key, ty, is_owner, true, &mut ran);
    let image = if ran.called { evaluate_with(cx, key, ty, is_owner, false, &mut ran) } else { image };
    Ok((image?, ran.steps))
}

const WORTH_KEEPING: u64 = 64;
const LITTLE: usize = 64;
const MOST_KEPT: usize = 256 << 10;

fn is_usual(o: &Opts) -> bool {
    !(o.small || o.card || o.covered || o.ordered || o.target.is_narrow()) && o.points.is_none()
}

fn known_of_std(cx: &Cx, (def, args, part): (DefId, Tys, u32)) -> Option<ConstImage> {
    let all = &cx.p.library.constants;
    let at = if part == WHOLE && args.is_empty() { all.binary_search_by_key(&def.0, |c| c.def.0).ok()? } else { return None };
    is_usual(&cx.opts).then(|| image_from(&all[at].pieces))
}

fn is_literal(b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) => true,
        ExprKind::Block { stmts, tail } => stmts.is_empty() && tail.is_some() && is_literal(b, tail),
        _ => false,
    }
}

pub fn constants_of_std(p: &mut Program, sources: &SourceMap, opts: Opts) -> Vec<Constant> {
    if dream_base::word::bits() == 32 {
        return vec![];
    }
    let first = std::mem::replace(&mut p.changeable.first, DefId(0));
    let all = constants_everywhere_the_same(p, sources, opts);
    p.changeable.first = first;
    all
}

fn asks_for_the_target(cx: &Cx, d: DefId) -> bool {
    !cx.always_runs_while_compiling(d) && cx.p.body(d).is_some_and(|b| b.exprs.ids().any(|e| cx.settled(d, b, e, 0).is_some()))
}

fn constants_everywhere_the_same(p: &Program, sources: &SourceMap, opts: Opts) -> Vec<Constant> {
    let whole = Cx::new(p, p, sources, opts);
    let mut all: Vec<(DefId, Ty)> = p.consts.iter().map(|(d, t)| (*d, *t)).filter(|(d, _)| p.body(*d).is_some_and(|b| b.value.0.is_some() && !is_literal(b, b.value.0))).collect();
    all.sort_unstable_by_key(|c| c.0.0);
    let one = |i: usize| {
        let (def, ty) = all[i];
        let cx = Cx::with(p, p, sources, whole.opts, whole.lang, whole.roles.clone(), whole.shared.clone(), Tables::default());
        let (made, reads) = tracked(|| dream_base::crash::catch(|| evaluate_now(&cx, (def, &[], WHOLE), ty, false)));
        let (image, steps) = made.ok()?.ok()?;
        if reads.iter().any(|r| if let What::Body(d) | What::Summary(d) = r.what() { asks_for_the_target(&cx, d) } else { false }) {
            return None;
        }
        let size: usize = image.iter().map(|b| b.data.len()).sum();
        if !is_quiet(&cx) || varies(&cx, ty) || steps < WORTH_KEEPING && size > LITTLE || size > MOST_KEPT {
            return None;
        }
        Some(Constant { def, pieces: pieces_of(&image)? })
    };
    dream_base::par::par_map(all.len(), 4, one).into_iter().flatten().collect()
}
fn evaluate_with(cx: &Cx, key: (DefId, Tys, u32), ty: Ty, is_owner: bool, only_names: bool, ran: &mut Ran) -> Result<ConstImage, Failure> {
    let child = Cx::child(cx, only_names, Within { key, is_owner, above: cx.within.clone() });
    let (root, _) = child.inst(InstKey { def: key.0, part: Part::ConstEval(key.2), args: key.1 });
    let bodies = crate::run_queue(&child);
    child.lay_out_again();
    cx.leaves_some.fetch_or(child.leaves_some.load(Ordering::Relaxed), Ordering::Relaxed);
    bodies.iter().for_each(|b| replay(&b.1.reads));
    let failed = std::mem::take(&mut *child.diags.lock().unwrap());
    if !failed.is_empty() || child.lacks_a_constant.load(Ordering::Relaxed) {
        cx.diags.lock().unwrap().extend(failed.iter().cloned());
        return Err(Failure { inside: failed, ..Failure::plain(String::new()) });
    }
    let Assembled { module, order, numbering } = crate::assemble(&child, bodies, root);
    let mut hidden = child.t.behind.lock().unwrap().hidden();
    child.t.behind.lock().unwrap().shown().into_iter().for_each(|(of, to)| cx.show_as(of, to));
    hidden.iter_mut().for_each(|t| t.2 = numbering.global[t.2.0 as usize]);
    let shapes_of = |with_numbers: bool| {
        let mut shapes = Shapes { cx, list: vec![], index: FxHashMap::default(), hidden: &hidden, varies: false, with_numbers };
        (shapes.of(ty), shapes.list)
    };
    let (shape, shapes) = shapes_of(false);
    let is_of_std = |f: dream_ir::FuncId| order.get(f.0 as usize).is_none_or(|f| cx.p.is_std(child.inst_of(*f).key.def));
    let run = |stack: u64| {
        let limits = Limits { fuel: cx.fuel, stack, ..Limits::default() };
        let refused = Rc::new(RefCell::new(None));
        let mut vm = Vm::with(&module, limits, Box::new(Sandbox { sources: cx.sources, has_files: !cx.everywhere, refused: refused.clone() }));
        let image = comptime::evaluate(&mut vm, module.entry.unwrap(), comptime::Returns::Pointer, &shapes, shape);
        let image = image.and_then(|image| {
            let is_known = !comptime::may_hold_an_address(&vm, &module, &image, is_of_std) || {
                let (shape, shapes) = shapes_of(true);
                let numbers = |elsewhere: bool| {
                    let mut vm = Vm::with(&module, limits, Box::new(Sandbox { sources: cx.sources, has_files: !cx.everywhere, refused: refused.clone() }));
                    if elsewhere {
                        vm.put_elsewhere();
                    }
                    comptime::evaluate(&mut vm, module.entry.unwrap(), comptime::Returns::Pointer, &shapes, shape).map(|image| image.numbers)
                };
                numbers(false) == numbers(true)
            };
            if is_known { Ok(image) } else { Err(comptime::Error::Refused(HOLDS_AN_ADDRESS.into())) }
        });
        (image, refused, vm.stopped_at, cx.fuel - vm.fuel)
    };
    let (image, refused, stopped_at, steps) = match run(LITTLE_STACK) {
        (Err(comptime::Error::Trapped(dream_ir::TrapCode::StackOverflow, _)), ..) => run(Limits::default().stack),
        done => done,
    };
    ran.steps = steps;
    ran.called = image.is_err() && order.iter().any(|f| child.inst_of(*f).key.part == Part::Named);
    let image = image.map_err(|e| refused.take().unwrap_or_else(|| Failure { stopped_at, ..Failure::plain(e.to_string()) }))?;
    let mut out: ConstImage = image.blobs.iter().map(|b| ConstBlob { data: b.data.clone(), align_log2: b.align_log2, links: vec![] }).collect();
    let mut copied: FxHashMap<u32, usize> = FxHashMap::default();
    let mut work: Vec<u32> = vec![];
    let mut link = |out: &mut ConstImage, work: &mut Vec<u32>, s: Sym| match s {
        Sym::Func(f) => {
            let key = child.inst_of(order[f.0 as usize]).key;
            ConstLink::Func(if key.part == Part::Named { InstKey { part: Part::Chained, ..key } } else { key })
        }
        Sym::Global(g) if let Some(t) = hidden.iter().find(|t| t.2 == g) => ConstLink::Table(t.0, t.1),
        Sym::Global(g) => ConstLink::Blob(*copied.entry(g.0).or_insert_with(|| {
            let d = &module.globals[g];
            let mut data = d.data.clone();
            data.resize(data.len() + d.zeroed as usize, 0);
            out.push(ConstBlob { data, align_log2: d.align_log2, links: vec![] });
            work.push(g.0);
            out.len() - 1
        })),
    };
    for (i, b) in image.blobs.iter().enumerate() {
        for (o, l, add) in &b.links {
            let to = match l {
                comptime::Link::Blob(k) => ConstLink::Blob(*k),
                comptime::Link::Sym(s) => link(&mut out, &mut work, *s),
            };
            out[i].links.push((*o, to, *add));
        }
    }
    while let Some(g) = work.pop() {
        for (o, s, add) in &module.globals[dream_ir::GlobalId(g)].relocs {
            let to = link(&mut out, &mut work, *s);
            let ConstLink::Blob(at) = link(&mut out, &mut work, Sym::Global(dream_ir::GlobalId(g))) else { unreachable!() };
            out[at].links.push((*o, to, *add));
        }
    }
    Ok(out)
}

pub(crate) fn value_everywhere(cx: &Cx, def: DefId, ty: Ty) -> Option<(Arc<ConstImage>, Option<WorkedOut>)> {
    let (image, reads) = image_of(cx, (def, &[], WHOLE), ty, Span::NONE)?;
    let is_quiet = is_quiet(cx);
    cx.diags.lock().unwrap().clear();
    let image = image.ok()?;
    let is_new = !cx.p.is_std(def) && cx.p.worked_out(def).is_none();
    let pieces = if is_quiet && is_new && !varies(cx, ty) { pieces_of(&image) } else { None };
    Some((image, pieces.map(|pieces| WorkedOut { constant: Constant { def, pieces }, reads: (*reads).clone() })))
}

fn image_of(cx: &Cx, key: (DefId, Tys, u32), ty: Ty, span: dream_base::Span) -> Option<(Image, Arc<Reads>)> {
    if is_within(cx.within.as_deref(), key) {
        cx.error(DEPENDS_ON_ITSELF, span, "this constant depends on itself");
        return None;
    }
    let ((image, reads), is_known) = cx.shared.images.get_or_make(cx.within.as_deref(), key, |is_owner| {
        let (image, reads) = tracked(|| evaluate(cx, key, ty, is_owner));
        (image.map(Arc::new).map_err(Arc::new), Arc::new(reads))
    });
    if is_known {
        replay(&reads);
    }
    if let Err(f) = &image {
        cx.lacks_a_constant.store(true, Ordering::Relaxed);
        cx.tell(f, crate::place_of_constant(cx, key).unwrap_or(span));
    }
    Some((image, reads))
}
pub fn global_of(cx: &Cx, key: (DefId, Tys, u32), ty: Ty, span: dream_base::Span) -> Option<dream_ir::GlobalId> {
    if let Some(known @ Some(_)) = cx.cached_const(key) {
        return known;
    }
    let (image, reads) = image_of(cx, key, ty, span)?;
    let (id, more) = tracked(|| image.ok().map(|i| import(cx, &i)));
    let reads = if more.is_empty() { reads } else { Arc::new([&reads[..], &more].concat().into()) };
    cx.store_const(key, id, reads)
}
impl Cx<'_> {
    fn tell(&self, f: &Failure, span: Span) {
        self.diags.lock().unwrap().extend(f.inside.iter().cloned());
        if f.message.is_empty() {
            return;
        }
        let mut d = Diag::error(f.code, if f.span.is_none() { span } else { f.span }, f.message.clone());
        let file = if f.stopped_at.is_none() { None } else { self.sources.file_of(f.stopped_at.lo) };
        let is_of_std = |module: &str| module == "std" || module.starts_with("std.");
        if file.is_some_and(|i| !is_of_std(&self.sources.file(i).module)) && !self.sources.holds(d.span, f.stopped_at.lo) {
            d = d.label(f.stopped_at, "it stopped here");
        }
        self.diags.lock().unwrap().push(d);
    }
}
pub fn bytes_of(cx: &Cx, key: (DefId, Tys, u32), ty: Ty) -> Result<Vec<u8>, Failure> {
    let image = dream_base::crash::catch(|| evaluate(cx, key, ty, false)).map_err(Failure::plain)??;
    image.first().filter(|b| b.links.is_empty()).map(|b| b.data.clone()).ok_or_else(|| Failure::plain("this constant holds pointers".to_string()))
}
const USUAL_BASE: u64 = 0x10_0000;
const USUAL_BASE_ON_ARM: u64 = 0x4020_0000;

pub fn image_shape(cx: &Cx) -> Option<dream_ir::ImageShape> {
    let d = cx.p.image(cx.p.main?)?;
    let ty = cx.p.consts[&d];
    let TyKind::Adt(def, _) = ty.kind() else { return None };
    let image = evaluate(cx, (d, &[], WHOLE), ty, false).ok()?;
    let l = cx.layout(ty);
    let at = |name: &str| Some(l.fields()[cx.p.adts[&def].variants[0].fields.iter().position(|f| f.name.as_str() == name)?].off as usize);
    let number = |name: &str| Some(u64::from_le_bytes(image.first()?.data.get(at(name)?..)?.first_chunk().copied()?));
    let usual = if cx.opts.target.arch == dream_obj::Arch::A64 { USUAL_BASE_ON_ARM } else { USUAL_BASE };
    Some(dream_ir::ImageShape { base: number("base").map(|b| if b == 0 { usual } else { b })?, stack: number("stack")?, interrupt_stack: number("interrupt_stack")?, texts: number("texts")?, reports: *image.first()?.data.get(at("reports")?)? != 0 })
}
fn import(cx: &Cx, image: &ConstImage) -> dream_ir::GlobalId {
    let mut ids: Vec<Option<dream_ir::GlobalId>> = vec![None; image.len()];
    fn place(cx: &Cx, image: &ConstImage, ids: &mut Vec<Option<dream_ir::GlobalId>>, open: &mut Vec<usize>, k: usize) -> dream_ir::GlobalId {
        if let Some(g) = ids[k] {
            return g;
        }
        if open.contains(&k) {
            let g = cx.reserve_global();
            ids[k] = Some(g);
            return g;
        }
        open.push(k);
        let relocs = image[k]
            .links
            .iter()
            .map(|(o, l, add)| {
                let s = match l {
                    ConstLink::Blob(b) => Sym::Global(place(cx, image, ids, open, *b)),
                    ConstLink::Table(of, handed_as) => Sym::Global(cx.table_of(*of, *handed_as)),
                    ConstLink::Func(key) if cx.only_names && key.part == Part::Chained => Sym::Func(cx.inst(InstKey { part: Part::Named, ..*key }).0),
                    ConstLink::Func(key) => Sym::Func(cx.inst(*key).0),
                };
                (*o, s, *add)
            })
            .collect();
        open.pop();
        let g = Global { data: image[k].data.clone(), align_log2: image[k].align_log2, relocs, ..Global::default() };
        let id = match ids[k] {
            Some(id) => {
                cx.fill_global(id, g);
                id
            }
            None => cx.global(g),
        };
        ids[k] = Some(id);
        id
    }
    place(cx, image, &mut ids, &mut vec![], 0)
}

pub enum Known {
    Int(i128),
    Float(f64),
    Str(Symbol),
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn constant_in_a_pattern(&mut self, e: ExprId) -> Option<Known> {
        let body = self.body();
        match body.exprs[e].kind {
            ExprKind::Str(s) => return Some(Known::Str(s)),
            _ if let Some(v) = self.const_int(e) => return Some(Known::Int(v)),
            _ if let Some(v) = self.const_float(e) => return Some(Known::Float(v)),
            _ => {}
        }
        let (image, at) = self.image_behind(e)?;
        let word = |at: usize, n: usize| {
            let mut all = [0u8; 8];
            all[..n].copy_from_slice(image[0].data.get(at..at + n)?);
            Some(u64::from_le_bytes(all))
        };
        let ty = self.mono(body.exprs[e].ty);
        let l = self.cx.layout(ty);
        let size = l.size as usize;
        match ty.kind() {
            TyKind::Int(i) if i.signed() => {
                let unused = 64 - i.bits();
                Some(Known::Int(((word(at, size)? << unused) as i64 >> unused) as i128))
            }
            TyKind::Int(_) | TyKind::Bool | TyKind::Char => Some(Known::Int(word(at, size)? as i128)),
            TyKind::Float(FloatTy::F16) => Some(Known::Float(dream_base::half::to_f64(word(at, size)? as u16))),
            TyKind::Float(FloatTy::F32) => Some(Known::Float(f32::from_bits(word(at, size)? as u32) as f64)),
            TyKind::Float(FloatTy::F64) => Some(Known::Float(f64::from_bits(word(at, size)?))),
            _ if ty == Ty::STR => {
                let (text, long) = (at + l.comps[0].off as usize, word(at + l.comps[1].off as usize, l.comps[1].ty.bytes() as usize)? as usize);
                if long == 0 {
                    return Some(Known::Str(Symbol::intern("")));
                }
                let (_, link, add) = image[0].links.iter().find(|x| x.0 as usize == text)?;
                let ConstLink::Blob(k) = link else { return None };
                let from = *add as usize;
                Some(Known::Str(Symbol::intern(std::str::from_utf8(image[*k].data.get(from..from + long)?).ok()?)))
            }
            _ => None,
        }
    }
    fn image_behind(&mut self, e: ExprId) -> Option<(Arc<ConstImage>, usize)> {
        let x = self.body().exprs[e];
        match x.kind {
            ExprKind::Const(d, args) => {
                let (d, args) = self.cx.given(d, self.mono_list(args));
                let ty = self.mono(x.ty);
                let (image, _) = image_of(self.cx, (d, args, WHOLE), ty, x.span)?;
                Some((image.ok()?, 0))
            }
            ExprKind::Field(of, i) => {
                let (image, at) = self.image_behind(of)?;
                let l = self.cx.layout(self.mono(self.body().exprs[of].ty));
                Some((image, at + l.fields()[i as usize].off as usize))
            }
            _ => None,
        }
    }
    pub fn constant(&mut self, d: DefId, args: Tys, l: Lay) -> Place {
        let (d, args) = self.cx.given(d, args);
        if self.b.dead() {
            return self.dead_place(l);
        }
        if matches!(l.ty.kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char)
            && let Some(v) = self.cx.fold_const(d, args, 0)
        {
            return Place::Val(Vals::of(&[self.b.iconst(l.comps[0].ty, v as i64)]));
        }
        if let Some(b) = self.cx.bodies.body(d) {
            let e = b.value.0;
            match b.exprs[e].kind {
                ExprKind::Float(f) => return Place::Val(Vals::of(&[self.float(l, f64::from_bits(f))])),
                ExprKind::Str(s) if l.ty == Ty::STR => return Place::Val(self.str_value(s.as_str())),
                _ => {}
            }
        }
        self.global_const((d, args, WHOLE), l)
    }
    pub fn constant_where_it_lies(&mut self, d: DefId, args: Tys, l: Lay) -> Place {
        let (d, args) = self.cx.given(d, args);
        if self.b.dead() {
            return self.dead_place(l);
        }
        if l.zero() { self.global_const((d, args, WHOLE), l) } else { Place::Mem(self.const_lies((d, args, WHOLE), l)) }
    }
    fn global_const(&mut self, key: (DefId, Tys, u32), l: Lay) -> Place {
        if l.zero() {
            return if l.ssa { Self::unit() } else { Place::Mem(Addr::ptr(self.b.iconst(self.b.pointer(), l.align as i64))) };
        }
        let a = self.const_lies(key, l);
        if l.ssa { Place::Val(self.load_all(a, l)) } else { Place::Mem(a) }
    }
    fn const_lies(&mut self, key: (DefId, Tys, u32), l: Lay) -> Addr {
        let g = global_of(self.cx, key, l.ty, self.b.span).unwrap_or_else(|| {
            self.errors += 1;
            self.cx.global(Global { zeroed: l.size, align_log2: l.align.trailing_zeros() as u8, ..Global::default() })
        });
        Addr::global(g)
    }
    pub fn comptime(&mut self, e: ExprId, l: Lay) -> Place {
        if let Some(v) = self.const_int(e) {
            return Place::Val(Vals::of(&[self.b.iconst(l.comps[0].ty, v as i64)]));
        }
        let f = &self.frames[self.fr];
        let n = self.cx.generic_count(f.def);
        let args = intern_tys(&f.args[..n]);
        self.global_const((f.def, args, e.0), l)
    }
    pub fn fn_item(&mut self, d: DefId, args: Tys, l: Lay) -> Place {
        if self.b.dead() {
            return self.dead_place(l);
        }
        let (d, args) = self.what_is_named(d, args);
        if !self.cx.needs(d, args).is_empty() {
            self.unsupported(&format!("`{}` as a value: it needs services, so wrap it in a callback; this", self.cx.p.defs[d].name));
            return self.dead_place(l);
        }
        if let TyKind::Fn(want) = l.ty.kind()
            && want.kind == FnKind::Address
        {
            let Some(f) = self.link_to(d, args, want) else { return self.dead_place(l) };
            return Place::Val(Vals::of(&[self.b.ins(Inst::FuncAddr(f))]));
        }
        let env = self.b.iconst(self.b.pointer(), 1);
        self.with_table(env, Content::Item(d, args), Some(l.ty))
    }

    fn what_is_named(&self, d: DefId, args: Tys) -> (DefId, Tys) {
        if self.cx.p.traits.contains_key(&self.cx.p.defs[d].parent) { self.resolve_trait(d, args).unwrap_or((d, args)) } else { (d, args) }
    }
    fn link_to(&mut self, d: DefId, args: Tys, want: &'static FnTy) -> Option<dream_ir::FuncId> {
        let (f, abi) = self.cx.inst(InstKey { def: d, part: if self.cx.only_names { Part::Named } else { Part::Chained }, args });
        let wanted = crate::abi::link(self.cx, want);
        let way = |a: &crate::abi::FnAbi| a.params.iter().map(|p| (p.mode, p.pass, p.lay.ty)).collect::<Vec<_>>();
        if way(abi) != way(&wanted) || abi.ret.ty != wanted.ret.ty || abi.errs.map(|e| e.ty) != wanted.errs.map(|e| e.ty) {
            self.unsupported(&format!("the address of `{}` as `{}`", self.cx.p.defs[d].name, self.cx.p.ty_str(Ty::new(TyKind::Fn(want)))));
            return None;
        }
        self.has_room(&wanted.sig).then_some(f)
    }

    fn static_bytes(&mut self, e: ExprId, l: Lay, at: usize, g: &mut Global) -> bool {
        let body = self.body();
        let put = |g: &mut Global, off: usize, v: u64, n: usize| g.data[off..off + n].copy_from_slice(&v.to_le_bytes()[..n]);
        match body.exprs[e].kind {
            ExprKind::Int(_) | ExprKind::Char(_) | ExprKind::Bool(_) | ExprKind::Float(_) | ExprKind::Unary(UnOp::Neg, ..) | ExprKind::Const(..) if matches!(l.kind, Kind::Scalar) && l.n() == 1 => {
                let ty = l.comps[0].ty;
                if ty.is_vector() {
                    return false;
                }
                let v = if crate::half::float_of(l.ty).is_some() {
                    let Some(f) = self.const_float(e) else { return false };
                    crate::half::bits_of(l.ty, f)
                } else {
                    let Some(v) = self.const_int(e) else { return false };
                    v as u64
                };
                put(g, at, v, ty.bytes() as usize);
                true
            }
            ExprKind::FnItem(d, args) if let TyKind::Fn(want) = l.ty.kind()
                && want.kind == FnKind::Address =>
            {
                let args = self.mono_list(args);
                let (d, args) = self.what_is_named(d, args);
                let Some(f) = self.link_to(d, args, want) else { return false };
                g.relocs.push((at as u32, Sym::Func(f), 0));
                true
            }
            ExprKind::Str(s) if l.ty == Ty::STR => {
                let (b, word) = (s.as_str().as_bytes(), self.cx.word() as usize);
                if b.is_empty() {
                    put(g, at, 1, word);
                } else {
                    g.relocs.push((at as u32, Sym::Global(self.cx.bytes_global(b)), 0));
                }
                put(g, at + word, b.len() as u64, word);
                true
            }
            ExprKind::Tuple(items) => {
                let items = &body.expr_lists[items];
                items.iter().zip(l.fields()).all(|(i, f)| self.static_bytes(*i, f.lay, at + f.off as usize, g))
            }
            ExprKind::Array(items) => {
                let Kind::Array { elem, .. } = l.kind else { return false };
                let items = &body.expr_lists[items];
                items.iter().enumerate().all(|(k, i)| self.static_bytes(*i, elem, at + k * elem.size as usize, g))
            }
            ExprKind::Adt { variant, fields, base } if base.is_none() => {
                let inits = &body.field_inits[fields];
                if let Kind::Enum { tag, .. } = &l.kind {
                    let v = l.variant(variant);
                    match *tag {
                        Tag::Direct { ty } => put(g, at, v.tag as u64, ty.bytes() as usize),
                        Tag::Niche { ty, off, dataful, .. } if dataful != variant => put(g, at + off as usize, v.tag as u64, ty.bytes() as usize),
                        _ => {}
                    }
                    return inits.iter().all(|i| self.static_bytes(i.value, v.fields[i.field as usize].lay, at + v.fields[i.field as usize].off as usize, g));
                }
                inits.len() == l.fields().len() && inits.iter().all(|i| i.mode != Mode::Mut && self.static_bytes(i.value, l.fields()[i.field as usize].lay, at + l.fields()[i.field as usize].off as usize, g))
            }
            _ => l.zero() && matches!(body.exprs[e].kind, ExprKind::Tuple(List { len: 0, .. })),
        }
    }
    pub fn static_array(&mut self, items: &[ExprId], elem: Lay) -> Option<dream_ir::GlobalId> {
        if self.b.dead() || elem.lazy() || elem.zero() || items.len() as u64 * elem.size > STATIC_BYTES {
            return None;
        }
        let mut g = Global { data: vec![0; items.len() * elem.size as usize], align_log2: elem.align.trailing_zeros() as u8, ..Global::default() };
        for (k, i) in items.iter().enumerate() {
            if !self.static_bytes(*i, elem, k * elem.size as usize, &mut g) {
                return None;
            }
        }
        g.relocs.sort_unstable_by_key(|r| r.0);
        Some(self.cx.global(g))
    }

    pub fn vec_literal(&mut self, e: ExprId, items: &[ExprId], l: Lay) -> Place {
        let TyKind::Adt(_, args) = l.ty.kind() else { panic!("list literal of type {}", self.cx.p.ty_str(l.ty)) };
        let elem = self.cx.layout(args[0]);
        if items.is_empty() {
            let p = self.dangling(elem);
            let z = self.b.size(0);
            return Place::Val(self.vec_value(l, p, z, z));
        }
        let ul = self.lay(Ty::USIZE);
        let n = self.b.size(items.len() as i64);
        let out = self.frames[self.fr].out;
        let v = self.call_def(self.cx.lang.vec_with_len, args, vec![Operand { place: Place::Val(Vals::of(&[n])), lay: ul, mode: Mode::Read }], l, None, out);
        let v = Place::Val(self.read(v, l));
        let (ptr, _, _) = self.elements(v, l);
        if let Some(g) = self.static_array(items, elem) {
            let from = self.pointer(Addr::global(g));
            let bytes = self.b.i64(items.len() as i64 * elem.size as i64);
            self.b.emit(Inst::MemCopy(ptr, from, bytes, elem.align.trailing_zeros() as u8));
            return v;
        }
        let loose = self.loose.len();
        if self.is_ours(e, l) {
            self.loosen(Until::Used, Action::GiveBack(Bind { place: v, lay: l }));
        }
        order::turns(self.body(), e, &mut |k, _, i| {
            let at = Addr { off: if elem.zero() { 0 } else { (k as u64 * elem.size) as i32 }, ..Addr::ptr(ptr) };
            self.eval_held(i, at);
        });
        self.let_go(loose);
        v
    }
    fn vec_value(&mut self, l: Lay, ptr: Value, len: Value, cap: Value) -> Vals {
        if self.b.dead() {
            return Vals::dead(l.n());
        }
        let mut out = Vals::dead(3);
        for (f, v) in l.fields().iter().zip([ptr, len, cap]) {
            out[f.first as usize] = v;
        }
        out
    }
    pub fn vec_repeat(&mut self, e: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        let TyKind::Adt(_, args) = l.ty.kind() else { panic!("list of type {}", self.cx.p.ty_str(l.ty)) };
        let ExprKind::VecRepeat(value, _) = self.body().exprs[e].kind else { panic!("a list that repeats nothing") };
        let copied = dream_sema::resolve::is_copy(self.cx.p, args[0]) || self.cx.p.is_empty_variant(&self.body().exprs[value]);
        let (repeat, mode) = if copied { (self.cx.lang.vec_repeat, Mode::Read) } else { (self.cx.lang.vec_repeat_clones, Mode::Move) };
        let out = self.frames[self.fr].out;
        let elem = self.lay(args[0]);
        if copied && !elem.zero() && !self.b.dead() && !self.is_watched() && self.is_all_zeros(value, elem) {
            let ExprKind::VecRepeat(_, n) = self.body().exprs[e].kind else { unreachable!() };
            let n = self.argument(n, Mode::Read);
            return self.call_def(self.cx.lang.vec_zeroed, args, vec![n], l, dst, out);
        }
        let mut ops = vec![];
        order::turns(self.body(), e, &mut |k, _, x| ops.push(self.argument(x, if k == 0 { mode } else { Mode::Read })));
        if copied && elem.ssa && !elem.zero() && !self.b.dead() {
            let value = self.fit(ops[0].place, ops[0].lay, elem);
            let value = self.settle(value, elem);
            let value = self.read(value, elem);
            if let Some(byte) = self.byte_of(&value, elem) {
                let n = ops.remove(1);
                if !self.is_watched() && matches!(self.b.f.def_inst(byte), Some(Inst::Iconst(_, 0))) {
                    return self.call_def(self.cx.lang.vec_zeroed, args, vec![n], l, dst, out);
                }
                if !self.cx.opts.choices {
                    ops.push(n);
                    ops[0].place = Place::Val(value);
                    ops[0].lay = elem;
                    return self.call_def(repeat, args, ops, l, dst, out);
                }
                let len = self.read(n.place, n.lay)[0];
                let v = self.call_def(self.cx.lang.vec_with_len, args, vec![n], l, None, out);
                let v = Place::Val(self.read(v, l));
                let (ptr, _, _) = self.elements(v, l);
                self.fill(ptr, Place::Val(value), elem, len);
                return v;
            }
            ops[0].place = Place::Val(value);
            ops[0].lay = elem;
        }
        self.call_def(repeat, args, ops, l, dst, out)
    }

    pub fn is_all_zeros(&self, e: ExprId, l: Lay) -> bool {
        self.cx.opts.points.is_none() && self.cx.is_all_zeros(InBody { b: self.body(), args: self.frames[self.fr].args, given_zeros: false, left: &Cell::new(4096) }, e, l, 0)
    }
    pub fn fill(&mut self, ptr: Value, x: Place, el: Lay, n: Value) {
        if self.b.dead() || el.zero() {
            return;
        }
        let x = self.settle(x, el);
        if el.ssa {
            let v = self.read(x, el);
            if let Some(b) = self.byte_of(&v, el) {
                let bytes = self.b.times(n, el.size);
                self.b.emit(Inst::MemSet(ptr, b, bytes, el.align.trailing_zeros() as u8));
                return;
            }
        }
        let x = if el.ssa { Place::Val(self.read(x, el)) } else { x };
        let zero = self.b.size(0);
        let iv = self.b.new_var(self.b.word(), zero);
        let done = self.b.join(0);
        self.b.loop_begin();
        let i = self.b.get(iv);
        let body = self.b.join(0);
        let more = self.b.cmp(Cc::Ult, i, n);
        self.b.branch(more, body, done, Hint::None);
        self.b.seal(body);
        if !self.b.dead() {
            let a = self.elem_addr(ptr, i, el);
            self.put(a, x, el);
            let one = self.b.size(1);
            let k = self.b.bin(B::Add, i, one);
            self.b.set(iv, k);
        }
        self.b.loop_end();
        self.b.seal(done);
    }
    fn byte_of(&mut self, v: &[Value], el: Lay) -> Option<Value> {
        match v {
            [v] if el.size == 1 && self.b.f.ty(*v) == Type::I8 => Some(*v),
            _ => self.uniform_byte(v, el).map(|byte| self.b.iconst(Type::I8, byte as i8 as i64)),
        }
    }
    fn uniform_byte(&self, v: &[Value], el: Lay) -> Option<u8> {
        let covered: u32 = el.comps.iter().map(|c| c.ty.bytes()).sum();
        let mut all: Option<u8> = None;
        for (c, x) in el.comps.iter().zip(v) {
            let bits = match self.b.f.def_inst(self.b.resolve(*x))? {
                Inst::Iconst(_, k) => k as u64,
                Inst::Fconst(_, k) => k,
                _ => return None,
            };
            for b in &bits.to_le_bytes()[..c.ty.bytes() as usize] {
                if all.is_some_and(|a| a != *b) {
                    return None;
                }
                all = Some(*b);
            }
        }
        if covered as u64 != el.size && all != Some(0) { None } else { all }
    }
    pub fn fused(&mut self, x: Value, y: Value, z: Value) -> Value {
        let ty = self.b.ty(x);
        let (one, all) = (ty.scalar(), [x, y, z]);
        if !ty.is_vector() {
            let (f, t) = if one == Type::F32 { (self.cx.lang.fused_single, Ty::F32) } else { (self.cx.lang.fused_double, Ty::F64) };
            return self.fused_by(f, t, all);
        }
        if one == Type::F32 && ty.lanes() >= 4 {
            let four = Ty::new(TyKind::Simd(Ty::F32, Ty::new(TyKind::ConstInt(4))));
            let mut parts: Vec<Value> = (0..ty.lanes() as u8)
                .step_by(4)
                .map(|first| {
                    let part = if ty.lanes() == 4 { all } else { all.map(|v| self.shuffled(v, v, first..first + 4)) };
                    self.fused_by(self.cx.lang.fused_singles, four, part)
                })
                .collect();
            while parts.len() > 1 {
                let lanes = 2 * self.b.ty(parts[0]).lanes() as u8;
                parts = parts.chunks(2).map(|x| self.shuffled(x[0], x[1], 0..lanes)).collect();
            }
            return parts[0];
        }
        let mut whole = x;
        for lane in 0..ty.lanes() as u8 {
            let r = all.map(|v| self.b.ins(Inst::Extract(v, lane)));
            let r = self.fused(r[0], r[1], r[2]);
            whole = self.b.ins(Inst::Insert(whole, r, lane));
        }
        whole
    }
    fn fused_by(&mut self, f: DefId, t: Ty, all: [Value; 3]) -> Value {
        if f.is_none() {
            self.unsupported("the fused product and sum of these values");
            return Value::NONE;
        }
        let l = self.lay(t);
        let ops = all.iter().map(|v| Operand { place: Place::Val(Vals::of(&[*v])), lay: l, mode: Mode::Read }).collect();
        let out = self.frames[self.fr].out;
        let r = self.call_def(f, &[], ops, l, None, out);
        self.read(r, l)[0]
    }
    pub fn float_rem(&mut self, x: Value, y: Value) -> Value {
        let ty = self.b.ty(x);
        if self.cx.opts.card && ty.scalar() == Type::F32 {
            return self.float_rem_on_card(x, y);
        }
        if ty.is_vector() || self.cx.lang.float_rem.is_none() {
            self.unsupported("the remainder of these values");
            return Value::NONE;
        }
        let wide = |s: &mut Self, v: Value| if ty == Type::F32 { s.b.cast(dream_ir::CastOp::FpExt, Type::F64, v) } else { v };
        let (a, b) = (wide(self, x), wide(self, y));
        let fl = self.lay(Ty::F64);
        let ops = [a, b].iter().map(|v| Operand { place: Place::Val(Vals::of(&[*v])), lay: fl, mode: Mode::Read }).collect();
        let out = self.frames[self.fr].out;
        let r = self.call_def(self.cx.lang.float_rem, &[], ops, fl, None, out);
        let r = self.read(r, fl)[0];
        if ty == Type::F32 { self.b.cast(dream_ir::CastOp::FpTrunc, Type::F32, r) } else { r }
    }

    fn float_rem_on_card(&mut self, x: Value, y: Value) -> Value {
        use dream_ir::{BinOp as B, UnOp as U};
        let ty = self.b.ty(x);
        let ratio = self.b.bin(B::FDiv, x, y);
        let times = self.b.un(U::FTrunc, ratio);
        let whole = self.b.bin(B::FMul, times, y);
        let rest = self.b.bin(B::FSub, x, whole);
        if ty.is_vector() || self.b.as_fconst(y).is_some_and(|v| f32::from_bits(v as u32).is_finite()) {
            return rest;
        }
        let none = self.b.fconst(ty, 0);
        let is_less = self.b.ins(dream_ir::Inst::Fcmp(dream_ir::Fcc::Eq, times, none));
        self.b.select(is_less, x, rest)
    }
}

#[derive(Clone, Copy)]
struct InBody<'b> {
    b: &'b Body,
    args: Tys,
    given_zeros: bool,
    left: &'b Cell<u32>,
}

impl Cx<'_> {
    pub fn given(&self, d: DefId, args: Tys) -> (DefId, Tys) {
        let p = self.p;
        if !p.traits.contains_key(&p.defs[d].parent) {
            return (d, args);
        }
        if let TyKind::View(t) = args[0].kind() {
            let bare: Vec<Ty> = [t].into_iter().chain(args[1..].iter().copied()).collect();
            return self.given(d, intern_tys(&bare));
        }
        dream_sema::resolve::resolve_method(p, d, args).unwrap_or((d, args))
    }
    pub fn fold_const(&self, d: DefId, args: Tys, depth: u32) -> Option<i128> {
        let (d, args) = self.given(d, args);
        let b = self.bodies.body(d)?;
        self.fold(b, b.value.0, args, depth + 1)
    }
    pub fn fold(&self, b: &Body, e: ExprId, args: Tys, depth: u32) -> Option<i128> {
        if depth > 24 || e.is_none() {
            return None;
        }
        let t = self.mono(b.exprs[e].ty, args);
        let fits = |v: i128| match t.kind() {
            TyKind::Int(i) => {
                let n = i.bits();
                let ok = if i.signed() { v >= -(1 << (n - 1)) && v < 1 << (n - 1) } else { v >= 0 && v < 1 << n };
                ok.then_some(v)
            }
            TyKind::Bool | TyKind::Char => Some(v),
            _ => None,
        };
        match b.exprs[e].kind {
            ExprKind::Int(v) => fits(v),
            ExprKind::Bool(v) => Some(v as i128),
            ExprKind::Char(c) => Some(c as i128),
            ExprKind::Unary(UnOp::Neg, Overflow::Trap, a) => fits(-self.fold(b, a, args, depth + 1)?),
            ExprKind::Cast(a) => {
                let v = self.fold(b, a, args, depth + 1)?;
                let TyKind::Int(to) = t.kind() else { return fits(v) };
                let low = v & ((1 << to.bits()) - 1);
                Some(if to.signed() && low >> (to.bits() - 1) != 0 { low - (1 << to.bits()) } else { low })
            }
            ExprKind::Binary(op, Overflow::Trap, x, y) => {
                let (x, y) = (self.fold(b, x, args, depth + 1)?, self.fold(b, y, args, depth + 1)?);
                let TyKind::Int(int) = t.kind() else { return None };
                let shifts = 0..int.bits() as i128;
                fits(match op {
                    BinOp::Add => x + y,
                    BinOp::Sub => x - y,
                    BinOp::Mul => x.checked_mul(y)?,
                    BinOp::Div if y != 0 => x / y,
                    BinOp::Rem if y != 0 && fits(x / y).is_some() => x % y,
                    BinOp::Shl if shifts.contains(&y) && x >= 0 => x << y,
                    BinOp::Shr if shifts.contains(&y) && x >= 0 => x >> y,
                    BinOp::And if x >= 0 && y >= 0 => x & y,
                    BinOp::Or if x >= 0 && y >= 0 => x | y,
                    BinOp::Xor if x >= 0 && y >= 0 => x ^ y,
                    _ => return None,
                })
            }
            ExprKind::Const(d, a) => self.fold_const(d, self.mono_list(a, args), depth + 1),
            ExprKind::ConstParam(p) => self.mono(p, args).as_const().map(|v| v as i128),
            ExprKind::Field(x, i) => match b.exprs[x].kind {
                ExprKind::Const(d, a) => {
                    let (d, a) = self.given(d, self.mono_list(a, args));
                    let b = self.bodies.body(d)?;
                    self.fold_field(b, b.value.0, i, a, depth + 1)
                }
                _ => self.fold_field(b, x, i, args, depth + 1),
            },
            _ => None,
        }
    }
    fn is_all_zeros(&self, w: InBody, e: ExprId, l: Lay, depth: u32) -> bool {
        if depth > 24 || e.is_none() {
            return false;
        }
        let InBody { b, args, given_zeros, left } = w;
        let goes_on = || left.replace(left.get().saturating_sub(1)) > 0;
        let is = |e: ExprId, l: Lay| self.is_all_zeros(w, e, l, depth + 1);
        let is_itself = |e: ExprId| {
            let ty = self.mono(b.exprs[e].ty, args);
            dream_sema::resolve::is_copy(self.p, ty) && is(e, self.layout(ty))
        };
        let of = |d: DefId, a: Tys, given_zeros: bool| {
            let (d, args) = self.given(d, self.mono_list(a, args));
            if !goes_on() || given_zeros && !self.is_plain_call(d) {
                return given_zeros && self.p.sig(d).intrinsic == Some(Intrinsic::Zeroed);
            }
            let Some(b) = self.bodies.body(d) else { return false };
            let w = InBody { b, args, given_zeros, left };
            if d == self.lang.array_default && let Kind::Array { elem, .. } = l.kind {
                return b.exprs.iter_enumerated().any(|(e, x)| matches!(x.kind, ExprKind::Call { callee: Callee::Trait { .. }, .. }) && self.is_all_zeros(w, e, elem, depth + 1));
            }
            self.is_all_zeros(w, b.value.0, l, depth + 1)
        };
        let is_number = |t: Ty| matches!(self.mono(t, args).kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char);
        match b.exprs[e].kind {
            ExprKind::Float(bits) => bits == 0,
            ExprKind::Int(v) if matches!(l.ty.kind(), TyKind::Float(_)) => v == 0,
            _ if is_number(l.ty) && self.fold(b, e, args, depth) == Some(0) => true,
            ExprKind::Cast(x) if is_number(b.exprs[x].ty) => is_itself(x),
            ExprKind::Tuple(items) => b.expr_lists[items].iter().zip(l.fields()).all(|(i, f)| is(*i, f.lay)),
            ExprKind::Array(items) if let Kind::Array { elem, .. } = l.kind => b.expr_lists[items].iter().all(|i| is(*i, elem)),
            ExprKind::Repeat(x, _) if let Kind::Array { elem, .. } = l.kind => is(x, elem),
            ExprKind::Adt { fields, base, .. } if !base.is_none() => {
                let Kind::Struct(lays) = &l.kind else { return false };
                is(base, l) && b.field_inits[fields].iter().all(|i| i.mode != Mode::Mut && is(i.value, lays[i.field as usize].lay))
            }
            ExprKind::Adt { variant, fields, .. } => {
                let inits = &b.field_inits[fields];
                let (lays, begins) = match &l.kind {
                    Kind::Struct(lays) => (&lays[..], true),
                    Kind::Enum { tag, .. } => {
                        let v = l.variant(variant);
                        (&v.fields[..], matches!(tag, Tag::Niche { dataful, .. } if *dataful == variant) || matches!(tag, Tag::None { .. }) || v.tag == 0)
                    }
                    _ => return false,
                };
                begins && inits.len() == lays.len() && inits.iter().all(|i| i.mode != Mode::Mut && is(i.value, lays[i.field as usize].lay))
            }
            ExprKind::Block { stmts, tail } => is(tail, l) && b.stmts[stmts].iter().all(|s| matches!(s.kind, StmtKind::Let { init, els: ExprId::NONE, .. } if self.fold(b, init, args, depth).is_some() || is_itself(init))),
            ExprKind::Const(d, a) => of(d, a, false),
            ExprKind::Field(x, _) => matches!(self.mono(b.exprs[x].ty, args).kind(), TyKind::Adt(..) | TyKind::Tuple(_)) && is_itself(x),
            ExprKind::Call { callee: Callee::Fn { def, args: a } | Callee::Trait { method: def, args: a, .. }, args: given, .. } => b.args[given].iter().all(|a| a.mode == Mode::Read && is_itself(a.value)) && of(def, a, true),
            ExprKind::Local(x) if matches!(b.locals[x].kind, LocalKind::Param(Mode::Read)) => given_zeros && !b.locals[x].may_change(),
            ExprKind::Local(x) if b.locals[x].kind == LocalKind::Var && !b.locals[x].may_change() => b.stmts.raw.iter().any(|s| match s.kind {
                StmtKind::Let { pat, init, els: ExprId::NONE, .. } => matches!(b.pats[pat].kind, PatKind::Bind { local, sub: PatId::NONE } if local == x) && goes_on() && is(init, l),
                _ => false,
            }),
            _ => false,
        }
    }
    fn is_plain_call(&self, d: DefId) -> bool {
        let sig = self.p.sig(d);
        sig.intrinsic.is_none() && sig.c.is_none() && !sig.has_contracts && !sig.checked && sig.flavor == FnFlavor::Normal
    }
    fn fold_field(&self, b: &Body, x: ExprId, i: u32, args: Tys, depth: u32) -> Option<i128> {
        match b.exprs[x].kind {
            ExprKind::Adt { fields, .. } => self.fold(b, b.field_inits[fields].iter().find(|f| f.field == i)?.value, args, depth),
            ExprKind::Const(d, a) if depth < 24 => {
                let (d, a) = self.given(d, self.mono_list(a, args));
                let b = self.bodies.body(d)?;
                self.fold_field(b, b.value.0, i, a, depth + 1)
            }
            _ => None,
        }
    }
}
