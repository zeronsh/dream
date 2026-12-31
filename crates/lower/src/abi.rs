use crate::cx::{Cx, InstKey, Part};
use crate::layout::{FieldLay, Kind, Lay, Layout, MAX_COMPS, Tag};
use dream_base::FxHashSet;
use dream_ir::{Conv, FuncAttrs, Inline, Param, Sig, Type};
use dream_obj::Os;
use dream_thir::*;

pub const MAX_REGS: usize = 8;
const MAX_IN_OUT: usize = 4;
const MAX_WHOLE: u64 = 16;
const MAX_WORDS: usize = 3;
const MAX_IN_FLOATS: u64 = 8 * MAX_COMPS as u64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    Value,
    InOut,
    Pointer,
}

#[derive(Clone, Copy, Debug)]
pub struct ParamAbi {
    pub lay: Lay,
    pub mode: Mode,
    pub pass: Pass,
    pub at: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct HandlerAbi {
    pub service: Ty,
    pub ty: Ty,
    pub at: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct FnAbi {
    pub params: Vec<ParamAbi>,
    pub ret: Lay,
    pub ret_ptr: Option<u32>,
    pub ret_words: Vec<Word>,
    pub errs: Option<Lay>,
    pub err_ptr: Option<u32>,
    pub handlers: Vec<HandlerAbi>,
    pub sig: Sig,
    pub attrs: FuncAttrs,
}

pub fn ret_types(l: &Layout) -> Vec<Type> {
    if l.ssa { l.comps.iter().map(|c| c.ty).collect() } else { vec![] }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word {
    pub off: u32,
    pub ty: Type,
}

fn holds_pointers(l: Lay) -> bool {
    let any = |fields: &[FieldLay]| fields.iter().any(|f| holds_pointers(f.lay));
    match &l.kind {
        Kind::Scalar => l.comps.iter().any(|c| c.ty.is_ptr()),
        Kind::Struct(fields) => any(fields),
        Kind::Enum { variants, .. } => variants.iter().any(|v| any(&v.fields)),
        Kind::Array { elem, .. } => holds_pointers(elem),
    }
}
fn is_told_by_its_parts(ty: Ty) -> bool {
    match ty.kind() {
        TyKind::Array(..) | TyKind::Tuple(_) | TyKind::Adt(..) | TyKind::Closure(..) | TyKind::ErrorSet(_) => true,
        TyKind::Opaque(..) => false,
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::Str | TyKind::Slice(_) => false,
        TyKind::MutRef(_) | TyKind::View(_) | TyKind::Ptr(_) | TyKind::Fn(_) | TyKind::Any(_) => false,
        TyKind::Error | TyKind::Never | TyKind::ConstInt(_) | TyKind::Service(..) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Infer(_) => false,
    }
}
fn is_padding(from: u64, to: u64, align: u32) -> bool {
    from.next_multiple_of(align as u64) >= to
}
fn fields_reach_everywhere(l: Lay, fields: &[FieldLay]) -> bool {
    let mut held: Vec<&FieldLay> = fields.iter().filter(|f| !f.lay.zero()).collect();
    held.sort_by_key(|f| f.off);
    let mut end = 0;
    for f in held {
        if !is_padding(end, f.off as u64, f.lay.align) {
            return false;
        }
        end = end.max(f.off as u64 + f.lay.size);
    }
    is_padding(end, l.size, l.align) && end > 0
}
fn is_told(l: Lay) -> bool {
    is_told_by_its_parts(l.ty)
        && match &l.kind {
            Kind::Scalar => false,
            Kind::Struct(fields) => fields_reach_everywhere(l, fields),
            Kind::Array { elem, count } => elem.size.checked_mul(*count) == Some(l.size),
            Kind::Enum { tag, variants } => {
                let tag = match *tag {
                    Tag::None { .. } => 0,
                    Tag::Direct { ty } => ty.bytes(),
                    Tag::Niche { ty, off, .. } => off + ty.bytes(),
                };
                let ends = variants.iter().filter(|v| !v.absent).flat_map(|v| &v.fields).map(|f| f.off as u64 + f.lay.size);
                is_padding(ends.max().unwrap_or(0).max(tag as u64), l.size, l.align)
            }
        }
}
fn leaves(l: Lay, at: u32, out: &mut Vec<Word>) {
    if l.ssa {
        out.extend(l.comps.iter().map(|c| Word { off: at + c.off, ty: c.ty }));
        return;
    }
    if !is_told(l) {
        out.extend((0..l.size as u32).map(|k| Word { off: at + k, ty: Type::I8 }));
        return;
    }
    match &l.kind {
        Kind::Scalar => unreachable!("{:?} is told by its components", l.ty),
        Kind::Struct(fields) => fields.iter().for_each(|f| leaves(f.lay, at + f.off, out)),
        Kind::Array { elem, count } => (0..*count as u32).for_each(|k| leaves(elem, at + k * elem.size as u32, out)),
        Kind::Enum { tag, variants } => {
            match *tag {
                Tag::None { .. } => {}
                Tag::Direct { ty } => out.push(Word { off: at, ty }),
                Tag::Niche { ty, off, .. } => out.push(Word { off: at + off, ty }),
            }
            variants.iter().filter(|v| !v.absent).flat_map(|v| &v.fields).for_each(|f| leaves(f.lay, at + f.off, out));
        }
    }
}
fn floats_alone(parts: &[Word]) -> Vec<Word> {
    let end = |w: &Word| w.off + w.ty.bytes();
    let alone = |w: &Word| w.ty.is_float() && !w.ty.is_vector() && parts.iter().all(|x| x == w || x.off >= end(w) || end(x) <= w.off);
    let mut floats: Vec<Word> = parts.iter().filter(|w| alone(w)).copied().collect();
    floats.sort_by_key(|w| w.off);
    floats.dedup();
    floats
}
fn floats_in_memory(l: Lay) -> u32 {
    if l.lazy() || l.size > MAX_IN_FLOATS {
        return 0;
    }
    let mut parts = vec![];
    leaves(l, 0, &mut parts);
    Param::floats_of(floats_alone(&parts).iter().map(|w| (w.off, w.ty)))
}
fn words(l: Lay) -> Vec<Word> {
    if l.ssa || l.lazy() || l.dead || l.size > MAX_IN_FLOATS || holds_pointers(l) {
        return vec![];
    }
    let mut parts = vec![];
    leaves(l, 0, &mut parts);
    let floats = floats_alone(&parts);
    let size = l.size as u32;
    if (1..=MAX_COMPS).contains(&floats.len()) {
        let words = around(&floats, &parts, size);
        if words.len() <= MAX_COMPS {
            return words;
        }
    }
    if l.size > MAX_WHOLE || size.count_ones() as usize > MAX_WORDS { vec![] } else { around(&[], &parts, size) }
}
fn around(floats: &[Word], parts: &[Word], size: u32) -> Vec<Word> {
    let holds = |from: u32, to: u32| parts.iter().any(|p| p.off < to && from < p.off + p.ty.bytes());
    let mut words = vec![];
    let mut off = 0;
    let mut floats = floats.iter().peekable();
    while off < size {
        let word = match floats.next_if(|f| f.off == off) {
            Some(f) => *f,
            None => {
                let room = floats.peek().map_or(size, |f| f.off) - off;
                let most = room.ilog2().min(off.trailing_zeros()).min(3);
                let is_enough = |k: &u32| !holds(off + (1 << k), off + (1 << most));
                Word { off, ty: Type::int_of_bytes(1 << (0..most).find(is_enough).unwrap_or(most)) }
            }
        };
        let end = off + word.ty.bytes();
        if holds(off, end) {
            words.push(word);
        }
        off = end;
    }
    words
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Plain,
    Handler,
    Lender,
    Keeper,
}
pub struct Shape<'s> {
    pub params: &'s [(Mode, Ty, Role)],
    pub ret: Ty,
    pub errs: Ty,
    pub needs: &'s [(Ty, Ty)],
}

pub fn build(cx: &Cx, s: Shape, attrs: FuncAttrs) -> FnAbi {
    build_as(cx, s, attrs, Conv::Dream)
}
fn build_as(cx: &Cx, s: Shape, attrs: FuncAttrs, conv: Conv) -> FnAbi {
    let ret_words = if cx.opts.card { vec![] } else { words(cx.layout(s.ret)) };
    build_with(cx, s, attrs, conv, ret_words)
}
fn build_with(cx: &Cx, s: Shape, attrs: FuncAttrs, conv: Conv, ret_words: Vec<Word>) -> FnAbi {
    let ret = cx.layout(s.ret);
    let gives_a_place = s.ret.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_)));
    let fallible = !matches!(s.errs.kind(), TyKind::ErrorSet([]));
    let errs = fallible.then(|| cx.layout(s.errs));
    let mut sig = Sig { conv, ..Sig::default() };
    let mut hidden = |l: Lay| {
        sig.params.push(Param { flags: Param::NOALIAS | Param::NONNULL, deref: l.size as u32, align_log2: l.align.trailing_zeros() as u8, ..Param::new(cx.pointer()) });
        sig.params.len() as u32 - 1
    };
    let ret_ptr = (!ret.ssa && ret_words.is_empty()).then(|| hidden(ret));
    let err_ptr = errs.filter(|e| !e.ssa).map(&mut hidden);
    let ctx = s.needs.iter().position(|(n, h)| matches!(n.kind(), TyKind::Service(d, _) if d == cx.lang.alloc) && !cx.layout(*h).zero()).or_else(|| s.needs.iter().position(|(_, h)| !cx.layout(*h).zero()));
    let mut handlers = vec![];
    for (i, (service, h)) in s.needs.iter().enumerate() {
        let l = cx.layout(*h);
        let at = (!l.zero()).then(|| {
            let pinned = if ctx == Some(i) && conv == Conv::Dream { Param::CTX } else { 0 };
            let TyKind::Closure(_, _, [handler, ..]) = h.kind() else { unreachable!() };
            let known = if cx.stays_as_provided(*handler) && !holds_used_up(cx, *handler) {
                Param::READONLY
            } else if cx.handler_changes(*service, *h) {
                Param::UNSHARED
            } else {
                0
            };
            sig.params.push(Param { flags: Param::NONNULL | pinned | known, deref: l.size as u32, align_log2: l.align.trailing_zeros() as u8, ..Param::new(cx.pointer()) });
            sig.params.len() as u32 - 1
        });
        handlers.push(HandlerAbi { service: *service, ty: *h, at });
    }
    let classes = |l: Lay| {
        let (g, f) = l.class_count();
        (g, if cx.opts.before_avx { f + l.halves() } else { f })
    };
    let count = |l: Lay| if l.ssa { classes(l) } else { (0, 0) };
    let (r, e) = (count(ret), errs.map_or((0, 0), count));
    let in_floats = ret_words.iter().filter(|w| w.ty.is_float()).count();
    let mut used = ((r.0 + ret_words.len() - in_floats).max(e.0), (r.1 + in_floats).max(e.1));
    let mut outs = vec![];
    let mut params = vec![];
    for &(mode, ty, role) in s.params {
        let handler = role == Role::Handler;
        let lay = cx.param_layout(ty);
        let at = sig.params.len() as u32;
        let view = matches!(ty.kind(), TyKind::Slice(_));
        let points = view || ty == Ty::STR;
        let lends = role == Role::Lender;
        let keeps = role == Role::Keeper && matches!(ty.kind(), TyKind::Adt(d, _) if d == cx.lang.vec || d == cx.lang.string);
        let (g, f) = classes(lay);
        let pass = if handler {
            if lay.zero() { Pass::Value } else { Pass::Pointer }
        } else if !lay.ssa {
            Pass::Pointer
        } else if mode != Mode::Mut || lay.zero() || lends {
            Pass::Value
        } else if conv == Conv::Dream && !cx.opts.homes && !gives_a_place && lay.n() <= MAX_IN_OUT && used.0 + g + used.1 + f <= MAX_REGS {
            used = (used.0 + g, used.1 + f);
            outs.extend(lay.comps.iter().map(|c| c.ty));
            Pass::InOut
        } else {
            Pass::Pointer
        };
        if pass == Pass::Pointer {
            let known = match mode {
                Mode::Mut if handler && cx.stays_when_changed(ty) => Param::READONLY,
                Mode::Read if handler && cx.stays_as_provided(ty) && !holds_used_up(cx, ty) => Param::READONLY,
                Mode::Mut if handler => Param::UNSHARED,
                _ if handler => 0,
                Mode::Read if holds_used_up(cx, ty) => 0,
                Mode::Read => Param::READONLY,
                Mode::Mut if ty.has(flags::OPAQUE) => 0,
                _ => Param::NOALIAS,
            };
            sig.params.push(Param { flags: known | Param::NONNULL, deref: if lay.lazy() { 0 } else { lay.size as u32 }, align_log2: if lay.lazy() { 0 } else { lay.align.trailing_zeros() as u8 }, floats: floats_in_memory(lay), ..Param::new(cx.pointer()) });
        } else {
            for (k, c) in lay.comps.iter().enumerate() {
                let mut p = Param::new(c.ty);
                if points && k == 0 {
                    p.flags = Param::NONNULL | if lends && mode == Mode::Mut { Param::NOALIAS } else { Param::READONLY };
                }
                if keeps && k == 0 {
                    p.flags = Param::NONNULL | if mode == Mode::Read { Param::READONLY } else { Param::NOALIAS };
                }
                sig.params.push(p);
            }
        }
        params.push(ParamAbi { lay, mode, pass, at });
    }
    sig.rets = ret_types(ret);
    sig.rets.extend(ret_words.iter().map(|w| w.ty));
    sig.rets.extend(&outs);
    sig.errs = errs.map(|e| {
        let mut v = ret_types(e);
        v.extend(&outs);
        v
    });
    let by_address = params.first().is_none_or(|p| p.pass != Pass::InOut);
    let attrs = FuncAttrs { grows: if by_address { 0 } else { attrs.grows }, ..attrs };
    FnAbi { params, ret, ret_ptr, ret_words, errs, err_ptr, handlers, sig, attrs }
}

fn holds_used_up(cx: &Cx, t: Ty) -> bool {
    fn walk(cx: &Cx, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        if !t.has(flags::CLOSURE) {
            return false;
        }
        if let TyKind::Closure(d, id, args) = t.kind()
            && d.is_some()
        {
            if !seen.insert(t) {
                return false;
            }
            let c = cx.shape(d, id);
            if c.kind == FnKind::Once || c.is_emptied || c.captures.iter().any(|x| walk(cx, cx.mono_in_closure(d, id, x.declared, args), seen)) {
                return true;
            }
        }
        t.any_part(&mut |x| walk(cx, x, seen))
    }
    walk(cx, t, &mut FxHashSet::default())
}

pub fn flat_errors(cx: &Cx, fails: &[Ty], args: Tys) -> Vec<Ty> {
    let mut out = vec![];
    for f in fails {
        match cx.mono(*f, args).kind() {
            TyKind::ErrorSet(ts) => out.extend_from_slice(ts),
            TyKind::Never => {}
            _ => out.push(cx.mono(*f, args)),
        }
    }
    out
}

pub fn closure_errors(cx: &Cx, t: Ty) -> Vec<Ty> {
    match t.kind() {
        TyKind::Closure(d, id, args) if d.is_some() => {
            let c = cx.shape(d, id);
            let mut v = flat_errors(cx, &c.fails, args);
            v.extend(errors_of_callbacks(cx, d, args, |i| c.captures.iter().any(|x| x.declared.any(&mut |t| type_param(t) == Some(i)))));
            v
        }
        TyKind::Opaque(d, args) => fn_errors(cx, d, args),
        _ => vec![],
    }
}
pub fn transparent_errors(cx: &Cx, d: DefId, args: Tys) -> Vec<Ty> {
    errors_of_callbacks(cx, d, args, |_| true)
}
fn errors_of_callbacks(cx: &Cx, d: DefId, args: Tys, is_called: impl Fn(usize) -> bool) -> Vec<Ty> {
    let Some(sig) = cx.p.fns.get(&d) else { return vec![] };
    let mut out = vec![];
    for (i, g) in sig.generics.params.iter().enumerate() {
        let mut listed = vec![];
        let passes_on = match g.kind {
            GenericKind::Implicit(bound) => {
                if let TyKind::Fn(f) = bound.kind() {
                    listed = flat_errors(cx, f.fails, args);
                }
                true
            }
            GenericKind::Type => i == 0 && cx.p.defs[d].parent == cx.lang.iter || sig.generics.bounds.iter().any(|b| b.trait_.def == cx.lang.iter && type_param(b.ty) == Some(i)),
            _ => false,
        };
        if passes_on && is_called(i) {
            out.extend(closure_errors(cx, args[i]).into_iter().filter(|e| !listed.contains(e)));
        }
    }
    out
}
pub fn with_passing_errors(cx: &Cx, d: DefId, args: Tys) -> Tys {
    let Some(sig) = cx.p.fns.get(&d) else { return args };
    let all = &sig.generics.params;
    if !all.iter().any(|g| g.kind == GenericKind::Errors) {
        return args;
    }
    let mut out = args.to_vec();
    for (i, g) in all.iter().enumerate() {
        let GenericKind::Implicit(bound) = g.kind else { continue };
        let TyKind::Fn(f) = bound.kind() else { continue };
        let Some(open) = f.fails.iter().find_map(|t| type_param(*t).filter(|e| all[*e].kind == GenericKind::Errors && only_fails_with(sig, *e))) else { continue };
        let named = flat_errors(cx, f.fails, args);
        let passing: Vec<Ty> = closure_errors(cx, args[i]).into_iter().filter(|t| !named.contains(t)).collect();
        if !passing.is_empty() {
            out[open] = Ty::error_set(&[flat_errors(cx, &[out[open]], &[]), passing].concat());
        }
    }
    if out == args { args } else { intern_tys(&out) }
}
fn type_param(t: Ty) -> Option<usize> {
    if let TyKind::Param(i, _) = t.kind() { Some(i as usize) } else { None }
}
fn only_fails_with(sig: &FnSig, e: usize) -> bool {
    let has = |t: Ty| t.any(&mut |x| type_param(x) == Some(e));
    let in_callback = |g: &GenericParam| match g.kind {
        GenericKind::Implicit(t) => if let TyKind::Fn(f) = t.kind() { has(f.ret) || f.params.iter().any(|p| has(p.1)) } else { has(t) },
        _ => false,
    };
    !has(sig.ret) && !sig.params.iter().any(|p| has(p.ty)) && !sig.generics.params.iter().any(in_callback)
}
pub fn fn_errors(cx: &Cx, d: DefId, args: Tys) -> Vec<Ty> {
    let Some(sig) = cx.p.fns.get(&d) else { return vec![] };
    let mut out = flat_errors(cx, &sig.fails, args);
    out.extend(transparent_errors(cx, d, args));
    out
}

fn role(declared: Ty, is_steady: bool) -> Role {
    match declared.kind() {
        TyKind::Slice(_) => Role::Lender,
        _ if is_steady => Role::Keeper,
        _ => Role::Plain,
    }
}

pub fn of(cx: &Cx, k: InstKey) -> FnAbi {
    let n = cx.generic_count(k.def);
    match k.part {
        Part::Behind => of(cx, InstKey { def: k.def, part: Part::Fn, args: intern_tys(&k.args[1..]) }),
        Part::Handed => {
            let TyKind::Fn(f) = k.args[0].kind() else { unreachable!() };
            handed(cx, f.params, f.ret, f.fails, &with_an_alloc(cx, f.needs.to_vec(), k.args.len() - 1), &k.args[1..])
        }
        Part::Held { id, given } => {
            let c = cx.shape(k.def, id);
            let (own, handlers) = k.args.split_at(k.args.len() - given as usize);
            let own = intern_tys(own);
            let params: Vec<_> = c.params.iter().map(|p| (p.mode, cx.mono_in_closure(k.def, id, p.ty, own))).collect();
            let services = with_an_alloc(cx, c.given.iter().map(|g| cx.mono(*g, own)).collect(), given as usize);
            handed(cx, &params, cx.mono_in_closure(k.def, id, c.ret, own), &flat_errors(cx, &c.fails, own), &services, handlers)
        }
        Part::Fn if cx.dispatches(&k) => {
            let sig = cx.p.sig(k.def);
            let params: Vec<_> = sig.params.iter().enumerate().map(|(i, p)| (p.mode, cx.mono(p.ty, k.args), if i == 0 || matches!(p.ty.kind(), TyKind::Slice(_)) { Role::Lender } else { Role::Plain })).collect();
            let needs: Vec<(Ty, Ty)> = cx.needs(k.def, k.args).into_iter().zip(k.args[n..].iter().copied()).collect();
            build(cx, Shape { params: &params, ret: cx.mono_inside(k.def, sig.ret, k.args), errs: Ty::error_set(&fn_errors(cx, k.def, k.args)), needs: &needs }, FuncAttrs::default())
        }
        Part::Fn | Part::Lent | Part::Chained | Part::Named => {
            if cx.p.defs[k.def].kind == DefKind::Test {
                let needs: Vec<(Ty, Ty)> = cx.needs(k.def, k.args).into_iter().zip(k.args[n..].iter().copied()).collect();
                let errs = cx.p.fns.get(&k.def).map_or(vec![], |s| flat_errors(cx, &s.fails, k.args));
                return build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&errs), needs: &needs }, FuncAttrs::default());
            }
            let sig = cx.p.sig(k.def);
            let handles = sig.has_self && cx.handles_service(cx.mono(sig.params[0].ty, k.args));
            let faces = &cx.face(k.def).params;
            let chained = !matches!(k.part, Part::Fn | Part::Lent);
            let params: Vec<_> = sig
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let ty = cx.mono(p.ty, k.args);
                    let role = if chained { link_role(cx, i, ty) } else if i == 0 && handles { Role::Handler } else { role(p.ty, faces.get(i).is_some_and(|f| f.steady)) };
                    (p.mode, ty, role)
                })
                .collect();
            let needs: Vec<(Ty, Ty)> = cx.needs(k.def, k.args).into_iter().zip(k.args[n..].iter().copied()).collect();
            let attrs = FuncAttrs {
                inline: match sig.inline {
                    InlineHint::Auto => Inline::Auto,
                    InlineHint::Always => Inline::Always,
                    InlineHint::Never if cx.is_open_on_a_page(sig) => Inline::Auto,
                    InlineHint::Never => Inline::Never,
                },
                insists: sig.inline == InlineHint::Always && (!cx.comes_with_the_compiler(k.def) || !cx.opts.small && !cx.p.is_std(k.def)),
                cold: sig.cold,
                newer: sig.newer,
                align_log2: sig.align_log2,
                scalar: sig.scalar,
                grows: if k.def == cx.lang.vec_grow_for && needs.iter().all(|n| cx.is_arena(n.1)) { cx.layout(k.args[0]).size.min(u32::MAX as u64) as u32 } else { 0 },
                laws: crate::laws::of(cx, k),
                export: k.def == cx.lang.rt_trapped,
                ..FuncAttrs::default()
            };
            let ret = cx.mono_inside(k.def, sig.ret, k.args);
            let ret = if k.part == Part::Lent { Ty::new(TyKind::View(ret)) } else { ret };
            build_as(cx, Shape { params: &params, ret, errs: Ty::error_set(&fn_errors(cx, k.def, k.args)), needs: &needs }, attrs, if chained { Conv::Chain } else { Conv::Dream })
        }
        Part::Closure(id) => {
            let env = Ty::new(TyKind::Closure(k.def, id, k.args));
            let c = cx.shape(k.def, id);
            let mut params = vec![(Mode::Read, env, Role::Plain)];
            params.extend(c.params.iter().map(|p| (p.mode, cx.mono_in_closure(k.def, id, p.ty, k.args), role(p.ty, p.is_steady))));
            let attrs = FuncAttrs { inline: Inline::Auto, newer: cx.p.fns.get(&k.def).is_some_and(|s| s.newer), scalar: cx.p.fns.get(&k.def).is_some_and(|s| s.scalar), ..FuncAttrs::default() };
            build(cx, Shape { params: &params, ret: cx.mono_in_closure(k.def, id, c.ret, k.args), errs: Ty::error_set(&closure_errors(cx, env)), needs: &[] }, attrs)
        }
        Part::OwnedCode(id) => {
            let c = cx.shape(k.def, id);
            let params: Vec<_> = c.params.iter().map(|p| (p.mode, cx.mono_in_closure(k.def, id, p.ty, k.args))).collect();
            owned(cx, &params, cx.mono_in_closure(k.def, id, c.ret, k.args), &flat_errors(cx, &c.fails, k.args))
        }
        Part::Interrupt { line, .. } | Part::Interrupted { line, .. } => {
            let is_entry = matches!(k.part, Part::Interrupt { .. });
            let params = vec![(Mode::Read, Ty::USIZE, Role::Plain); 1 + (cx.opts.target.arch == dream_obj::Arch::X64 && dream_ir::gets_code_on_x86(line)) as usize];
            let align_log2 = if is_entry { cx.p.fns.get(&k.def).map_or(0, |s| s.align_log2) } else { 0 };
            let attrs = FuncAttrs { inline: Inline::Never, align_log2, ..FuncAttrs::default() };
            build_as(cx, Shape { params: &params, ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs, if is_entry { Conv::Interrupt } else { Conv::Dream })
        }
        Part::Ended { gets_code, .. } => {
            let params = vec![(Mode::Read, Ty::USIZE, Role::Plain); 2 + gets_code as usize];
            build(cx, Shape { params: &params, ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs { inline: Inline::Never, cold: true, ..FuncAttrs::default() })
        }
        Part::ItemCode => {
            let sig = cx.p.sig(k.def);
            let params: Vec<_> = sig.params.iter().map(|p| (p.mode, cx.mono(p.ty, k.args))).collect();
            let lent = [cx.lent_record()];
            let handlers = if cx.takes_memory_over(&params, &[]) { &lent[..] } else { &[] };
            handed(cx, &params, cx.mono(sig.ret, k.args), &fn_errors(cx, k.def, k.args), &with_an_alloc(cx, vec![], handlers.len()), handlers)
        }
        Part::Next | Part::State => {
            let ty = Ty::new(TyKind::Opaque(k.def, k.args));
            build_with(cx, Shape { params: &[(Mode::Mut, ty, Role::Plain)], ret: cx.next_result(k.def, k.args), errs: Ty::error_set(&fn_errors(cx, k.def, k.args)), needs: &[] }, FuncAttrs::default(), Conv::Dream, vec![])
        }
        Part::Entry | Part::TestEntry => {
            let attrs = FuncAttrs { inline: Inline::Never, export: true, ..FuncAttrs::default() };
            build(cx, Shape { params: &[(Mode::Read, Ty::ptr(Ty::U8), Role::Plain)], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs)
        }
        Part::TestsPlace => {
            let attrs = FuncAttrs { inline: Inline::Never, export: true, ..FuncAttrs::default() };
            build(cx, Shape { params: &[], ret: Ty::USIZE, errs: Ty::error_set(&[]), needs: &[] }, attrs)
        }
        Part::TestTable | Part::SomeTests(_) => build(cx, Shape { params: &[(Mode::Read, Ty::USIZE, Role::Plain)], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() }),
        Part::Extern(_, params) => {
            let mut abi = FnAbi { attrs: FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() }, ..of_system(cx, params as usize) };
            if cx.opts.target.os.has_elf_programs() {
                abi.sig.conv = crate::c::conv_of(cx.opts.target);
            }
            abi
        }
        Part::Import(_, sig) => {
            let attrs = FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() };
            FnAbi { sig: sig.clone(), ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::Block(op) => FnAbi { sig: op.sig(), ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, op.attrs()) },
        Part::Early => {
            let sig = Sig { params: vec![Param::new(cx.pointer())], ..Sig::default() };
            FnAbi { sig, ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs::default()) }
        }
        Part::Away(..) => build(cx, Shape { params: &[(Mode::Read, Ty::USIZE, Role::Plain)], ret: Ty::USIZE, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() }),
        Part::AwayOnStack(..) => build(cx, Shape { params: &[(Mode::Read, Ty::USIZE, Role::Plain); 2], ret: Ty::USIZE, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs { inline: Inline::Never, own_stack: true, ..FuncAttrs::default() }),
        Part::Through(name, sig) => {
            let pointer = (name == dream_base::sym::EMPTY).then_some(Type::PTR);
            let params = sig.params.iter().map(|p| p.ty).chain(pointer).map(Param::new).collect();
            let attrs = FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() };
            FnAbi { sig: Sig { params, rets: sig.rets.clone(), ..Sig::default() }, ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::Exports => build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs::default()),
        Part::Attaches(_, sig) => {
            let attrs = FuncAttrs { inline: Inline::Never, cold: true, ..FuncAttrs::default() };
            FnAbi { sig: crate::c::attaching(sig), ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::Ready => {
            let attrs = FuncAttrs { inline: Inline::Never, export: true, ..FuncAttrs::default() };
            FnAbi { sig: Sig { rets: vec![Type::I32], conv: crate::c::conv_of(cx.opts.target), ..Sig::default() }, ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::Rescued => {
            let attrs = FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() };
            FnAbi { sig: Sig { params: vec![Param::new(Type::PTR)], conv: crate::c::conv_of(cx.opts.target), ..Sig::default() }, ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::Called | Part::Served { .. } => {
            let attrs = FuncAttrs { inline: Inline::Never, export: k.part == Part::Called && (cx.exported(k.def).is_some() || cx.p.is_called_by_the_system(k.def)), align_log2: cx.p.fns.get(&k.def).map_or(0, |s| s.align_log2), ..FuncAttrs::default() };
            FnAbi { sig: crate::c::called(cx, k).sig(cx, k.def), ..build(cx, Shape { params: &[], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, attrs) }
        }
        Part::ConstEval(_) => build(cx, Shape { params: &[(Mode::Read, Ty::ptr(Ty::U8), Role::Plain)], ret: Ty::UNIT, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs::default()),
    }
}

fn link_role(cx: &Cx, i: usize, ty: Ty) -> Role {
    match ty.kind() {
        TyKind::Slice(_) => Role::Lender,
        _ if i == 0 && cx.handles_service(ty) => Role::Handler,
        _ => Role::Plain,
    }
}
pub fn link(cx: &Cx, f: &FnTy) -> FnAbi {
    let params: Vec<_> = f.params.iter().enumerate().map(|(i, (m, t))| (*m, *t, link_role(cx, i, *t))).collect();
    build_as(cx, Shape { params: &params, ret: f.ret, errs: Ty::error_set(f.fails), needs: &[] }, FuncAttrs::default(), Conv::Chain)
}

pub fn owned(cx: &Cx, params: &[(Mode, Ty)], ret: Ty, errs: &[Ty]) -> FnAbi {
    let mut v = vec![(Mode::Read, Ty::ptr(Ty::U8), Role::Plain)];
    v.extend(params.iter().map(|(m, t)| (*m, *t, Role::Plain)));
    build(cx, Shape { params: &v, ret, errs: Ty::error_set(errs), needs: &[] }, FuncAttrs::default())
}

fn with_an_alloc(cx: &Cx, mut services: Vec<Ty>, handlers: usize) -> Vec<Ty> {
    if handlers > services.len() {
        services.push(cx.alloc_service());
    }
    services
}

fn handed(cx: &Cx, params: &[(Mode, Ty)], ret: Ty, errs: &[Ty], services: &[Ty], handlers: &[Ty]) -> FnAbi {
    let mut v = vec![(Mode::Read, Ty::func(FnKind::Owned, &[], Ty::UNIT, &[], &[]), Role::Plain)];
    v.extend(params.iter().map(|(m, t)| (*m, *t, Role::Plain)));
    let needs: Vec<(Ty, Ty)> = services.iter().copied().zip(handlers.iter().copied()).collect();
    build(cx, Shape { params: &v, ret, errs: Ty::error_set(errs), needs: &needs }, FuncAttrs::default())
}

pub fn of_system(cx: &Cx, params: usize) -> FnAbi {
    let mut abi = plain(cx, &vec![Ty::USIZE; params], Ty::ISIZE);
    if cx.opts.target.os == Os::Windows {
        abi.sig.conv = Conv::Win64;
    }
    abi
}

pub fn plain(cx: &Cx, params: &[Ty], ret: Ty) -> FnAbi {
    let v: Vec<_> = params.iter().map(|t| (Mode::Read, *t, Role::Plain)).collect();
    build(cx, Shape { params: &v, ret, errs: Ty::error_set(&[]), needs: &[] }, FuncAttrs::default())
}
