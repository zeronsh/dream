use crate::cx::head_key;
use dream_base::{FxHashMap, Symbol, sym};
use dream_thir::*;
use std::cell::Cell;

pub const DEPTH: u32 = 32;
const NESTED: u32 = 1000;
pub const LARGEST: u32 = 10000;

thread_local! {
    static CUT: Cell<bool> = const { Cell::new(false) };
}
pub fn too_far(ty: Ty, depth: u32) -> bool {
    depth > DEPTH || depth > 0 && ty.size() > LARGEST
}
pub fn why_stopped(p: &Program, env: &[Bound], ty: Ty, t: TraitRef) -> Option<String> {
    let cut = is_cut(|| _ = holds(p, env, ty, t));
    cut.then(|| format!("the search stopped after {DEPTH} steps, each of which asked for one more `impl`: the type is nested too deeply, or an `impl` needs itself for a larger type"))
}
fn is_cut(search: impl FnOnce()) -> bool {
    let before = CUT.replace(false);
    search();
    CUT.replace(before)
}

const FEW_SUPERS: usize = 64;
pub fn with_supers(p: &Program, ty: Ty, t: TraitRef) -> Vec<TraitRef> {
    if p.traits.get(&t.def).is_none_or(|t| t.supers.is_empty()) {
        return vec![t];
    }
    let mut all = vec![t];
    let mut below = vec![usize::MAX];
    let mut times: FxHashMap<DefId, u32> = FxHashMap::default();
    let mut k = 0;
    while k < all.len() {
        if all.len() > FEW_SUPERS && times.is_empty() {
            all.iter().for_each(|t| *times.entry(t.def).or_default() += 1);
        }
        let is_once = !times.is_empty() && times.get(&all[k].def) == Some(&1);
        let round = !is_once && std::iter::successors(Some(below[k]), |b| below.get(*b).copied()).take_while(|b| *b != usize::MAX).any(|b| all[b].def == all[k].def);
        let supers = p.traits.get(&all[k].def).filter(|_| !round).map_or(&[][..], |t| &t.supers[..]);
        if supers.is_empty() {
            k += 1;
            continue;
        }
        let args: Vec<Ty> = std::iter::once(ty).chain(all[k].args.iter().copied()).collect();
        for s in supers {
            let s = TraitRef { def: s.def, args: subst_tys(s.args, &args) };
            let is_new = !times.is_empty() && !times.contains_key(&s.def);
            if is_new || !all.contains(&s) {
                all.push(s);
                below.push(k);
                if !times.is_empty() {
                    *times.entry(s.def).or_default() += 1;
                }
            }
        }
        k += 1;
    }
    all
}

pub fn match_ty(pat: Ty, t: Ty, binds: &mut [Ty]) -> bool {
    if !pat.has(flags::PARAM) {
        return pat == t;
    }
    let all = |a: Tys, b: Tys, binds: &mut [Ty]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| match_ty(*x, *y, binds));
    match (pat.kind(), t.kind()) {
        (TyKind::Param(i, _), _) => {
            let b = &mut binds[i as usize];
            if *b == UNBOUND {
                *b = t;
            }
            *b == t
        }
        (TyKind::View(a), TyKind::View(b)) => match_ty(a, b, binds),
        (TyKind::View(a), _) => match_ty(a, t, binds),
        (TyKind::MutRef(a), TyKind::MutRef(b)) if a.is_lent_behind() != b.is_lent_behind() => false,
        (TyKind::Slice(a), TyKind::Slice(b)) | (TyKind::Ptr(a), TyKind::Ptr(b)) | (TyKind::MutRef(a), TyKind::MutRef(b)) => match_ty(a, b, binds),
        (TyKind::Array(a, n), TyKind::Array(b, m)) | (TyKind::Simd(a, n), TyKind::Simd(b, m)) => match_ty(a, b, binds) && match_ty(n, m, binds),
        (TyKind::Tuple(a), TyKind::Tuple(b)) | (TyKind::ErrorSet(a), TyKind::ErrorSet(b)) | (TyKind::Any(a), TyKind::Any(b)) => all(a, b, binds),
        (TyKind::Adt(d, a), TyKind::Adt(e, b)) | (TyKind::Service(d, a), TyKind::Service(e, b)) => d == e && all(a, b, binds),
        (TyKind::Fn(f), TyKind::Fn(g)) => {
            f.kind == g.kind
                && f.like == g.like
                && f.params.len() == g.params.len()
                && f.params.iter().zip(g.params).all(|(x, y)| x.0 == y.0 && match_ty(x.1, y.1, binds))
                && match_ty(f.ret, g.ret, binds)
                && all(f.needs, g.needs, binds)
                && all(f.fails, g.fails, binds)
        }
        (TyKind::Assoc { .. }, _) => true,
        _ => false,
    }
}
pub const UNBOUND: Ty = Ty(u32::MAX);

pub fn candidates<'p>(p: &'p Program, trait_: DefId, self_ty: Ty) -> impl Iterator<Item = DefId> + use<'p> {
    let at = |k: u64| p.impl_index.get(&(trait_, k)).map_or(&[][..], |v| &v[..]);
    let direct = head_key(self_ty).map_or(&[][..], at);
    direct.iter().chain(at(0)).copied()
}

pub fn find_impl(p: &Program, trait_: DefId, self_ty: Ty, args: Tys) -> Option<(DefId, Tys)> {
    find_impl_in(p, &[], trait_, self_ty, args, 0)
}

pub fn find_impl_in(p: &Program, env: &[Bound], trait_: DefId, self_ty: Ty, args: Tys, depth: u32) -> Option<(DefId, Tys)> {
    const OPEN: u8 = flags::PARAM | flags::INFER;
    if let TyKind::Any(any) = self_ty.kind()
        && crate::any::has(p, any, trait_, args)
    {
        return None;
    }
    let cacheable = !self_ty.has(OPEN) && args.iter().all(|a| !a.has(OPEN)) && env.iter().all(|b| b.ty.has(OPEN));
    let key = (trait_, self_ty, args);
    if cacheable && let Some(hit) = p.impl_cache.get(&key) {
        return hit;
    }
    if too_far(self_ty, depth) {
        CUT.set(true);
        return None;
    }
    let mut answer = None;
    let cut = is_cut(|| answer = search_impl(p, env, trait_, self_ty, args, depth));
    CUT.set(CUT.get() || cut);
    if cacheable && (answer.is_some() || depth == 0 && !cut) {
        p.impl_cache.put(key, answer);
    }
    answer
}
fn search_impl(p: &Program, env: &[Bound], trait_: DefId, self_ty: Ty, args: Tys, depth: u32) -> Option<(DefId, Tys)> {
    if let TyKind::View(x) = self_ty.kind() {
        return if only_reads(p, trait_) { find_impl_in(p, env, trait_, x, args, depth + 1) } else { None };
    }
    for d in candidates(p, trait_, self_ty) {
        let im = &p.impls[&d];
        let of_args = match im.of {
            ImplOf::Trait(t) => t.args,
            ImplOf::Service(_, a) => a,
            ImplOf::Inherent => continue,
        };
        let mut binds = vec![UNBOUND; im.generics.params.len()];
        if !match_ty(im.ty, self_ty, &mut binds) || !of_args.iter().zip(args).all(|(a, b)| match_ty(*a, *b, &mut binds)) {
            continue;
        }
        if binds.contains(&UNBOUND) {
            continue;
        }
        let projected = |a: Ty, b: Ty| !a.has(flags::ASSOC | flags::VIEW) || normalize_in(p, env, a.subst(&binds)) == b;
        if !projected(im.ty, self_ty) || !of_args.iter().zip(args).all(|(a, b)| projected(*a, *b)) {
            continue;
        }
        let ok = im.generics.bounds.iter().all(|b| holds_in(p, env, b.ty.subst(&binds), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, &binds) }, depth + 1));
        if ok {
            return Some((d, intern_tys(&binds)));
        }
    }
    None
}

pub fn is_for(p: &Program, env: &[Bound], im: DefId, t: Ty) -> bool {
    let im = &p.impls[&im];
    let mut binds = vec![UNBOUND; im.generics.params.len()];
    if t.has(flags::INFER) || !match_ty(im.ty, t, &mut binds) || binds.contains(&UNBOUND) {
        return true;
    }
    im.generics.bounds.iter().all(|b| holds_in(p, env, b.ty.subst(&binds), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, &binds) }, 0))
}

pub fn methods_for(p: &Program, trait_: DefId, t: Ty, name: Symbol) -> Vec<(DefId, Tys)> {
    let found = |d: DefId| {
        let im = &p.impls[&d];
        let mut binds = vec![UNBOUND; im.generics.params.len()];
        let fits = matches!(im.of, ImplOf::Trait(_)) && match_ty(im.ty, t, &mut binds) && !binds.contains(&UNBOUND);
        fits.then(|| Some((*im.methods.get(&name)?, intern_tys(&binds)))).flatten()
    };
    candidates(p, trait_, t).filter_map(found).collect()
}

pub fn only_reads(p: &Program, trait_: DefId) -> bool {
    let makes_self = |s: &FnSig| !s.has_body && s.ret.any(&mut |t| matches!(t.kind(), TyKind::Param(0, _)));
    let reads = |m: &(Symbol, DefId)| p.fns.get(&m.1).is_none_or(|s| (!s.has_self || s.params[0].mode == Mode::Read) && !makes_self(s));
    match (p.traits.get(&trait_), p.services.get(&trait_)) {
        (Some(t), _) => t.methods.iter().all(reads) && !crate::owned::asks(p, trait_),
        (_, Some(_)) => false,
        _ => true,
    }
}

pub fn in_env(p: &Program, env: &[Bound], ty: Ty, t: TraitRef) -> bool {
    env.iter().any(|b| b.ty == ty && implies(p, b.trait_, ty, t)) || promised(p, ty).any(|b| implies(p, b, ty, t))
}
pub fn promised(p: &Program, ty: Ty) -> impl Iterator<Item = TraitRef> + '_ {
    let of = match ty.kind() {
        TyKind::Assoc { of, trait_, args, name } => p.traits.get(&trait_).map(|t| (t, of, args, name)),
        _ => None,
    };
    of.into_iter().flat_map(|(t, of, args, name)| {
        let full: Vec<Ty> = std::iter::once(of).chain(args.iter().copied()).collect();
        t.promises.iter().filter(move |b| b.0 == name).map(move |b| TraitRef { def: b.1.def, args: subst_tys(b.1.args, &full) })
    })
}
fn implies(p: &Program, have: TraitRef, ty: Ty, want: TraitRef) -> bool {
    have == want || p.traits.get(&have.def).is_some_and(|t| !t.supers.is_empty()) && with_supers(p, ty, have).contains(&want)
}

pub fn holds(p: &Program, env: &[Bound], ty: Ty, t: TraitRef) -> bool {
    holds_in(p, env, ty, t, 0)
}
pub fn holds_in(p: &Program, env: &[Bound], ty: Ty, t: TraitRef, depth: u32) -> bool {
    ty.has(flags::ERROR) || in_env(p, env, ty, t) || find_impl_in(p, env, t.def, ty, t.args, depth).is_some_and(|(im, _)| asks_more(p, im).is_none()) || builtin(p, env, ty, t) || matches!(ty.kind(), TyKind::View(x) if only_reads(p, t.def) && holds_in(p, env, x, t, depth))
}

const OPERATORS: [&str; 22] = [
    "Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not", "BitAnd", "BitOr", "BitXor", "Shl", "Shr", "AddAssign", "SubAssign", "MulAssign", "DivAssign", "RemAssign", "BitAndAssign", "BitOrAssign", "BitXorAssign", "ShlAssign", "ShrAssign",
];
pub fn is_operator(p: &Program, trait_: DefId) -> bool {
    let name = p.defs[trait_].name;
    OPERATORS.contains(&name.as_str()) && p.lang.items.get(&name) == Some(&trait_)
}
pub fn asks_more(p: &Program, im: DefId) -> Option<Ty> {
    let im = &p.impls[&im];
    let ImplOf::Trait(t) = im.of else { return None };
    let first = im.methods.values().find_map(|m| p.fns.get(m)?.needs.first().copied())?;
    is_operator(p, t.def).then_some(first)
}

pub fn builtin(p: &Program, env: &[Bound], ty: Ty, t: TraitRef) -> bool {
    if let TyKind::Any(any) = ty.kind()
        && crate::any::holds(p, any, t)
    {
        return true;
    }
    let lang = |s: Symbol| p.lang.items.get(&s) == Some(&t.def);
    if lang(sym::COPY) {
        return is_copy_in(p, env, ty);
    }
    if lang(sym::OWNED) {
        return crate::owned::is_owned_in(p, env, ty);
    }
    if lang(sym::PLAIN) {
        return plain(p, env, ty, Bits::Any, 0).is_some();
    }
    if lang(sym::WORDWISE) {
        return plain(p, env, ty, Bits::Kept, 0).is_some();
    }
    if lang(sym::IS) {
        return t.args.first().is_some_and(|is| normalize_in(p, env, ty) == normalize_in(p, env, *is));
    }
    if lang(sym::ITER) {
        return iter_item(p, env, ty).is_some_and(|i| t.args.first() == Some(&i));
    }
    false
}

pub const PLAIN_RULE: &str = "numbers are plain, and so are vectors and arrays of plain values and an `@ordered` struct of plain fields that has no `invariant` and leaves no gap between them; `std.mem.Loose<T>` stores a number without alignment";

pub fn is_plain(p: &Program, t: Ty) -> bool {
    is_plain_in(p, &[], t)
}
pub fn is_plain_in(p: &Program, env: &[Bound], t: Ty) -> bool {
    plain(p, env, t, Bits::Any, 0).is_some()
}
pub const WORDWISE_RULE: &str = "numbers are wordwise, and so are vectors and arrays of wordwise values and an `@ordered` struct of wordwise fields that leaves no gap between them; only a struct of one integer of at most 32 bits may have an `invariant`, one that compares it with constants and holds for 0; `std.mem.Loose<T>` stores a number without alignment";

pub fn is_wordwise(p: &Program, t: Ty) -> bool {
    plain(p, &[], t, Bits::Kept, 0).is_some()
}

#[derive(Clone, Copy, PartialEq)]
enum Bits {
    Any,
    Kept,
}

#[derive(Clone, Copy)]
struct Extent {
    size: u64,
    align: u64,
    known: bool,
}

fn plain(p: &Program, env: &[Bound], t: Ty, bits: Bits, depth: u32) -> Option<Extent> {
    let exact = |size: u64| Some(Extent { size, align: size, known: true });
    match t.kind() {
        TyKind::Int(i) => exact(i.bits() as u64 / 8),
        TyKind::Float(f) => exact(if f == FloatTy::F32 { 4 } else { 8 }),
        TyKind::Simd(x, _) => plain(p, env, x, bits, depth).map(|_| Extent { size: 0, align: 1, known: false }),
        TyKind::Array(x, n) => {
            let x = plain(p, env, x, bits, depth)?;
            Some(match n.kind() {
                TyKind::ConstInt(n) => Extent { size: x.size * n as u64, ..x },
                _ => Extent { known: false, ..x },
            })
        }
        TyKind::Adt(d, args) if depth < NESTED => {
            let a = p.adts.get(&d)?;
            let fields = &a.variants.first()?.fields;
            if p.lang.items.get(&sym::LOOSE) == Some(&d) {
                return plain(p, env, args[0], Bits::Any, depth + 1).map(|x| Extent { align: 1, ..x });
            }
            if a.linear || a.is_enum || a.invariant.is_some() && !(bits == Bits::Kept && a.zero_keeps) || p.defs[d].sealed || !a.ordered && fields.len() > 1 {
                return None;
            }
            let all = joined(fields.iter().map(|f| plain(p, env, f.ty.subst(args), bits, depth + 1)))?;
            let align = all.align.max(a.align as u64);
            (a.align == 1 || all.known && all.size.is_multiple_of(align)).then_some(Extent { align, ..all })
        }
        TyKind::Param(..) | TyKind::Assoc { .. } => {
            let of = *p.lang.items.get(&if bits == Bits::Any { sym::PLAIN } else { sym::WORDWISE })?;
            in_env(p, env, t, TraitRef { def: of, args: &[] }).then_some(Extent { size: 0, align: 1, known: false })
        }
        _ => None,
    }
}
fn joined(parts: impl Iterator<Item = Option<Extent>>) -> Option<Extent> {
    let (mut all, mut count, mut gaps) = (Extent { size: 0, align: 1, known: true }, 0, false);
    for x in parts {
        let x = x?;
        gaps |= x.known && !all.size.is_multiple_of(x.align);
        all = Extent { size: all.size + x.size, align: all.align.max(x.align), known: all.known && x.known };
        count += 1;
    }
    (count == 1 || all.known && !gaps && all.size.is_multiple_of(all.align)).then_some(all)
}

pub fn iter_item(p: &Program, env: &[Bound], ty: Ty) -> Option<Ty> {
    match ty.kind() {
        TyKind::Opaque(f, args) => Some(normalize_in(p, env, p.opaque.get(&f)?.item.subst(args))),
        _ => None,
    }
}

pub fn resolve_method(p: &Program, method: DefId, args: Tys) -> Option<(DefId, Tys)> {
    let trait_ = p.defs[method].parent;
    let n = p.traits[&trait_].generics.params.len();
    let Some((im, iargs)) = find_impl(p, trait_, args[0], intern_tys(&args[1..n])) else {
        let provided = iter_item(p, &[], args[0]).is_some() && p.fns.get(&method).is_some_and(|f| f.has_body);
        return provided.then_some((method, args));
    };
    Some(member_of(p, im, iargs, method, args, n))
}
pub fn resolve_service_method(p: &Program, service: Ty, method: DefId, args: Tys, handler: Ty) -> Option<(DefId, Tys)> {
    let TyKind::Service(d, sargs) = service.kind() else { return None };
    let (im, iargs) = find_impl(p, d, handler, sargs)?;
    Some(member_of(p, im, iargs, method, args, p.services[&d].generics.params.len()))
}
fn member_of(p: &Program, im: DefId, iargs: Tys, method: DefId, args: Tys, n: usize) -> (DefId, Tys) {
    match p.impls[&im].methods.get(&p.defs[method].name) {
        Some(m) => {
            let mut v = iargs.to_vec();
            v.extend_from_slice(&args[n..]);
            (*m, intern_tys(&v))
        }
        None => (method, args),
    }
}
pub fn find_handler(p: &Program, env: &[Bound], service: Ty, handler: Ty) -> Option<(DefId, Tys)> {
    match service.kind() {
        TyKind::Service(d, args) => find_impl_in(p, env, d, handler, args, 0),
        _ => None,
    }
}

pub fn assoc_type(p: &Program, env: &[Bound], of: Ty, trait_: DefId, args: Tys, name: Symbol) -> Option<Ty> {
    let seen = if let TyKind::View(x) = of.kind() { x } else { of };
    if let TyKind::Any(any) = seen.kind()
        && let Some(t) = crate::any::assoc(p, any, trait_, args, name)
    {
        return Some(t);
    }
    let (im, iargs) = find_impl_in(p, env, trait_, of, args, 0)?;
    p.impls[&im].assoc.iter().find(|a| a.0 == name).map(|a| a.1.subst(iargs))
}
pub fn normalize(p: &Program, t: Ty) -> Ty {
    normalize_in(p, &[], t)
}
pub fn normalize_in(p: &Program, env: &[Bound], t: Ty) -> Ty {
    normalize_after(p, env, t, 0)
}
fn normalize_after(p: &Program, env: &[Bound], t: Ty, steps: u32) -> Ty {
    if !t.has(flags::ASSOC | flags::VIEW) || steps > DEPTH {
        return t;
    }
    let t = t.map(&mut |x| normalize_after(p, env, x, steps));
    match t.kind() {
        TyKind::View(x) if is_copy_in(p, env, x) => x,
        TyKind::Assoc { of, trait_, args, name } => match assoc_type(p, env, of, trait_, args, name).or_else(|| stated(p, env, t)) {
            Some(r) => normalize_after(p, env, r, steps + 1),
            None => t,
        },
        _ => t,
    }
}

pub fn stated(p: &Program, env: &[Bound], t: Ty) -> Option<Ty> {
    let TyKind::Assoc { of, .. } = t.kind() else { return None };
    let is = p.lang.items.get(&sym::IS).copied()?;
    if let Some(b) = env.iter().find(|b| b.trait_.def == is && b.ty == t) {
        return Some(b.trait_.args[0]);
    }
    let from = |ty: Ty, have: TraitRef| {
        let known = p.traits.get(&have.def)?;
        if known.equal.is_empty() && known.supers.is_empty() {
            return None;
        }
        with_supers(p, ty, have).into_iter().find_map(|s| {
            let full: Vec<Ty> = std::iter::once(ty).chain(s.args.iter().copied()).collect();
            p.traits.get(&s.def)?.equal.iter().find(|e| e.ty.subst(&full) == t).map(|e| e.trait_.args[0].subst(&full))
        })
    };
    env.iter().find_map(|b| from(b.ty, b.trait_)).or_else(|| promised(p, of).find_map(|b| from(of, b)))
}

pub fn is_copy(p: &Program, t: Ty) -> bool {
    is_copy_in(p, &[], t)
}
pub fn is_copy_in(p: &Program, env: &[Bound], t: Ty) -> bool {
    copyable(p, env, t, 0)
}
fn copyable(p: &Program, env: &[Bound], t: Ty, depth: u32) -> bool {
    let copy = p.lang.items.get(&sym::COPY).copied();
    match t.kind() {
        TyKind::Error | TyKind::View(_) | TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Str | TyKind::Slice(_) | TyKind::Ptr(_) | TyKind::Simd(..) | TyKind::ConstInt(_) => true,
        TyKind::Array(x, _) => copyable(p, env, x, depth),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|x| copyable(p, env, *x, depth)),
        TyKind::Fn(f) => matches!(f.kind, FnKind::Many | FnKind::Address),
        TyKind::MutRef(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Service(..) | TyKind::Any(_) | TyKind::Infer(_) => false,
        TyKind::Param(..) | TyKind::Assoc { .. } => copy.is_some_and(|c| in_env(p, env, t, TraitRef { def: c, args: &[] })),
        TyKind::Adt(d, args) => {
            let closed = !t.has(flags::PARAM | flags::INFER | flags::ASSOC);
            if closed
                && let Some(c) = p.impl_cache.copyable(t)
            {
                return c;
            }
            if p.lang.items.get(&sym::REF) == Some(&d) {
                return true;
            }
            let Some(a) = p.adts.get(&d) else { return false };
            if a.c == Some(CKind::Opaque) {
                return false;
            }
            if a.c.is_some() || p.lang.items.get(&sym::C_FUNCTION) == Some(&d) {
                return true;
            }
            let declared = copy.is_some_and(|c| p.impl_index.contains_key(&(c, head_key(t).unwrap())));
            if a.linear || depth > NESTED || t.size() > LARGEST || !declared && p.defs[d].sealed && ![sym::LOOSE, sym::CSTR, sym::WSTR].iter().any(|s| p.lang.items.get(s) == Some(&d)) || p.own_clone.contains(&d) {
                return false;
            }
            let r = declared || a.variants.iter().flat_map(|v| &v.fields).all(|f| !matches!(f.ty.kind(), TyKind::Ptr(_)) && copyable(p, env, f.ty.subst(args), depth + 1));
            if closed {
                p.impl_cache.set_copyable(t, r);
            }
            r
        }
    }
}
