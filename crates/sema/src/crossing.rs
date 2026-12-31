use crate::cx::{Cx, def_span};
use dream_ast::{ItemKind, TyKind as Written};
use dream_base::{Diag, FxHashMap, FxHashSet, Span, Symbol, sym};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq)]
enum At {
    Param,
    Element,
    Result,
    Answer,
    Field,
    Given,
}

#[derive(Clone, Copy, PartialEq)]
enum Passed {
    Nothing,
    Whole(u32),
    Fraction(u32),
    Unknown,
}
impl Passed {
    fn differs(self, other: Passed) -> bool {
        self != other && ![self, other].iter().any(|p| matches!(p, Passed::Nothing | Passed::Unknown))
    }
}

fn has_many_shapes(symbol: &str) -> bool {
    const TAKE_WHAT_IS_ASKED_FOR: [&str; 13] = ["open", "open64", "openat", "openat64", "fcntl", "fcntl64", "ioctl", "syscall", "prctl", "ptrace", "semctl", "mremap", "clone"];
    let name = symbol.split_once('@').map_or(symbol, |n| n.0);
    name.starts_with("objc_msgSend") || name.contains("printf") || name.contains("scanf") || TAKE_WHAT_IS_ASKED_FOR.contains(&name)
}

fn two_owners(span: Span, name: &str, other: String) -> Diag {
    let d = Diag::error("E0722", span, format!("`{name}` changes or makes more than one `foreign type`, and what it stores belongs to the memory of one of them"));
    d.note(format!("each has memory of its own that ends with it: only look at the others (`x: view {other}`), or keep them all in one type and hand out numbers for its parts, such as a `Key` or an index"))
}

impl Cx<'_> {
    fn is_item(&self, d: DefId, name: Symbol) -> bool {
        self.p.lang.items.get(&name) == Some(&d)
    }
    fn is_address(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Ptr(_) | TyKind::Error => true,
            TyKind::View(t) => self.is_opaque(t),
            TyKind::Adt(d, _) => self.p.unit_of_c_text(d).is_some() || self.is_item(d, sym::C_FUNCTION) || self.is_around_address(d),
            _ => false,
        }
    }
    fn is_opaque(&self, t: Ty) -> bool {
        let t = if let TyKind::View(inner) = t.kind() { inner } else { t };
        t.as_adt().is_some_and(|(d, _)| self.p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Opaque)))
    }
    fn is_around_address(&self, d: DefId) -> bool {
        let Some(Adt { is_enum: false, c: None, variants, .. }) = self.p.adts.get(&d) else { return false };
        let mut fields = variants.iter().flat_map(|v| &v.fields).filter(|f| !matches!(f.ty.kind(), TyKind::Array(_, n) if n.kind() == TyKind::ConstInt(0)));
        fields.next().is_some_and(|f| matches!(f.ty.kind(), TyKind::Ptr(_))) && fields.next().is_none()
    }
    fn crosses_with_length(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Str => true,
            TyKind::Slice(of) => self.advice(of, At::Element).is_none(),
            TyKind::Adt(d, args) => d == self.lang.string || d == self.lang.vec && self.advice(args[0], At::Element).is_none(),
            _ => false,
        }
    }
    fn advice(&self, t: Ty, at: At) -> Option<String> {
        let name = |d: DefId| self.name(d);
        Some(match t.kind() {
            TyKind::Float(FloatTy::F16) if at != At::Element => "not every C compiler passes such a number, and those that do have two ways: pass it as `f32`, or the address of it".into(),
            TyKind::Error | TyKind::Never | TyKind::Param(..) | TyKind::Infer(_) | TyKind::Assoc { .. } | TyKind::Bool | TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) | TyKind::Simd(..) => return None,
            _ if matches!(at, At::Param | At::Answer) && self.p.kept(t).is_some() => return None,
            _ if let Some((d, _)) = self.p.kept(t) => format!("others only know `{0}` by name: a `foreign fn` of the library takes it as `mut x: {0}`, `x: view {0}` or `move x: {0}`, or returns it", name(d)),
            _ if at == At::Answer => return self.advice(t, At::Result),
            TyKind::View(t) | TyKind::MutRef(t) if at == At::Param => return self.advice(t, At::Element),
            TyKind::Slice(t) if at == At::Param => return self.advice(t, At::Element),
            TyKind::Array(t, _) if matches!(at, At::Field | At::Element) => return self.advice(t, at),
            TyKind::Array(..) if at == At::Param => "C passes an array as the address of its first element: take a slice, or `view` in front of the type".into(),
            TyKind::Array(..) if at == At::Given => "C passes an array as the address of its first element: give a `ptr<T>`".into(),
            TyKind::Array(..) => "C returns no arrays: take `ptr<T>` for the address of the first element".into(),
            TyKind::Char => "a `char` is `u32` in C; not every number is one, so convert with `char.from_u32`".into(),
            TyKind::Str if at == At::Given => "write `\"{text}\"` with the text inside: that has the zero at its end that C looks for".into(),
            TyKind::Adt(d, _) if at == At::Given && d == self.lang.string => "write `\"{text}\"` with the text inside: that has the zero at its end that C looks for".into(),
            TyKind::Str => "C cannot see where a `str` ends: `CStr` is a text with a zero behind it, and `[u8]` with its length beside it is for functions that take a length".into(),
            TyKind::Slice(_) => "C cannot see how long a slice is: write `ptr<T>`, and the length on its own".into(),
            TyKind::View(_) if self.is_address(t) => return None,
            TyKind::Adt(..) if at == At::Given && self.is_opaque(t) => return None,
            TyKind::View(_) | TyKind::MutRef(_) => "an address that C keeps or gives is a `ptr<T>`".into(),
            TyKind::Tuple([]) if at == At::Result => return None,
            TyKind::Tuple(_) => "C has no tuples: declare a `foreign struct`".into(),
            TyKind::Fn(_) | TyKind::Closure(..) => "C calls the address of a function: write `foreign fn(..)` for its type".into(),
            TyKind::Adt(d, args) if self.is_item(d, sym::OPTION) => {
                if args.iter().all(|t| self.is_address(*t)) {
                    return None;
                }
                "`None` is the null pointer, so only `ptr<T>?`, `CStr?`, `WStr?` and `foreign fn(..)?` have it; a number that may be missing is an `out` parameter or a number of its own in C".into()
            }
            TyKind::Adt(..) if self.is_address(t) => return None,
            TyKind::Adt(d, _) => match self.p.adts.get(&d).map(|a| (a.c, a.is_enum)) {
                Some((Some(CKind::Opaque), _)) => format!("only the name of `{0}` is known, so C hands out its address: `ptr<{0}>`", name(d)),
                Some((Some(_), _)) => return None,
                Some((_, true)) => format!("the compiler chooses how `{0}` lies in memory: declare it with `foreign enum {0}: i32 {{ .. }}`", name(d)),
                Some(_) if self.in_std(d) => format!("`{}` belongs to Dream: pass what it holds, as a slice, a `CStr` or a `ptr<T>`", name(d)),
                _ => format!("the compiler chooses the order of the fields of `{0}`: declare it with `foreign struct {0} {{ .. }}`", name(d)),
            },
            _ => "C has no such type".into(),
        })
    }
    pub(crate) fn said_only_in_a_header(&self, d: DefId, sig: &FnSig) -> Option<String> {
        if self.for_wasm || self.p.export(d).is_none() {
            return None;
        }
        let has_length = |t: Ty| matches!(t.kind(), TyKind::Slice(_) | TyKind::Str) || t.as_adt().is_some_and(|a| a.0 == self.lang.string || a.0 == self.lang.vec);
        let handle = sig.params.iter().map(|p| p.ty).chain([sig.ret]).find_map(|t| self.p.kept(t));
        match handle {
            Some((_, t)) => Some(format!("takes or makes a `{}`", self.p.ty_str(t))),
            None if !sig.fails.is_empty() => Some("tells its errors by a number".into()),
            None if has_length(sig.ret) || sig.params.iter().any(|p| has_length(p.ty)) => Some("takes or returns the length of a slice beside it".into()),
            None => None,
        }
    }
    pub fn check_given_to_c(&self, t: Ty, changed: bool, span: Span, diags: &mut Vec<Diag>) {
        match t.kind() {
            TyKind::Ptr(to) if changed => self.crosses(to, At::Element, span, diags),
            _ => self.crosses(t, At::Given, span, diags),
        };
    }
    fn crosses(&self, t: Ty, at: At, span: Span, diags: &mut Vec<Diag>) {
        if let Some(advice) = self.advice(t, at) {
            diags.push(Diag::error("E0718", span, format!("C has no type like `{}`", self.p.ty_str(t))).note(advice));
        }
    }

    fn not_any_bytes(&self, t: Ty, seen: &mut FxHashSet<DefId>) -> Option<Ty> {
        match t.kind() {
            TyKind::Bool => Some(t),
            TyKind::Array(x, _) => self.not_any_bytes(x, seen),
            TyKind::Adt(d, args) => {
                let a = self.p.adts.get(&d).filter(|a| a.c.is_some() && seen.insert(d))?;
                if a.invariant.is_some() {
                    return Some(t);
                }
                a.variants.iter().flat_map(|v| &v.fields).find_map(|f| self.not_any_bytes(f.ty.subst(args), seen))
            }
            _ => None,
        }
    }

    pub fn check_c_types(&self, found: &mut impl FnMut(DefId, &mut Vec<Diag>)) {
        let diags = &mut vec![];
        for (d, x) in self.p.adts.iter_from(self.old.adts).filter(|(_, x)| x.c.is_some()) {
            let fields = x.variants.iter().flat_map(|v| &v.fields);
            if matches!(x.c, Some(CKind::Struct | CKind::Packed | CKind::Union)) && fields.clone().count() == 0 {
                diags.push(Diag::error("E0718", def_span(self, *d), format!("`{}` has no fields, and C has no empty struct", self.name(*d))).note(format!("`type {}` declares a type of which only the name is known", self.name(*d))));
            }
            if x.c == Some(CKind::Number) {
                if let Some(f) = fields.clone().next().filter(|f| !matches!(f.ty.kind(), TyKind::Int(_) | TyKind::Error)) {
                    diags.push(Diag::error("E0718", f.span, format!("the values of an `enum` of C are integers, and `{}` is none", self.p.ty_str(f.ty))));
                }
            } else {
                for f in fields {
                    self.crosses(f.ty, At::Field, f.span, diags);
                    match self.not_any_bytes(f.ty, &mut FxHashSet::default()).filter(|_| x.c == Some(CKind::Union)).map(|t| t.kind()) {
                        Some(TyKind::Adt(t, _)) => diags.push(Diag::error("E0718", f.span, format!("the bytes of a union can be any number, and not every number keeps the `invariant` of `{}`", self.name(t))).note("declare the type without it, and check what is read")),
                        Some(_) => diags.push(Diag::error("E0718", f.span, "the bytes of a union can be any number, and a `bool` is only 0 or 1").note("write `u8` and compare it with 0")),
                        None => {}
                    }
                }
            }
            found(*d, diags);
        }
        for (d, x) in self.p.adts.iter_from(self.old.adts).filter(|(_, x)| x.kept) {
            let t = Ty::adt(*d, &[]);
            if !x.generics.params.is_empty() {
                diags.push(Diag::error("E0718", def_span(self, *d), format!("C has no type like `{}`, which has parameters", self.name(*d))).note("a `foreign type` for each type that others use can hold it in a field"));
            } else if self.lang.owned.is_some() && !crate::owned::is_owned(&self.p, t) {
                let d = Diag::error("E0240", def_span(self, *d), format!("`{}` lives on between calls, so it has to be `Owned`", self.name(*d)));
                diags.push(crate::owned::explain(&self.p, &[], t, self.lang.owned, d));
            }
            found(*d, diags);
        }
        for (d, s) in self.p.fns.iter_from(self.old.fns).filter(|(_, s)| s.c.is_some()) {
            self.check_c_signature(*d, s, diags);
            found(*d, diags);
        }
        self.check_declared_alike(found);
    }

    fn passed_to_c(&self, t: Ty) -> Passed {
        match t.kind() {
            TyKind::Never | TyKind::Tuple([]) => Passed::Nothing,
            TyKind::Bool => Passed::Whole(8),
            TyKind::Int(i) => Passed::Whole(i.bits()),
            TyKind::Float(f) => Passed::Fraction(8 * f.bytes()),
            TyKind::Ptr(_) | TyKind::Fn(_) | TyKind::Slice(_) | TyKind::View(_) => Passed::Whole(IntTy::Usize.bits()),
            _ if self.is_address(t) || self.is_opaque(t) || t.as_adt().is_some_and(|(d, _)| self.is_item(d, sym::OPTION)) => Passed::Whole(IntTy::Usize.bits()),
            TyKind::Adt(d, _) => match self.p.adts.get(&d) {
                Some(a) if a.c == Some(CKind::Number) => a.variants.iter().flat_map(|v| &v.fields).next().map_or(Passed::Unknown, |f| self.passed_to_c(f.ty)),
                _ => Passed::Unknown,
            },
            _ => Passed::Unknown,
        }
    }
    fn told_apart(&self, here: &FnSig, there: &FnSig) -> Option<String> {
        let (Some(by_address), Some(by_address_there)) = (here.place.as_ref().map(|p| p.1), there.place.as_ref().map(|p| p.1)) else { return None };
        let count = |n: usize| if n == 1 { "1 argument".to_string() } else { format!("{n} arguments") };
        if here.params.len() != there.params.len() {
            return Some(format!("takes {} here and {} there", count(here.params.len()), count(there.params.len())));
        }
        let passed = |i: usize, p: &Param, addresses: u64| if p.mode == Mode::Mut || i < 64 && addresses >> i & 1 != 0 { Passed::Whole(IntTy::Usize.bits()) } else { self.passed_to_c(p.ty) };
        for (i, (a, b)) in here.params.iter().zip(&there.params).enumerate() {
            if passed(i, a, by_address).differs(passed(i, b, by_address_there)) {
                return Some(format!("takes `{}` as `{}` here and as `{}` there", a.name, self.p.ty_str(a.ty), self.p.ty_str(b.ty)));
            }
        }
        self.passed_to_c(here.ret).differs(self.passed_to_c(there.ret)).then(|| format!("returns `{}` here and `{}` there", self.p.ty_str(here.ret), self.p.ty_str(there.ret)))
    }
    fn check_declared_alike(&self, found: &mut impl FnMut(DefId, &mut Vec<Diag>)) {
        let symbol = |s: &FnSig| s.place.as_ref().filter(|_| s.c == Some(CFn::Imported)).map(|p| p.0);
        let ours: FxHashSet<Symbol> = self.p.fns.iter_from(self.old.fns).filter_map(|(_, s)| symbol(s)).collect();
        if ours.is_empty() {
            return;
        }
        let mut all: FxHashMap<Symbol, Vec<DefId>> = FxHashMap::default();
        for (d, s) in self.p.of_c() {
            if let Some(name) = symbol(s).filter(|n| ours.contains(n) && !has_many_shapes(n.as_str())) {
                all.entry(name).or_default().push(d);
            }
        }
        for (d, s) in self.p.fns.iter_from(self.old.fns) {
            let alike = symbol(s).and_then(|name| all.get(&name)).map_or(&[][..], |a| &a[..]);
            let Some(other) = alike.iter().copied().take_while(|o| o != d).find(|o| self.p.module_of(*o) != self.p.module_of(*d)) else { continue };
            let Some(apart) = self.told_apart(s, self.p.sig(other)) else { continue };
            let told = Diag::warning("W0718", def_span(self, *d), format!("`{}` {apart}, and C has one function of this name", self.name(*d)));
            let told = told.label(def_span(self, other), "declared here as well").note("one of the two is wrong, and nobody else will say so: a call passes what its declaration says; the header of the library knows which");
            found(*d, &mut vec![told]);
        }
    }

    pub fn check_c_signature(&self, d: DefId, s: &FnSig, diags: &mut Vec<Diag>) {
        let Some(c) = s.c else { return };
        if self.src[d].thunk.is_some() {
            return;
        }
        let ItemKind::Fn(f) = self.item(d).kind else { return };
        let a = self.ast(d);
        let (span, name) = (def_span(self, d), self.name(d));
        let leaves = self.for_wasm || self.p.export(d).is_some();
        if let CFn::Own { .. } = c {
            if self.p.shown_place(d).is_some() {
                self.crosses(s.ret, At::Result, span, diags);
            }
            return;
        }
        for (i, p) in s.params.iter().enumerate() {
            if p.name.as_str() == "..." {
                continue;
            }
            let ty = a.params[f.params].get(i).map(|p| p.ty).filter(|t| t.is_some());
            let (span, is_view) = ty.map_or((span, false), |t| (a.tys[t].span, matches!(a.tys[t].kind, Written::View(_))));
            match (p.ty.kind(), c) {
                (TyKind::Slice(_) | TyKind::Str, _) if leaves && self.crosses_with_length(p.ty) => {}
                (_, CFn::Called { .. }) if leaves && self.p.kept(p.ty).is_some() => {}
                (_, CFn::Called { .. }) if self.p.kept(p.ty).is_some() => self.crosses(p.ty, At::Element, span, diags),
                (TyKind::Fn(_), CFn::Imported) => {}
                (TyKind::Slice(_) | TyKind::Str, CFn::Called { .. }) => self.crosses(p.ty, At::Result, span, diags),
                (_, CFn::Called { .. }) if p.mode == Mode::Mut || is_view => {}
                (_, CFn::Imported) if self.is_opaque(p.ty) => {}
                _ if p.mode == Mode::Mut || is_view => self.crosses(p.ty, if matches!(p.ty.kind(), TyKind::Slice(_)) { At::Param } else { At::Element }, span, diags),
                _ => self.crosses(p.ty, At::Param, span, diags),
            }
        }
        let ret = if f.ret.is_some() { a.tys[f.ret].span } else { span };
        match s.ret.kind() {
            TyKind::Tuple(all) if c == CFn::Imported => all.iter().for_each(|t| self.crosses(*t, At::Result, ret, diags)),
            _ if leaves && c != CFn::Imported && self.crosses_with_length(s.ret) => {
                let is_made = matches!(s.ret.kind(), TyKind::Adt(..));
                if is_made && !self.for_wasm && !s.params.iter().any(|p| p.mode == Mode::Mut && self.p.kept(p.ty).is_some()) {
                    let (made, view) = (self.p.ty_str(s.ret), if s.ret == Ty::adt(self.lang.string, &[]) { "str" } else { "[T]" });
                    let d = Diag::error("E0722", ret, format!("`{name}` hands out a `{made}`, and nobody keeps it after the call"));
                    diags.push(d.note(format!("a `foreign type` of the library can: take `mut x: Name` and return what it holds as `{view}`, or a `{made}`, which it then keeps until the next one; or fill `mut into: [u8]` and return the length")));
                }
            }
            _ => self.crosses(s.ret, if leaves && c != CFn::Imported { At::Answer } else { At::Result }, ret, diags),
        }
        let CFn::Called { .. } = c else { return };
        let owners: Vec<&Param> = s.params.iter().filter(|p| p.mode != Mode::Read && self.p.kept(p.ty).is_some()).collect();
        if let [_, .., last] = &owners[..] {
            diags.push(two_owners(span, &name.to_string(), self.p.ty_str(last.ty)));
        } else if let (Some((_, made)), [_, ..]) = (self.p.kept(s.ret), &owners[..]) {
            diags.push(two_owners(span, &name.to_string(), self.p.ty_str(made)));
        }
        if !self.for_wasm && let Some(at) = s.params.iter().position(|p| p.mode == Mode::Move && self.p.kept(p.ty).is_none()) {
            diags.push(Diag::error("E0722", span, format!("`{name}` takes `{}` with `move`, but C gives nothing away", s.params[at].name)).note("only what a `foreign type` of the library names can be given back"));
        }
        if let CFn::Called { moment: Moment::Loaded | Moment::Unloaded, .. } = c
            && (!s.params.is_empty() || s.ret != Ty::UNIT)
        {
            diags.push(Diag::error("E0722", span, format!("`{name}` is called when the library is loaded or unloaded: nobody passes it anything or takes a result")));
        }
        let is_method = matches!(self.p.defs[self.p.defs[d].parent].kind, DefKind::Impl | DefKind::Trait | DefKind::Service);
        if is_method || s.has_self {
            diags.push(Diag::error("E0722", span, format!("`{name}` is a method, and C calls functions by one name")).note("write a `foreign fn` outside of the `impl` that calls it"));
        } else if s.flavor != FnFlavor::Normal || s.generator.is_some() {
            diags.push(Diag::error("E0722", span, format!("C calls `{name}` while the program runs, so it is an ordinary function")));
        }
        let own = |t: &Ty| t.as_adt().is_some_and(|(d, _)| self.p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Number)));
        if !self.for_wasm && s.fails.len() > 1 && let Some(e) = s.fails.iter().find(|t| own(t)) {
            let other = s.fails.iter().find(|t| *t != e).unwrap_or(e);
            let d = Diag::error("E0722", span, format!("`{name}` tells its errors by one number, and the numbers of `{}` can mean another error of `{}`", self.p.ty_str(*e), self.p.ty_str(*other)));
            diags.push(d.note("a `foreign enum` keeps the numbers it was given: fail with it alone, or with enums that have no numbers of their own"));
        }
        if let Some(e) = s.fails.first().filter(|_| !leaves) {
            let d = Diag::error("E0722", span, format!("`{name}` is called from C, which knows no errors, and it can fail with `{}`", self.p.ty_str(*e)));
            diags.push(d.note("`catch` the error inside and return what C understands, such as -1"));
        }
        for n in &s.needs {
            if let TyKind::Service(service, _) = n.kind()
                && self.p.services[&service].root_handler.is_none()
            {
                diags.push(Diag::error("E0722", span, format!("`{name}` is called from C, which cannot hand it `{}`", self.p.ty_str(*n))).note("`provide` a handler for it inside"));
            }
        }
    }
}
