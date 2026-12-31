use dream_base::{FxHashMap, FxHashSet, SourceMap, Symbol, sym};
use dream_obj::{Os, Target};
use dream_thir::{CFn, CKind, DefId, FloatTy, IntTy, Mode, Program, Ty, TyKind};
use std::fmt::Write;
use std::path::{Path, PathBuf};

const NOT_FOR_NAMES: &str = "alignas alignof and and_eq asm auto bitand bitor bool break case catch char class compl concept const consteval constexpr constinit const_cast continue co_await co_return co_yield decltype default delete do double dynamic_cast else enum explicit export extern false float for friend goto if inline int long mutable namespace new noexcept not not_eq nullptr operator or or_eq private protected public register reinterpret_cast requires restrict return short signed sizeof static static_assert static_cast struct switch template this thread_local throw true try typedef typeid typename union unsigned using virtual void volatile wchar_t while xor xor_eq NULL";

pub fn path(output: &Path) -> PathBuf {
    let stem = output.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    output.with_file_name(format!("{}.h", stem.strip_prefix("lib").filter(|s| !s.is_empty()).unwrap_or(&stem)))
}

pub fn question(output: &Path) -> String {
    let name = path(output).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let name: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    format!("{}{name}_ready", if name.starts_with(|c: char| c.is_ascii_digit()) { "_" } else { "" })
}

struct Header<'a> {
    p: &'a Program,
    names: FxHashMap<DefId, String>,
    taken: FxHashSet<String>,
    order: Vec<DefId>,
    seen: FxHashSet<DefId>,
}

fn named(name: &str) -> String {
    if NOT_FOR_NAMES.split(' ').any(|w| w == name) { format!("{name}_") } else { name.to_owned() }
}

fn integer(t: IntTy) -> &'static str {
    match t {
        IntTy::I8 => "int8_t",
        IntTy::I16 => "int16_t",
        IntTy::I32 => "int32_t",
        IntTy::I64 => "int64_t",
        IntTy::Isize => "ptrdiff_t",
        IntTy::U8 => "uint8_t",
        IntTy::U16 => "uint16_t",
        IntTy::U32 => "uint32_t",
        IntTy::U64 => "uint64_t",
        IntTy::Usize => "size_t",
    }
}

fn joined(base: &str, inner: &str) -> String {
    if inner.is_empty() { base.to_owned() } else { format!("{base} {inner}") }
}

impl Header<'_> {
    fn is(&self, d: DefId, what: dream_base::Symbol) -> bool {
        self.p.lang.items.get(&what) == Some(&d)
    }
    fn fields(&self, d: DefId) -> Vec<(dream_base::Symbol, Ty)> {
        self.p.adts[&d].variants.first().map_or(vec![], |v| v.fields.iter().map(|f| (f.name, f.ty)).collect())
    }
    fn meet(&mut self, t: Ty) {
        match t.kind() {
            TyKind::Slice(t) | TyKind::Ptr(t) | TyKind::View(t) | TyKind::MutRef(t) | TyKind::Array(t, _) | TyKind::Simd(t, _) => self.meet(t),
            TyKind::Tuple(ts) => ts.iter().for_each(|t| self.meet(*t)),
            TyKind::Adt(d, args) => {
                args.iter().for_each(|t| self.meet(*t));
                if self.p.adts[&d].c.is_none() && !self.p.adts[&d].kept || !self.seen.insert(d) {
                    return;
                }
                let name = named(self.p.defs[d].name.as_str());
                let name = if self.taken.contains(&name) { self.p.path(d).replace('.', "_") } else { name };
                self.taken.insert(name.clone());
                self.names.insert(d, name);
                let fields = if self.p.adts[&d].kept { vec![] } else { self.fields(d) };
                fields.iter().for_each(|(_, t)| self.meet(*t));
                self.order.push(d);
            }
            _ => {}
        }
    }
    fn after_what_it_holds(&self) -> Vec<DefId> {
        fn visit(h: &Header, d: DefId, done: &mut Vec<DefId>, open: &mut FxHashSet<DefId>) {
            if !open.insert(d) {
                return;
            }
            for (_, t) in if h.p.adts[&d].kept { vec![] } else { h.fields(d) } {
                let mut t = t;
                while let TyKind::Array(of, _) = t.kind() {
                    t = of;
                }
                if let TyKind::Adt(inner, _) = t.kind()
                    && h.names.contains_key(&inner)
                {
                    visit(h, inner, done, open);
                }
            }
            done.push(d);
        }
        let (mut done, mut open) = (vec![], FxHashSet::default());
        self.order.iter().for_each(|d| visit(self, *d, &mut done, &mut open));
        done
    }
    fn pointer(&self, to: Ty, inner: &str, constant: bool) -> String {
        let inner = if matches!(to.kind(), TyKind::Array(..)) { format!("(*{inner})") } else { format!("*{inner}") };
        let text = self.declared(to, &inner);
        if constant { format!("const {text}") } else { text }
    }
    fn declared(&self, t: Ty, inner: &str) -> String {
        match t.kind() {
            TyKind::Bool => joined("bool", inner),
            TyKind::Int(i) => joined(integer(i), inner),
            TyKind::Float(FloatTy::F16) => joined("_Float16", inner),
            TyKind::Float(FloatTy::F32) => joined("float", inner),
            TyKind::Float(FloatTy::F64) => joined("double", inner),
            TyKind::Ptr(t) | TyKind::MutRef(t) => self.pointer(t, inner, false),
            TyKind::View(t) => self.pointer(t, inner, true),
            TyKind::Array(t, n) => self.declared(t, &format!("{inner}[{}]", n.as_const().unwrap_or(1))),
            TyKind::Simd(t, n) => {
                let bytes = n.as_const().unwrap_or(1) * dream_lower::scalar_size(t) as i128;
                joined(&format!("{} __attribute__((vector_size({bytes})))", self.declared(t, "")), inner)
            }
            TyKind::Adt(d, args) if self.is(d, sym::OPTION) => self.declared(args[0], inner),
            TyKind::Adt(d, _) if self.is(d, sym::CSTR) => joined("const char", &format!("*{inner}")),
            TyKind::Adt(d, _) if self.is(d, sym::WSTR) => joined("const uint16_t", &format!("*{inner}")),
            TyKind::Adt(d, args) if self.is(d, sym::C_FUNCTION) => {
                let TyKind::Tuple(params) = args[0].kind() else { return joined("void", inner) };
                let params = params.iter().map(|t| self.declared(*t, "")).collect::<Vec<_>>();
                self.declared(args[1], &format!("(*{inner})({})", if params.is_empty() { "void".into() } else { params.join(", ") }))
            }
            TyKind::Adt(d, _) if let Some(name) = self.names.get(&d) => joined(name, inner),
            _ if self.is_listed(t) => self.first_of(t, inner, true),
            _ => joined("void", inner),
        }
    }
    fn unit(&self, t: Ty) -> Option<Ty> {
        match t.kind() {
            TyKind::Str => None,
            TyKind::Adt(d, _) if self.is(d, sym::STRING) => None,
            TyKind::Adt(d, args) if self.is(d, sym::VEC) => Some(args[0]),
            TyKind::Slice(of) => Some(of),
            _ => None,
        }
    }
    fn is_listed(&self, t: Ty) -> bool {
        self.unit(t).is_some() || t == Ty::STR || matches!(t.kind(), TyKind::Adt(d, _) if self.is(d, sym::STRING))
    }
    fn first_of(&self, t: Ty, inner: &str, constant: bool) -> String {
        match self.unit(t) {
            Some(of) => self.pointer(of, inner, constant),
            None => joined("const char", &format!("*{inner}")),
        }
    }
    fn errors(&self, out: &mut String) {
        for c in dream_lower::codes::of_errors(self.p) {
            let name = named(&c.ty.as_adt().map_or_else(|| self.p.ty_str(c.ty), |a| self.p.defs[a.0].name.to_string()));
            match c.how {
                dream_lower::codes::How::Numbered { first, variants: 0 } => _ = writeln!(out, "#define {name} {first}"),
                dream_lower::codes::How::Numbered { first, .. } => {
                    for (i, v) in self.p.adts[&c.ty.as_adt().unwrap().0].variants.iter().enumerate() {
                        _ = writeln!(out, "#define {name}_{} {}", v.name, first + i as i64);
                    }
                }
                dream_lower::codes::How::Own => {}
            }
        }
    }
    fn word(&self, d: DefId) -> &'static str {
        if self.p.adts[&d].c == Some(CKind::Union) { "union" } else { "struct" }
    }
    fn definition(&self, d: DefId, out: &mut String) {
        let (adt, name) = (&self.p.adts[&d], &self.names[&d]);
        let packed = adt.c == Some(CKind::Packed);
        let mut how = vec![];
        if packed {
            how.push("packed".to_owned());
        }
        if adt.align > 1 {
            how.push(format!("aligned({})", adt.align));
        }
        let how = if how.is_empty() { String::new() } else { format!(" __attribute__(({}))", how.join(", ")) };
        _ = writeln!(out, "{}{how} {name} {{", self.word(d));
        let fields = self.fields(d);
        if adt.bits.is_none() {
            for (f, t) in &fields {
                _ = writeln!(out, "    {};", self.declared(*t, &named(f.as_str())));
            }
        }
        for (f, bits) in adt.fields_of_c() {
            let Some((ty, width)) = bits else {
                if let Some((_, t)) = fields.iter().find(|x| x.0.as_str() == f) {
                    _ = writeln!(out, "    {};", self.declared(*t, &named(f)));
                }
                continue;
            };
            let ty = ty.strip_prefix('u').map_or_else(|| ty.replace('i', "int"), |n| format!("uint{n}"));
            _ = writeln!(out, "    {}{}: {width};", if ty == "bool" { ty } else { ty + "_t" }, if f == "_" { " ".into() } else { format!(" {} ", named(f)) });
        }
        out.push_str("};\n\n");
    }
}

pub fn write(p: &Program, sources: &SourceMap, target: Target, file: &Path, question: &str) -> String {
    let exports: Vec<_> = p.of_c().filter(|(d, _)| !p.is_std(*d)).filter_map(|(d, _)| Some((d, Symbol::intern(p.export(d)?.as_str().trim_end_matches(dream_obj::MAY_BE_MISSING))))).collect();
    let places: Vec<_> = p.of_c().filter_map(|(d, _)| {
        let symbol = p.shown_place(d)?;
        if let TyKind::Ptr(ty) = p.sig(d).ret.kind() { Some((symbol, ty)) } else { None }
    }).collect();
    let mut h = Header { p, names: FxHashMap::default(), taken: exports.iter().map(|e| e.1).chain(places.iter().map(|e| e.0)).map(|s| s.as_str().to_owned()).chain([question.to_owned()]).collect(), order: vec![], seen: FxHashSet::default() };
    for (d, _) in &exports {
        let sig = p.sig(*d);
        sig.params.iter().for_each(|x| h.meet(x.ty));
        h.meet(sig.ret);
        sig.fails.iter().for_each(|t| h.meet(*t));
    }
    places.iter().for_each(|(_, ty)| h.meet(*ty));
    let guard: String = file.file_name().map(|n| n.to_string_lossy().to_uppercase()).unwrap_or_default().chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    let guard = format!("DREAM_{guard}");
    let mut out = format!("#ifndef {guard}\n#define {guard}\n\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n");
    let kind = |d: &DefId| p.adts[d].c;
    let numbers: Vec<DefId> = h.order.iter().copied().filter(|d| kind(d) == Some(CKind::Number)).collect();
    for d in &numbers {
        let name = &h.names[d];
        let code = h.fields(*d)[0].1;
        _ = writeln!(out, "typedef {} {name};", h.declared(code, ""));
        let members = p.impls.iter().filter(|(_, i)| matches!(i.of, dream_thir::ImplOf::Inherent) && matches!(i.ty.kind(), TyKind::Adt(a, _) if a == *d)).flat_map(|(i, _)| p.defs.ids().filter(|m| p.defs[*m].parent == *i && p.consts.contains_key(m)));
        let mut members: Vec<DefId> = members.collect();
        members.sort();
        for (m, value) in members.iter().zip(dream_lower::numbers(p, sources, target, &members)) {
            let Some(value) = value else { continue };
            _ = writeln!(out, "#define {name}_{} (({name}){value})", p.defs[*m].name);
        }
        out.push('\n');
    }
    let before = out.len();
    h.errors(&mut out);
    if out.len() > before {
        out.push('\n');
    }
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n");
    let records: Vec<DefId> = h.order.iter().copied().filter(|d| kind(d) != Some(CKind::Number)).collect();
    for d in &records {
        _ = writeln!(out, "typedef {} {1} {1};", h.word(*d), h.names[d]);
    }
    if !records.is_empty() {
        out.push('\n');
    }
    for d in h.after_what_it_holds() {
        if matches!(kind(&d), Some(CKind::Struct | CKind::Packed | CKind::Union)) {
            h.definition(d, &mut out);
        }
    }
    let how = if target.os == Os::Windows && !target.into_host { "__declspec(dllimport) " } else { "" };
    for (name, ty) in &places {
        _ = writeln!(out, "extern {how}{};", h.declared(*ty, name.as_str()));
    }
    for (d, name) in &exports {
        let sig = p.sig(*d);
        let by_address = if let Some(CFn::Called { by_address, .. }) = sig.c { by_address } else { 0 };
        let params = sig.params.iter().enumerate().map(|(i, x)| {
            let name = named(x.name.as_str());
            match x.ty.kind() {
                _ if let Some((_, t)) = p.kept(x.ty) => h.pointer(t, &name, x.mode == Mode::Read),
                _ if h.is_listed(x.ty) => format!("{}, size_t {name}_len", h.first_of(x.ty, &name, x.mode != Mode::Mut)),
                TyKind::View(_) => h.declared(x.ty, &name),
                _ if x.mode == Mode::Mut => h.pointer(x.ty, &name, false),
                _ if i < 64 && by_address >> i & 1 != 0 => h.pointer(x.ty, &name, true),
                _ => h.declared(x.ty, &name),
            }
        });
        let mut params = params.collect::<Vec<_>>();
        let ret = if matches!(sig.ret.kind(), TyKind::Never) { Ty::UNIT } else { sig.ret };
        let answer = |inner: &str| match p.kept(ret) {
            Some((_, t)) => h.pointer(t, inner, false),
            None if h.is_listed(ret) => h.first_of(ret, inner, true),
            None => h.declared(ret, inner),
        };
        let tells = !sig.fails.is_empty();
        if tells && ret != Ty::UNIT {
            params.push(answer("*result"));
        }
        if h.is_listed(ret) {
            params.push("size_t *result_len".into());
        }
        let params = if params.is_empty() { "void".into() } else { params.join(", ") };
        let whole = format!("{name}({params})");
        _ = writeln!(out, "{};", if tells { format!("int32_t {whole}") } else { answer(&whole) });
    }
    _ = write!(out, "\n/* False when the system has no room for the first call of this thread, which would end the program; true from then on until the thread ends. */\nbool {question}(void);\n");
    out.push_str("\n#ifdef __cplusplus\n}\n#endif\n\n#endif\n");
    out
}
