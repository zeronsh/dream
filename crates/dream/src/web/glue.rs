use dream_base::Symbol;
use dream_obj::Os;
use dream_thir::{Body, CFn, CKind, Callee, DefId, ExprId, ExprKind, FloatTy, FnTy, IntTy, Intrinsic, Mode, Program, Ty, TyKind};
use std::collections::BTreeMap;
use std::fmt::Write;

pub use dream_parse::OF_THE_PAGE as OWN_MODULE;
const NOT_FOR_NAMES: &str = "arguments await break case catch class const continue debugger default delete do else enum eval export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield d done memory";

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Nothing,
    Truth,
    Number,
    Whole { bits: u32, signed: bool },
    Text,
    List(&'static str),
    Address,
}

#[derive(Clone, Copy)]
enum Given {
    Value(Kind),
    Listed(Kind),
    Callback { of: &'static FnTy, user: usize },
    User(usize),
}

struct Import {
    module: String,
    symbol: String,
    name: String,
    given: Vec<(String, Given)>,
    answers: Kind,
    waits: bool,
    throws: bool,
}

struct Export {
    symbol: String,
    given: Vec<(String, Kind, bool)>,
    answers: Kind,
    fails: bool,
    whole: Option<Symbol>,
}

#[derive(Default)]
pub struct Glue {
    imports: Vec<Import>,
    exports: Vec<Export>,
}

fn list_of(t: Ty) -> &'static str {
    match t.kind() {
        TyKind::Int(IntTy::I8) => "Int8Array",
        TyKind::Int(IntTy::U16) => "Uint16Array",
        TyKind::Int(IntTy::I16) => "Int16Array",
        TyKind::Int(IntTy::U32 | IntTy::Usize) => "Uint32Array",
        TyKind::Int(IntTy::I32 | IntTy::Isize) => "Int32Array",
        TyKind::Int(IntTy::U64) => "BigUint64Array",
        TyKind::Int(IntTy::I64) => "BigInt64Array",
        TyKind::Float(FloatTy::F32) => "Float32Array",
        TyKind::Float(FloatTy::F64) => "Float64Array",
        _ => "Uint8Array",
    }
}

fn is_for_a_page(p: &Program, d: DefId) -> bool {
    p.system_of_export(d).map_or(!p.is_std(d), |system| system.as_str() == Os::Web.name())
}

fn is_plain_number(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_))
}

fn whole_struct(p: &Program, t: Ty) -> Option<Symbol> {
    let TyKind::Adt(d, _) = t.kind() else { return None };
    matches!(p.adts[&d].c, Some(CKind::Struct | CKind::Packed | CKind::Union)).then(|| p.defs[d].name)
}

fn kind_of(p: &Program, t: Ty) -> Kind {
    match t.kind() {
        TyKind::Tuple([]) | TyKind::Never => Kind::Nothing,
        TyKind::Bool => Kind::Truth,
        TyKind::Float(_) => Kind::Number,
        TyKind::Int(i) => match i {
            IntTy::Usize => Kind::Whole { bits: 32, signed: false },
            IntTy::Isize => Kind::Whole { bits: 32, signed: true },
            _ => Kind::Whole { bits: i.bits(), signed: i.signed() },
        },
        TyKind::Str => Kind::Text,
        TyKind::Slice(of) => Kind::List(list_of(of)),
        TyKind::Adt(d, _) if p.adts[&d].c == Some(CKind::Number) => kind_of(p, p.adts[&d].variants[0].fields[0].ty),
        TyKind::Adt(d, args) if p.lang.items.get(&dream_base::sym::VEC) == Some(&d) => Kind::List(list_of(args[0])),
        TyKind::Adt(d, _) if p.lang.items.get(&dream_base::sym::STRING) == Some(&d) => Kind::Text,
        _ => Kind::Address,
    }
}

impl Kind {
    fn in_types(self) -> &'static str {
        match self {
            Kind::Nothing => "void",
            Kind::Truth => "boolean",
            Kind::Whole { bits: 64, .. } => "bigint",
            Kind::Number | Kind::Whole { .. } | Kind::Address => "number",
            Kind::Text => "string",
            Kind::List(name) => name,
        }
    }
    fn from_dream(self, value: &str) -> String {
        match self {
            Kind::Truth => format!("{value} !== 0"),
            Kind::Whole { bits: 64, signed: false } => format!("BigInt.asUintN(64, {value})"),
            Kind::Whole { bits: 32, signed: false } | Kind::Address => format!("{value} >>> 0"),
            _ => value.to_owned(),
        }
    }
}

fn inner(b: &Body, e: ExprId, wanted: Intrinsic) -> Option<ExprId> {
    match b.exprs[e].kind {
        ExprKind::Intrinsic { op, args, .. } if op == wanted => b.expr_lists[args].first().copied(),
        _ => None,
    }
}

fn named(name: &str) -> String {
    if NOT_FOR_NAMES.split(' ').any(|w| w == name) { format!("{name}_") } else { name.to_owned() }
}

impl Import {
    fn of(p: &Program, d: DefId, is_asked: impl Fn(&str, &str) -> bool) -> Result<Option<Import>, String> {
        let sig = p.sig(d);
        let Some(b) = p.body(d) else { return Ok(None) };
        let call = b.exprs.iter().find_map(|x| match x.kind {
            ExprKind::Intrinsic { op: op @ (Intrinsic::Foreign | Intrinsic::ForeignWaits | Intrinsic::ForeignVariadic), args, .. } => Some((op, &b.expr_lists[args], x.ty)),
            _ => None,
        });
        let Some((op, args, answer)) = call else { return Ok(None) };
        let (ExprKind::Str(symbol), ExprKind::Tuple(given)) = (b.exprs[args[0]].kind, b.exprs[args[1]].kind) else { return Ok(None) };
        let Some((name, module)) = symbol.as_str().split_once('@') else { return Ok(None) };
        let place_of = (module.trim_end_matches('?'), symbol.as_str().rsplit_once('@').map_or("", |s| s.0));
        if module == OWN_MODULE || !is_asked(place_of.0, place_of.1) {
            return Ok(None);
        }
        let refuse = |why: &str| Err(format!("`{name}` of `foreign \"{module}\"` {why}"));
        if op == Intrinsic::ForeignVariadic {
            return refuse("takes `...`, which a page does not have: give it a slice");
        }
        let waits = op == Intrinsic::ForeignWaits;
        let local = |e: ExprId| if let ExprKind::Local(l) = b.exprs[e].kind { Some(l) } else { None };
        let place = |e: ExprId| local(e).and_then(|l| b.params.iter().position(|q| *q == l));
        let mut all = vec![];
        let mut callbacks: Vec<(usize, usize)> = vec![];
        let given = &b.expr_lists[given];
        for (at, e) in given.iter().enumerate() {
            let (found, how) = if let Some(bytes) = inner(b, *e, Intrinsic::SlicePtr) {
                let text = inner(b, bytes, Intrinsic::StrBytes);
                let from = place(text.unwrap_or(bytes));
                let is_changed = from.is_some_and(|i| sig.params[i].mode == Mode::Mut);
                if waits && is_changed {
                    return refuse("fills a slice after it returned, when the memory may belong to something else: let it return the length and read what it has with a second function");
                }
                (from, Given::Listed(kind_of(p, b.exprs[text.unwrap_or(bytes)].ty)))
            } else if let Some(f) = inner(b, *e, Intrinsic::ForeignClosure) {
                let from = place(f);
                callbacks.extend(from.map(|i| (i, at)));
                let TyKind::Fn(of) = from.map_or(Ty::ERROR, |i| sig.params[i].ty).kind() else { return refuse("takes a callback of a type that a page cannot call") };
                (from, Given::Callback { of, user: usize::MAX })
            } else {
                let address = inner(b, *e, Intrinsic::AddrOf).or(inner(b, *e, Intrinsic::AddrOfMut));
                let from = place(address.unwrap_or(*e));
                match address.and(from).filter(|i| matches!(sig.params[*i].ty.kind(), TyKind::Fn(_) | TyKind::Param(..))) {
                    Some(i) => (None, Given::User(i)),
                    None => (from, Given::Value(kind_of(p, b.exprs[*e].ty))),
                }
            };
            let name = found.map_or_else(|| format!("a{at}"), |i| named(sig.params[i].name.as_str()));
            all.push((name, how));
        }
        let users: Vec<(usize, usize)> = all.iter().enumerate().filter_map(|(at, g)| if let Given::User(i) = g.1 { Some((i, at)) } else { None }).collect();
        for (i, at) in callbacks {
            if let (Some((_, user)), Given::Callback { of, .. }) = (users.iter().find(|u| u.0 == i), all[at].1) {
                all[at].1 = Given::Callback { of, user: *user };
            }
        }
        if let Some(name) = whole_struct(p, answer) {
            return refuse(&format!("returns a whole `{name}`, which JavaScript has no value for: let it fill `mut into: [f64]` or return its numbers one by one"));
        }
        let has_thrown = p.lang.get("c.has_thrown");
        let throws = b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if Some(def) == has_thrown));
        let answers = kind_of(p, answer);
        if matches!(answers, Kind::Text | Kind::List(_)) {
            return refuse("returns a value that has no room in a result: let it return the length, and copy with a second function that takes `mut into: [u8]`");
        }
        Ok(Some(Import { module: place_of.0.to_owned(), symbol: place_of.1.to_owned(), name: name.to_owned(), given: all, answers, waits, throws }))
    }

    fn takes(&self) -> Vec<String> {
        let mut out = if self.waits { vec!["ticket".to_owned()] } else { vec![] };
        for (at, (name, given)) in self.given.iter().enumerate() {
            match given {
                Given::Listed(_) => out.extend([format!("{name}$"), format!("{name}$n")]),
                Given::User(_) => out.push(format!("user{at}")),
                _ => out.push(name.clone()),
            }
        }
        out
    }
    fn gives(&self) -> Vec<String> {
        let one = |(name, given): &(String, Given)| {
            Some(match given {
                Given::Value(k) => k.from_dream(name),
                Given::Listed(Kind::Text) => format!("d.text({name}$, {name}$n)"),
                Given::Listed(k) => {
                    let view = format!("d.list({}, {name}$, {name}$n)", k.in_types());
                    if self.waits { format!("{view}.slice()") } else { view }
                }
                Given::Callback { of, user } => {
                    let names: Vec<String> = (0..of.params.len()).map(|i| format!("x{i}")).collect();
                    let mut passed = names.clone();
                    let before = self.given.iter().take(*user).filter(|g| !matches!(g.1, Given::User(_))).count();
                    passed.insert(before.min(passed.len()), format!("user{user}"));
                    passed.insert(0, name.clone());
                    format!("({}) => d.back_in({})", names.join(", "), passed.join(", "))
                }
                Given::User(_) => return None,
            })
        };
        self.given.iter().filter_map(one).collect()
    }
    fn write(&self, page: &str, out: &mut String) {
        let call = format!("{page}.{}({})", self.name, self.gives().join(", "));
        let body = match (self.waits, self.throws) {
            (true, _) => format!("d.later(ticket, {}, () => {call})", self.throws),
            (false, true) => format!("d.tried(() => {call})"),
            (false, false) if self.answers == Kind::Nothing => format!("{{ {call}\n      d.still() }}"),
            (false, false) => format!("d.still({call})"),
        };
        _ = writeln!(out, "    {:?}: ({}) => {body},", self.symbol, self.takes().join(", "));
    }
    fn type_line(&self) -> String {
        let one = |(name, given): &(String, Given)| {
            let t = match given {
                Given::Value(k) | Given::Listed(k) => k.in_types().to_owned(),
                Given::Callback { of, .. } => {
                    let params: Vec<String> = of.params.iter().enumerate().map(|(i, _)| format!("x{i}: number")).collect();
                    format!("({}) => number", params.join(", "))
                }
                Given::User(_) => return None,
            };
            Some(format!("{name}: {t}"))
        };
        let params: Vec<String> = self.given.iter().filter_map(one).collect();
        let answer = self.answers.in_types();
        let answer = if self.waits { format!("{answer} | Promise<{answer}>") } else { answer.to_owned() };
        format!("  {}({}): {answer}", self.name, params.join(", "))
    }
}

impl Export {
    fn of(p: &Program, d: DefId, symbol: Symbol) -> Export {
        let sig = p.sig(d);
        let given = sig.params.iter().map(|x| {
            let kind = if matches!(x.ty.kind(), TyKind::View(_)) || x.mode == Mode::Mut && is_plain_number(x.ty) { Kind::Address } else { kind_of(p, x.ty) };
            (named(x.name.as_str()), kind, x.mode == Mode::Mut)
        });
        Export { symbol: symbol.as_str().to_owned(), given: given.collect(), answers: kind_of(p, sig.ret), fails: !sig.fails.is_empty(), whole: whole_struct(p, sig.ret) }
    }
    fn is_plain(&self) -> bool {
        let lies_in_memory = |k: Kind| matches!(k, Kind::Text | Kind::List(_));
        !self.fails && !lies_in_memory(self.answers) && !self.given.iter().any(|g| lies_in_memory(g.1))
    }
    fn write_plain(&self, params: &str, call: &str, out: &mut String) {
        let answer = if self.answers == Kind::Nothing { call.to_owned() } else { format!("return {}", self.answers.from_dream(call)) };
        _ = writeln!(out, "  app[{:?}] = ({params}) => {{\n    d.still()\n    try {{\n      {answer}\n    }} catch (problem) {{\n      throw d.breaks(problem)\n    }}\n  }}", self.symbol);
    }
    fn write(&self, at: usize, out: &mut String) {
        if let Some(name) = self.whole {
            _ = writeln!(out, "  app[{:?}] = () => {{\n    throw new TypeError(\"`{}` returns a whole `{name}`, which JavaScript has no value for\")\n  }}", self.symbol, self.symbol);
            return;
        }
        _ = writeln!(out, "  const f{at} = d.exports[{:?}]", self.symbol);
        let params: Vec<&str> = self.given.iter().map(|g| g.0.as_str()).collect();
        let params = params.join(", ");
        if self.is_plain() {
            let passed: Vec<String> = self.given.iter().map(|(name, kind, _)| if *kind == Kind::Truth { format!("{name} ? 1 : 0") } else { name.clone() }).collect();
            return self.write_plain(&params, &format!("f{at}({})", passed.join(", ")), out);
        }
        _ = writeln!(out, "  app[{:?}] = ({params}) => {{\n    d.still()\n    const room$ = d.room, used$ = d.used", self.symbol);
        if self.fails {
            out.push_str("    const failure$ = d.failure\n    d.failure = null\n");
        }
        out.push_str("    try {\n");
        let mut passed = vec![];
        let mut after = String::new();
        for (name, kind, is_changed) in &self.given {
            match kind {
                Kind::Text => {
                    _ = writeln!(out, "      const {name}$ = d.lend_text({name}), {name}$n = d.lent");
                    passed.extend([format!("{name}$"), format!("{name}$n")]);
                }
                Kind::List(list) => {
                    _ = writeln!(out, "      const {name}$ = d.lend_list({list}, {name}), {name}$n = {name}.length");
                    passed.extend([format!("{name}$"), format!("{name}$n")]);
                    if *is_changed {
                        _ = writeln!(after, "      d.give_back({list}, {name}$, {name})");
                    }
                }
                Kind::Truth => passed.push(format!("{name} ? 1 : 0")),
                _ => passed.push(name.clone()),
            }
        }
        let call = format!("f{at}({})", passed.join(", "));
        if self.fails {
            after.push_str("      d.leave()\n");
        }
        match self.answers {
            Kind::Nothing => _ = write!(out, "      {call}\n{after}"),
            Kind::Text | Kind::List(_) => _ = writeln!(out, "      {call}\n{after}      return d.taken()"),
            k => _ = writeln!(out, "      const answer = {call}\n{after}      return {}", k.from_dream("answer")),
        }
        out.push_str("    } catch (problem) {\n      throw d.breaks(problem)\n    } finally {\n      d.back(room$, used$)\n");
        if self.fails {
            out.push_str("      d.failure = failure$\n");
        }
        out.push_str("    }\n  }\n");
    }
    fn type_line(&self) -> String {
        let params: Vec<String> = self.given.iter().map(|(name, kind, _)| format!("{name}: {}", kind.in_types())).collect();
        format!("  {}({}): {}", self.symbol, params.join(", "), self.answers.in_types())
    }
}

impl Glue {
    pub fn of(p: &Program, is_asked: impl Fn(&str, &str) -> bool) -> Result<Glue, String> {
        let mut glue = Glue { imports: vec![], exports: vec![] };
        for d in p.defs.ids() {
            match p.fns.get(&d).and_then(|s| s.c) {
                Some(CFn::Imported) => glue.imports.extend(Import::of(p, d, &is_asked)?),
                Some(CFn::Called { .. }) if is_for_a_page(p, d) => glue.exports.extend(p.export(d).map(|symbol| Export::of(p, d, symbol))),
                Some(CFn::Called { .. } | CFn::Own { .. }) | None => {}
            }
        }
        Ok(glue)
    }
    fn modules(&self) -> BTreeMap<&str, Vec<&Import>> {
        let mut all: BTreeMap<&str, Vec<&Import>> = BTreeMap::new();
        self.imports.iter().for_each(|i| all.entry(&i.module).or_default().push(i));
        all
    }
    pub fn import_lines(&self) -> String {
        self.modules().keys().enumerate().map(|(i, m)| format!("import * as page{i} from {m:?}\n")).collect()
    }
    pub fn functions(&self) -> String {
        let mut out = String::from("const pages = d => ({\n");
        for (i, (module, all)) in self.modules().into_iter().enumerate() {
            _ = writeln!(out, "  {module:?}: {{");
            all.iter().for_each(|x| x.write(&format!("page{i}"), &mut out));
            out.push_str("  },\n");
        }
        out.push_str("})\n\nconst exported = (d, app) => {\n");
        self.exports.iter().enumerate().for_each(|(at, x)| x.write(at, &mut out));
        out.push_str("  return app\n}\n");
        out
    }
    pub fn types(&self) -> String {
        let mut out = String::from("export interface App {\n  readonly done: Promise<number>\n  readonly memory: WebAssembly.Memory\n");
        self.exports.iter().filter(|x| x.whole.is_none()).for_each(|x| _ = writeln!(out, "{}", x.type_line()));
        out.push_str("}\n\n");
        for (module, all) in self.modules() {
            let name: String = module.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
            _ = writeln!(out, "export interface Module_{} {{", name.trim_matches('_'));
            all.iter().for_each(|x| _ = writeln!(out, "{}", x.type_line()));
            out.push_str("}\n\n");
        }
        out.push_str("export interface Options {\n  canvas?: HTMLCanvasElement\n  module?: string | URL | Response | BufferSource | WebAssembly.Module | Promise<Response>\n  args?: string[]\n  say?: (text: string, is_error: boolean) => void\n}\n\nexport class Panic extends Error {}\nexport class Failure extends Error {}\nexport function start(options?: Options): Promise<App>\n");
        out
    }
}
