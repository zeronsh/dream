use crate::cli::Options;
use crate::frontend::Checked;
use crate::packages;
use dream_ast::{Ast, ItemKind, UseTree};
use dream_base::{FxHashMap, FxHashSet, similar::Closest};
use dream_index::Index;
use dream_thir::{DefId, DefKind, ImplOf};
use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;

const MOST_FOUND: usize = 25;
const WITHIN_THE_COMPILER: &[&str] = &["std.intrinsics", "std.rt", "std.sys", "std.prim", "std.ptr", "std.prelude", "std.pow10"];
const PRIMITIVES: &[&str] = &["str", "char", "[T]", "[T; N]", "u8", "u32", "u64", "usize", "i32", "i64", "f16", "f32", "f64", "bool", "ptr<T>", "Simd<T, N>"];
const LENDERS: &[(&str, &str)] = &[("Vec", "[T]"), ("String", "str")];
const ALIASES: &[(&str, &str)] = &[("slice", "[T]"), ("[]", "[T]"), ("array", "[T; N]"), ("vector", "[T; N]"), ("ptr", "ptr<T>"), ("Simd", "Simd<T, N>"), ("List", "Vec"), ("HashMap", "Map"), ("BTreeMap", "Map"), ("Dict", "Map"), ("dict", "Map"), ("HashSet", "Set"), ("string", "String"), ("int", "i64"), ("float", "f64"), ("Iterator", "Iter"), ("list", "Vec")];

const SAME: &[&[&str]] = &[
    &["print", "stdout", "output", "write", "println"],
    &["stdin", "input", "read", "line", "lines"],
    &["stderr", "err", "error"],
    &["length", "len", "size", "count"],
    &["append", "push", "add", "insert"],
    &["delete", "remove", "pop", "clear"],
    &["uppercase", "upper"],
    &["lowercase", "lower"],
    &["parse", "to", "convert"],
    &["dict", "hashmap", "map", "dictionary"],
    &["parallel", "par", "thread", "threads", "cores", "concurrent"],
    &["random", "rand"],
    &["mutex", "lock"],
    &["heap", "priority", "queue"],
    &["exit", "status", "quit"],
    &["environment", "env", "variable"],
    &["file", "fs", "path"],
    &["time", "clock", "now"],
    &["sleep", "pause", "wait"],
    &["reverse", "rev", "reversed", "desc", "descending"],
    &["sort", "sorted", "order"],
    &["substring", "slice", "split"],
    &["filter", "keep", "retain"],
    &["sum", "fold", "reduce", "total"],
    &["power", "pow"],
    &["spawn", "task", "async", "tasks"],
    &["join", "concat"],
    &["execute", "run", "command", "process"],
];

pub fn leaves(ast: &Ast, tree: &UseTree, before: &str, out: &mut Vec<(String, String)>) {
    let path = ast.idents[tree.path].iter().fold(before.to_owned(), |path, i| if path.is_empty() { i.sym.to_string() } else { format!("{path}.{}", i.sym) });
    if tree.braced {
        return ast.uses[tree.children].iter().for_each(|t| leaves(ast, t, &path, out));
    }
    let own = path.rsplit('.').next().unwrap_or_default();
    let name = if tree.alias.sym.as_str().is_empty() { own.to_owned() } else { tree.alias.sym.to_string() };
    out.push((path, name));
}

struct Api<'a> {
    ix: Index<'a>,
    in_scope: FxHashSet<String>,
    lent_by: FxHashMap<DefId, DefId>,
    also_at: FxHashMap<String, String>,
}

fn words(name: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let mut previous_lower = false;
    for c in name.chars() {
        if !c.is_alphanumeric() {
            previous_lower = false;
            out.push(String::new());
            continue;
        }
        if c.is_uppercase() && previous_lower || out.is_empty() {
            out.push(String::new());
        }
        previous_lower = c.is_lowercase() || c.is_ascii_digit();
        out.last_mut().unwrap().extend(c.to_lowercase());
    }
    out.retain(|w| !w.is_empty());
    out
}

impl<'a> Api<'a> {
    fn new(ix: Index<'a>) -> Api<'a> {
        let (mut in_scope, mut lent_by, mut also_at) = (FxHashSet::default(), FxHashMap::default(), FxHashMap::default());
        for ast in ix.asts {
            let module = &ix.sources.file(ast.file()).module;
            let is_prelude = module == "std.prelude";
            if !is_prelude && (!module.starts_with("std.") || WITHIN_THE_COMPILER.contains(&module.as_str())) {
                continue;
            }
            for item in ast.root.iter().map(|i| &ast.items[*i]).filter(|i| i.is_pub) {
                let ItemKind::Use(tree) = &item.kind else { continue };
                let mut found = vec![];
                leaves(ast, tree, "", &mut found);
                also_at.extend(found.iter().map(|f| (format!("{module}.{}", f.1), f.0.clone())));
                if is_prelude {
                    in_scope.extend(found.into_iter().map(|f| f.1));
                } else if let Some(home) = ix.module(module) {
                    let hidden = found.iter().filter(|f| f.0.rsplit_once('.').is_some_and(|p| WITHIN_THE_COMPILER.contains(&p.0)));
                    lent_by.extend(hidden.flat_map(|f| ix.named(&f.0)).map(|d| (d, home)));
                }
            }
        }
        Api { ix, in_scope, lent_by, also_at }
    }

    fn module_of(&self, mut d: DefId) -> DefId {
        if let Some(home) = self.lent_by.get(&d) {
            return *home;
        }
        while self.ix.program.defs[d].kind != DefKind::Module {
            d = self.ix.program.defs[d].parent;
        }
        d
    }
    fn module_name(&self, d: DefId) -> String {
        self.ix.path_and_program(self.module_of(d))
    }
    fn is_shown(&self, d: DefId) -> bool {
        let def = &self.ix.program.defs[d];
        if def.raw {
            return true;
        }
        let module = self.module_name(d);
        if WITHIN_THE_COMPILER.contains(&module.as_str()) || def.name.as_str().contains('#') {
            return false;
        }
        let packages = &self.ix.sources.packages;
        if let Some(m) = packages.member_of(&module).filter(|m| !m.is_ours) {
            return self.ix.is_public(d) && (module == m.global || m.shows(&module));
        }
        self.ix.is_user(d) || self.ix.is_public(d) && self.owner(d).is_none_or(|o| self.ix.program.defs[o].kind != DefKind::Module && !self.ix.program.defs[o].internal)
    }
    fn owner(&self, d: DefId) -> Option<DefId> {
        let p = self.ix.program;
        let parent = p.defs[d].parent;
        match p.defs[parent].kind {
            DefKind::Module => None,
            DefKind::Impl => p.impls.get(&parent).and_then(|i| i.ty.as_adt()).map(|a| a.0).or(Some(parent)),
            _ => Some(parent),
        }
    }
    fn owner_name(&self, d: DefId) -> Option<String> {
        let p = self.ix.program;
        self.owner(d).map(|o| match p.impls.get(&o) {
            Some(i) => p.ty_str(i.ty),
            None => p.defs[o].name.to_string(),
        })
    }
    fn how_to_import(&self, d: DefId) -> String {
        let name = self.ix.program.defs[d].name;
        let module = self.module_name(d);
        match () {
            _ if self.ix.program.defs[d].raw => format!("use {module}.{name}, only in modules marked `@trusted`"),
            _ if self.ix.is_user(d) || self.in_scope.contains(name.as_str()) => module,
            _ => format!("use {module}.{name}"),
        }
    }

    fn method_lines(&self, methods: &[DefId], out: &mut String) {
        for m in methods.iter().filter(|m| self.is_shown(**m) && (self.ix.program.defs[**m].raw || !self.ix.program.defs[**m].internal)) {
            *out += &format!("  {}\n", self.ix.header(*m));
        }
    }

    fn describe(&self, d: DefId) -> String {
        let p = self.ix.program;
        let def = &p.defs[d];
        if def.kind == DefKind::Module {
            return self.describe_module(d);
        }
        if matches!(def.kind, DefKind::Fn | DefKind::Const | DefKind::Law) {
            let place = match self.owner_name(d) {
                Some(owner) => format!("{owner}, {}", self.module_name(d)),
                None => self.how_to_import(d),
            };
            return format!("{}  [{place}]\n", self.ix.header(d));
        }
        let mut out = format!("{}  [{}]\n", self.ix.declaration(d), self.how_to_import(d));
        self.method_lines(&self.ix.members_of(d), &mut out);
        let traits = self.ix.traits_of(d);
        if !traits.is_empty() {
            out += &format!("  implements {}\n", traits.join(", "));
        }
        if let Some((_, lent)) = LENDERS.iter().find(|(name, _)| *name == def.name.as_str() && !self.ix.is_user(d)) {
            out += &format!("  and everything {lent} has: {}\n", self.primitive_names(lent).join(" "));
        }
        out
    }

    fn primitive_methods(&self, name: &str) -> Vec<DefId> {
        let inherent = |i: &DefId| self.ix.program.impls[i].of == ImplOf::Inherent;
        self.ix.impls_on_primitive(name).into_iter().filter(inherent).flat_map(|i| self.ix.methods_in(i)).filter(|m| self.is_shown(*m)).collect()
    }
    fn primitive_names(&self, name: &str) -> Vec<String> {
        let mut out: Vec<String> = self.primitive_methods(name).into_iter().map(|m| self.ix.program.defs[m].name.to_string()).collect();
        out.sort();
        out.dedup();
        out
    }
    fn describe_primitive(&self, name: &str) -> String {
        let mut out = format!("{name}  [built in]\n");
        self.method_lines(&self.primitive_methods(name), &mut out);
        if name == "[T; N]" {
            out += &format!("  and everything [T] has: {}\n", self.primitive_names("[T]").join(" "));
        }
        let interfaces = self.ix.impls_on_primitive(name).into_iter().filter_map(|i| match self.ix.program.impls[&i].of {
            ImplOf::Trait(t) => Some(self.ix.program.defs[t.def].name.to_string()),
            _ => None,
        });
        let mut interfaces: Vec<String> = interfaces.collect();
        interfaces.sort();
        interfaces.dedup();
        if !interfaces.is_empty() {
            out += &format!("  implements {}\n", interfaces.join(", "));
        }
        for i in interfaces.iter().filter(|i| ["Int", "Float", "Num"].contains(&i.as_str())) {
            out += &format!("  `dream api {i}` lists what every {i} has\n");
        }
        out
    }

    fn describe_module(&self, module: DefId) -> String {
        let p = self.ix.program;
        let mut out = format!("module {}\n", self.ix.path_and_program(module));
        let inside: Vec<DefId> = p.defs.iter_enumerated().filter(|(d, def)| (def.parent == module || self.lent_by.get(d) == Some(&module)) && self.ix.item(*d).is_some() && !matches!(def.kind, DefKind::Module | DefKind::Import | DefKind::Impl | DefKind::Test)).map(|(d, _)| d).filter(|d| self.is_shown(*d)).collect();
        for d in inside {
            match p.defs[d].kind {
                DefKind::Fn | DefKind::Const | DefKind::Law => out += &format!("  {}\n", self.ix.header(d)),
                _ => {
                    let names: Vec<String> = self.ix.members_of(d).into_iter().filter(|m| self.is_shown(*m)).map(|m| p.defs[m].name.to_string()).collect();
                    out += &format!("  {}{}\n", self.ix.declaration(d), if names.is_empty() { String::new() } else { format!("  with {}", names.join(" ")) });
                }
            }
        }
        for name in PRIMITIVES.iter().filter(|n| !matches!(**n, "f32" | "f16")) {
            let here: Vec<DefId> = self.primitive_methods(name).into_iter().filter(|m| self.module_of(*m) == module).collect();
            if !here.is_empty() {
                out += &format!("  methods of {}:\n", if *name == "f64" { "f64, f32 and f16" } else { name });
                self.method_lines(&here, &mut out);
            }
        }
        out + "  `dream api NAME` shows the signatures of a type\n"
    }

    fn overview(&self) -> String {
        let p = self.ix.program;
        let mut modules: BTreeMap<(bool, String), Vec<String>> = BTreeMap::new();
        let mut programs: BTreeSet<String> = BTreeSet::new();
        for (d, def) in p.defs.iter_enumerated() {
            if let Some(program) = self.ix.program_of(d) {
                programs.insert(program.to_owned());
                continue;
            }
            if self.ix.item(d).is_none() || self.ix.sources.packages.merged && self.ix.is_user(d) && !def.is_pub || p.defs[def.parent].kind != DefKind::Module || matches!(def.kind, DefKind::Import | DefKind::Impl | DefKind::Test | DefKind::Module) || !self.is_shown(d) || def.raw || def.name.as_str().starts_with("derive_") {
                continue;
            }
            let name = if self.ix.is_user(d) || self.in_scope.contains(def.name.as_str()) { def.name.to_string() } else { format!("{}*", def.name) };
            modules.entry((!self.ix.is_user(d), self.module_name(d))).or_default().push(name);
        }
        let mut out = String::from("Names with * need `use MODULE.NAME`, the others are always in scope.\n");
        for ((_, module), names) in modules {
            out += &format!("{module}: {}\n", names.join(" "));
        }
        if !programs.is_empty() {
            out += &format!("programs: {}\n", programs.into_iter().collect::<Vec<_>>().join(" "));
        }
        out += &format!("built in: {}\n", PRIMITIVES.join(" "));
        out += "`dream api ptr std.memory` shows what only modules marked `@trusted` may use\n";
        out + "`dream api NAME` shows a type, service, trait, module or function; `dream api --search WORDS` finds one\n"
    }

    fn all(&self) -> Vec<DefId> {
        let p = self.ix.program;
        let callable = |d: DefId| match p.defs[d].kind {
            DefKind::Fn => match p.impls.get(&p.defs[d].parent) {
                Some(i) => i.of == ImplOf::Inherent || self.ix.is_user(d),
                None => true,
            },
            DefKind::Struct | DefKind::Enum | DefKind::Trait | DefKind::Service | DefKind::Const => true,
            _ => false,
        };
        p.defs.ids().filter(|d| self.ix.item(*d).is_some() && callable(*d) && self.is_shown(*d) && !p.defs[*d].raw && !p.defs[*d].name.as_str().starts_with("derive_")).collect()
    }

    fn line(&self, d: DefId) -> String {
        let place = match self.owner_name(d) {
            Some(owner) => format!("{owner}: "),
            None if self.ix.is_user(d) || self.in_scope.contains(self.ix.program.defs[d].name.as_str()) => String::new(),
            None => format!("({}) ", self.how_to_import(d)),
        };
        let kind = self.ix.program.defs[d].kind;
        format!("{place}{}\n", if matches!(kind, DefKind::Struct | DefKind::Enum) { self.ix.declaration(d) } else { self.ix.header(d) })
    }

    fn search(&self, wanted: &[String]) -> String {
        let wanted: Vec<String> = wanted.iter().flat_map(|w| words(w)).collect();
        let near = |a: &str, b: &str| SAME.iter().any(|s| s.contains(&a) && s.contains(&b));
        let mut found: Vec<(u32, String)> = vec![];
        for d in self.all() {
            let name = words(self.ix.program.defs[d].name.as_str());
            let around: Vec<String> = self.owner_name(d).map_or(vec![], |o| words(&o)).into_iter().chain(words(&self.module_name(d))).collect();
            let line = self.line(d);
            let text = words(&line);
            let score = |w: &String| {
                let long = w.len() > 2;
                if name.contains(w) { 12 }
                else if long && name.iter().any(|n| n.starts_with(w.as_str()) || n.len() > 3 && w.starts_with(n.as_str())) { 9 }
                else if name.iter().any(|n| near(n, w)) { 7 }
                else if around.contains(w) { 5 }
                else if around.iter().any(|n| near(n, w)) { 4 }
                else if text.contains(w) { 3 }
                else { 0 }
            };
            let scores: Vec<u32> = wanted.iter().map(score).collect();
            let total: u32 = scores.iter().sum();
            if total >= 7.max(scores.len() as u32 * 4) {
                let rare = if ["std.macros", "std.fakenet"].contains(&self.module_name(d).as_str()) { 24 } else { 0 };
                found.push(((total * 8).saturating_sub(rare + (name.len() as u32).min(7)), line));
            }
        }
        found.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        found.dedup_by(|a, b| a.1 == b.1);
        let hidden = found.len().saturating_sub(MOST_FOUND);
        let mut out: String = found.into_iter().take(MOST_FOUND).map(|f| f.1).collect();
        if hidden > 0 {
            out += &format!("... and {hidden} more; add a word to narrow it down\n");
        }
        out
    }

    fn look_up(&self, name: &str) -> Option<String> {
        let name = if name.starts_with('[') && name.contains(';') && name.ends_with(']') { "[T; N]" } else { name };
        let name = ALIASES.iter().find(|a| a.0 == name && self.ix.named(name).iter().all(|d| !self.ix.is_user(*d))).map_or(name, |a| a.1);
        if PRIMITIVES.contains(&name) {
            return Some(self.describe_primitive(name));
        }
        if let Some((owner, member)) = name.rsplit_once('.')
            && let owner = ALIASES.iter().find(|a| a.0 == owner).map_or(owner, |a| a.1)
            && PRIMITIVES.contains(&owner)
        {
            let found: String = self.primitive_methods(owner).into_iter().filter(|m| self.ix.program.defs[*m].name.as_str() == member).map(|m| self.describe(m)).collect();
            return Some(found).filter(|f| !f.is_empty());
        }
        if let Some((owner, member)) = name.rsplit_once('.')
            && let Some((_, lent)) = LENDERS.iter().find(|l| l.0 == owner)
            && self.ix.named(name).is_empty()
        {
            return self.look_up(&format!("{lent}.{member}"));
        }
        let p = self.ix.program;
        let mut found: Vec<DefId> = self.ix.named(name).into_iter().filter(|d| p.defs[*d].kind != DefKind::Import && (p.defs[*d].kind == DefKind::Module || self.is_shown(*d))).collect();
        let kinds = |d: &DefId| p.defs[*d].kind;
        if found.iter().any(|d| matches!(kinds(d), DefKind::Struct | DefKind::Enum | DefKind::Trait | DefKind::Service)) {
            found.retain(|d| kinds(d) != DefKind::Module);
        }
        if found.iter().any(|d| self.ix.is_user(*d) || kinds(d) == DefKind::Module && !p.path(*d).starts_with("std.")) {
            found.retain(|d| self.ix.is_user(*d) || kinds(d) == DefKind::Module);
        }
        let from_interfaces = |d: &DefId| p.impls.get(&p.defs[*d].parent).is_some_and(|i| i.of != ImplOf::Inherent) && !self.ix.is_user(*d);
        if found.iter().any(|d| !from_interfaces(d)) {
            found.retain(|d| !from_interfaces(d));
        }
        let mut shown: Vec<String> = found.into_iter().map(|d| self.describe(d)).collect();
        shown.dedup();
        if shown.is_empty()
            && let Some(home) = self.also_at.get(name).filter(|h| *h != name)
        {
            return self.look_up(home);
        }
        Some(shown.concat()).filter(|s| !s.is_empty())
    }
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let checked = Checked::program_or_std(o)?;
    let api = Api::new(checked.index());
    if o.search {
        let found = api.search(&o.words);
        if found.is_empty() {
            return Err(format!("nothing is found for `{}`; `dream api` lists all modules", o.words.join(" ")));
        }
        print!("{found}");
        return Ok(ExitCode::SUCCESS);
    }
    if o.words.is_empty() {
        print!("{}", api.overview());
        return Ok(ExitCode::SUCCESS);
    }
    let mut missing = vec![];
    for name in &o.words {
        match api.look_up(name) {
            Some(text) => print!("{text}"),
            None => missing.push(name),
        }
    }
    let Some(name) = missing.first() else { return Ok(ExitCode::SUCCESS) };
    if let Some(package) = packages::OFFICIAL.iter().find(|p| Some(p.name) == name.split('.').next()) {
        return Err(format!("`{0}` is a package that comes with the compiler, and this program does not list it: `dream add {0}`", package.name));
    }
    let last = name.rsplit('.').next().unwrap_or(name);
    let mut closest = Closest::new(last);
    api.all().iter().for_each(|d| closest.offer(api.ix.program.defs[*d].name));
    let near = api.search(&[last.to_string()]);
    let owner = name.strip_suffix(last).map_or("", |o| o.trim_end_matches('.'));
    if let Some(advice) = dream_sema::vocabulary::familiar(owner, last) {
        return Err(format!("there is no `{name}`: {advice}"));
    }
    let guess = closest.get().map_or(String::new(), |c| format!("; did you mean `{c}`?"));
    let list = if near.is_empty() { String::new() } else { format!("\nsimilar:\n{}", near.lines().take(8).map(|l| format!("  {l}\n")).collect::<String>()) };
    Err(format!("there is no `{name}`{guess}{list}"))
}
