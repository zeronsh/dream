use crate::api::leaves;
use crate::cli::Options;
use crate::manage::Whole;
use crate::packages::{self, Access};
use dream_ast::ItemKind;
use dream_base::par::par_map;
use dream_base::{FxHashMap, SourceMap, Span};
use dream_index::Index;
use dream_package::fetch::Fetcher;
use dream_package::git::Address;
use dream_package::workspace::root_around;
use dream_package::version::{Step, Version};
use dream_package::{Content, DESCRIPTION, Manifest, Source, Workspace};
use dream_thir::{DefId, DefKind, FnFlavor, Generics, ImplOf, Mode, Origin, Program, TraitRef, Ty, TyKind};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Child, ExitCode, Stdio};

const READS: &str = "DREAM_INTERFACE_OF";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rule {
    Held,
    Asks,
    Gives,
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Fact {
    rule: Rule,
    is: String,
    shown: String,
}

#[derive(Default, Debug)]
struct Item {
    what: String,
    facts: BTreeMap<String, Fact>,
}

impl Item {
    fn add(&mut self, rule: Rule, name: impl Into<String>, is: impl Into<String>) {
        let is = is.into();
        self.facts.insert(name.into(), Fact { rule, shown: is.clone(), is });
    }
}

struct Interface {
    version: Version,
    items: BTreeMap<String, Item>,
    rights: BTreeSet<String>,
}

struct Reader<'a> {
    ix: Index<'a>,
    p: &'a Program,
    sources: &'a SourceMap,
    names: FxHashMap<DefId, String>,
    borrow: dream_borrow::Borrow<'a>,
}

fn in_one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

impl Reader<'_> {
    fn ty(&self, t: Ty) -> String {
        t.display(&|d: DefId| if d.is_none() { "start".into() } else { self.names.get(&d).cloned().unwrap_or_else(|| self.p.path(d)) })
    }
    fn field(&self, f: &dream_thir::Field) -> String {
        self.ty(f.ty) + if f.lasting { " from ()" } else { "" }
    }
    fn trait_(&self, t: TraitRef) -> String {
        let args: Vec<String> = t.args.iter().map(|a| self.ty(*a)).collect();
        let name = self.names.get(&t.def).cloned().unwrap_or_else(|| self.p.path(t.def));
        if args.is_empty() { name } else { format!("{name}<{}>", args.join(", ")) }
    }
    fn text(&self, at: Span) -> String {
        in_one_line(self.sources.text(at))
    }

    fn generics(&self, g: &Generics, out: &mut Item) {
        for (i, p) in g.params.iter().enumerate() {
            out.add(Rule::Held, format!("type parameter {}", i + 1), match p.kind.constant() {
                Some(t) => format!("const {}: {}", p.name, self.ty(t)),
                None => p.name.to_string(),
            });
        }
        for b in &g.bounds {
            out.add(Rule::Asks, format!("`{}: {}`", self.ty(b.ty), self.trait_(b.trait_)), "");
        }
    }

    fn function(&self, d: DefId, out: &mut Item) {
        let Some(f) = self.p.fns.get(&d) else { return };
        self.generics(&f.generics, out);
        let kind = match f.flavor {
            FnFlavor::Normal if f.generator.is_some() => "an iterator",
            FnFlavor::Normal => "a function",
            FnFlavor::Comptime => "a function of the compiler",
            FnFlavor::Ghost => "a function of proofs",
            FnFlavor::Macro => "a macro",
        };
        out.add(Rule::Held, "it", kind);
        for (i, p) in f.params.iter().enumerate() {
            let mode = match p.mode {
                Mode::Read => "",
                Mode::Mut => "mut ",
                Mode::Move => "move ",
            };
            out.add(if p.default.is_some() { Rule::Gives } else { Rule::Held }, format!("parameter {}", i + 1), format!("{mode}{}: {}", p.name, self.ty(p.ty)));
        }
        out.add(Rule::Held, "result", self.ty(f.generator.unwrap_or(f.ret)));
        for n in &f.needs {
            out.add(Rule::Asks, format!("`needs {}{}`", if f.shared.contains(n) { "shared " } else { "" }, self.ty(*n)), "");
        }
        for e in &f.fails {
            out.add(Rule::Held, format!("`fails {}`", self.ty(*e)), "");
        }
        for o in &f.from {
            let name = |i: u32| f.params.get(i as usize).map_or("the result".to_owned(), |p| format!("`{}`", p.name));
            if o.is_asked() {
                out.add(Rule::Asks, format!("{} says `from ()`", name(o.into)), "");
                continue;
            }
            let into = match o.into {
                Origin::RESULT => "the result".to_owned(),
                Origin::ERROR => "the error".to_owned(),
                i => name(i),
            };
            let alloc = (o.from & Origin::ALLOC != 0).then(|| "`Alloc`".to_owned());
            let named: Vec<String> = (0..Origin::MOST as u32).filter(|i| o.from >> i & 1 != 0).map(name).chain(alloc).collect();
            out.add(Rule::Asks, format!("{into} looks into {}", if named.is_empty() { "nothing".to_owned() } else { named.join(", ") }), "");
        }
        if f.callbacks != Default::default() {
            out.add(Rule::Asks, format!("callbacks run {}", f.callbacks.told()), "");
        }
        for (into, what) in [(Origin::RESULT, "the result"), (Origin::ERROR, "the error")] {
            for name in self.borrow.shown_in(d, into) {
                out.add(Rule::Asks, format!("{what} looks into `{name}`"), "");
            }
        }
        for (name, how) in self.borrow.runs_beside(d) {
            out.add(Rule::Asks, format!("`{name}` runs {}", how.told()), "");
        }
        let Some((ast, item)) = self.ix.item(d) else { return };
        if let ItemKind::Fn(decl) = ast.items[item].kind {
            for e in &ast.expr_lists[decl.requires] {
                out.add(Rule::Asks, format!("`requires {}`", self.text(ast.exprs[*e].span)), "");
            }
            for e in &ast.expr_lists[decl.ensures] {
                out.add(Rule::Gives, format!("`ensures {}`", self.text(ast.exprs[*e].span)), "");
            }
        }
    }
    fn signature(&self, d: DefId) -> String {
        let mut own = Item::default();
        self.function(d, &mut own);
        own.facts.into_iter().map(|(name, f)| if f.is.is_empty() { name } else { format!("{name} {}", f.is) }).collect::<Vec<_>>().join(", ")
    }

    fn item(&self, d: DefId) -> Item {
        let mut out = Item::default();
        let def = &self.p.defs[d];
        let written = self.ix.item(d);
        out.what = match def.kind {
            DefKind::Fn if self.p.fns.get(&d).is_some_and(|f| f.flavor == FnFlavor::Macro) => "macro",
            DefKind::Fn => "fn",
            DefKind::Struct => "struct",
            DefKind::Enum => "enum",
            DefKind::Alias => "type",
            DefKind::Const => "const",
            DefKind::Trait => "trait",
            DefKind::Service => "service",
            DefKind::Law => "law",
            _ => "item",
        }
        .to_owned();
        match def.kind {
            DefKind::Fn => self.function(d, &mut out),
            DefKind::Const => out.add(Rule::Held, "type", self.p.consts.get(&d).map_or(String::new(), |t| self.ty(*t))),
            DefKind::Struct | DefKind::Enum => self.adt(d, &mut out),
            DefKind::Trait => {
                let t = &self.p.traits[&d];
                self.generics(&t.generics, &mut out);
                t.supers.iter().for_each(|s| out.add(Rule::Asks, format!("`{}`", self.trait_(*s)), ""));
                t.assoc.iter().for_each(|a| out.add(Rule::Held, format!("`type {a}`"), ""));
                self.methods(&t.methods, &mut out);
            }
            DefKind::Service => {
                let s = &self.p.services[&d];
                self.generics(&s.generics, &mut out);
                out.add(Rule::Held, "it", if s.root_handler.is_some() { "a service that `main` can ask for" } else { "a service that somebody provides" });
                self.methods(&s.methods, &mut out);
            }
            _ => {
                if let Some((ast, item)) = written
                    && let ItemKind::TypeAlias { ty, .. } = ast.items[item].kind
                    && ty.is_some()
                {
                    out.add(Rule::Held, "it", self.text(ast.tys[ty].span));
                }
            }
        }
        out
    }
    fn methods(&self, methods: &[(dream_base::Symbol, DefId)], out: &mut Item) {
        for (name, m) in methods {
            let has_default = self.p.fns.get(m).is_some_and(|f| f.has_body);
            let rule = if has_default { Rule::Gives } else { Rule::Held };
            out.facts.insert(format!("method `{name}`"), Fact { rule, is: self.signature(*m), shown: in_one_line(&self.ix.header(*m)) });
        }
    }
    fn adt(&self, d: DefId, out: &mut Item) {
        let a = &self.p.adts[&d];
        self.generics(&a.generics, out);
        if a.linear {
            out.add(Rule::Asks, "every value has to be used up", "");
        }
        if let Some(c) = a.c {
            out.add(Rule::Held, "layout for C", format!("{c:?}"));
        }
        if a.generics.params.is_empty() {
            let t = Ty::new(TyKind::Adt(d, &[]));
            if dream_sema::resolve::is_copy(self.p, t) {
                out.add(Rule::Gives, "it can be copied", "");
            }
            if dream_sema::owned::is_owned(self.p, t) {
                out.add(Rule::Gives, "it is `Owned`", "");
            }
        }
        if a.is_enum {
            for v in &a.variants {
                let fields: Vec<String> = v.fields.iter().map(|f| if v.tuple { self.field(f) } else { format!("{}: {}", f.name, self.field(f)) }).collect();
                out.add(Rule::Held, format!("variant `{}`", v.name), fields.join(", "));
            }
        } else if !self.p.defs[d].sealed {
            out.add(Rule::Gives, "its fields can be used", "");
            for f in a.variants.iter().flat_map(|v| &v.fields) {
                out.add(if f.default.is_some() { Rule::Gives } else { Rule::Held }, format!("field `{}`", f.name), self.field(f));
            }
            if let Some((ast, item)) = self.ix.item(d)
                && let ItemKind::Struct { invariants, .. } = ast.items[item].kind
            {
                ast.expr_lists[invariants].iter().for_each(|e| out.add(Rule::Held, format!("`invariant {}`", self.text(ast.exprs[*e].span)), ""));
            }
        }
    }
}

fn interface(whole: &Whole, name: &str) -> Result<Interface, String> {
    let ix = whole.checked.index();
    let sources = whole.checked.sources();
    let number = whole.members().iter().position(|m| m.name == name).expect("the program lists it");
    let member = &whole.members()[number];
    let p = ix.program;
    let mut public: Vec<(String, DefId)> = vec![];
    let in_std = |path: &str| path.starts_with("std.");
    for module in &member.public {
        let global = format!("{}{}", member.global, &module[name.len()..]);
        let Some(home) = p.defs.iter_enumerated().find(|(d, def)| def.kind == DefKind::Module && p.path(*d) == global).map(|(d, _)| d) else { return Err(format!("the public module `{module}` of `{name}` does not exist")) };
        let is_item = |d: &DefId| !matches!(p.defs[*d].kind, DefKind::Module | DefKind::Import | DefKind::Impl | DefKind::Test) && ix.item(*d).is_some();
        public.extend(p.defs.iter_enumerated().filter(|(d, def)| def.parent == home && def.is_pub && is_item(d)).map(|(d, def)| (format!("{module}.{}", def.name), d)));
        for ast in ix.asts.iter().filter(|a| sources.file(a.file()).module == global) {
            for item in ast.root.iter().map(|i| &ast.items[*i]).filter(|i| i.is_pub) {
                let ItemKind::Use(tree) = &item.kind else { continue };
                let mut found = vec![];
                leaves(ast, tree, "", &mut found);
                public.extend(found.into_iter().map(|(path, alias)| (in_std(&path), path, alias)).flat_map(|(std, path, alias)| ix.named(&path).into_iter().filter(is_item).filter(move |d| std == p.is_std(*d)).map(move |d| (format!("{module}.{alias}"), d))));
            }
        }
    }
    let mut names = FxHashMap::<DefId, String>::default();
    public.iter().for_each(|(path, d)| _ = names.entry(*d).or_insert_with(|| path.clone()));
    let r = Reader { ix, p, sources, names, borrow: dream_borrow::Borrow::new(p) };
    let mut items: BTreeMap<String, Item> = public.iter().map(|(path, d)| (path.clone(), r.item(*d))).collect();
    for (i, header) in p.impls.iter().filter(|(i, _)| sources.packages.number_of(&p.path(p.module_of(**i))) == Some(number)) {
        let is_known = |d: DefId| r.names.contains_key(&d) || p.is_std(d);
        if !header.ty.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) if !is_known(d))) {
            let of = match header.of {
                ImplOf::Inherent => {
                    for m in r.ix.methods_in(*i).into_iter().filter(|m| p.defs[*m].is_pub) {
                        items.insert(format!("{}.{}", r.ty(header.ty), p.defs[m].name), r.item(m));
                    }
                    continue;
                }
                ImplOf::Trait(t) if is_known(t.def) => r.trait_(t),
                ImplOf::Service(d, args) if is_known(d) => r.trait_(TraitRef { def: d, args }),
                _ => continue,
            };
            if !of.contains('#') {
                items.insert(format!("{of} for {}", r.ty(header.ty)), Item { what: "impl".to_owned(), ..Item::default() });
            }
        }
    }
    let rights = whole.rights_of(number).keys().filter(|l| !l.starts_with(crate::rights::OF_TESTS)).cloned().collect();
    Ok(Interface { version: Version::parse(&member.version).expect("it was read from a description"), items, rights })
}

impl Interface {
    fn write(&self) -> String {
        let mut out = format!("version\t{}\n", self.version);
        self.rights.iter().for_each(|r| out += &format!("right\t{}\n", r.replace('\t', " ")));
        for (path, i) in &self.items {
            out += &format!("item\t{path}\t{}\n", i.what);
            for (name, f) in &i.facts {
                out += &format!("{:?}\t{name}\t{}\t{}\n", f.rule, f.is, f.shown);
            }
        }
        out
    }
    fn parse(text: &str) -> Option<Interface> {
        let mut out = Interface { version: Version::default(), items: BTreeMap::new(), rights: BTreeSet::new() };
        let mut last = String::new();
        for line in text.lines() {
            let parts: Vec<&str> = line.split('\t').collect();
            match parts[..] {
                ["version", v] => out.version = Version::parse(v)?,
                ["right", r] => _ = out.rights.insert(r.to_owned()),
                ["item", path, what] => {
                    last = path.to_owned();
                    out.items.insert(last.clone(), Item { what: what.to_owned(), ..Item::default() });
                }
                [rule, name, is, shown] => {
                    let rule = [Rule::Held, Rule::Asks, Rule::Gives].into_iter().find(|r| format!("{r:?}") == rule)?;
                    out.items.get_mut(&last)?.facts.insert(name.to_owned(), Fact { rule, is: is.to_owned(), shown: shown.to_owned() });
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

fn changes(old: &Interface, new: &Interface) -> Vec<(Step, String)> {
    let mut out = vec![];
    for (path, item) in &old.items {
        let Some(now) = new.items.get(path) else {
            out.push((Step::Major, format!("{} {path} is gone", item.what)));
            continue;
        };
        if now.what != item.what {
            out.push((Step::Major, format!("{} {path} is a {} now", item.what, now.what)));
            continue;
        }
        let mut say = |step, text: String| out.push((step, format!("{} {path}: {text}", item.what)));
        let shown = |name: &str, f: &Fact| if f.is.is_empty() { name.to_owned() } else { format!("{name}, `{}`", f.shown) };
        for (name, f) in &item.facts {
            match now.facts.get(name) {
                Some(g) if g.is != f.is && g.shown == f.shown => say(Step::Major, format!("{name}, `{}`, names other types", f.shown)),
                None if f.rule == Rule::Asks => say(Step::Minor, format!("no longer asked: {}", shown(name, f))),
                None => say(Step::Major, format!("no longer there: {}", shown(name, f))),
                Some(g) if g.is != f.is => say(Step::Major, format!("{name} was `{}` and is `{}`", f.shown, g.shown)),
                Some(g) if g.rule != f.rule && f.rule == Rule::Gives => say(Step::Major, format!("{name} has no default any more")),
                Some(g) if g.rule != f.rule => say(Step::Minor, format!("{name} has a default now")),
                _ => {}
            }
        }
        for (name, f) in now.facts.iter().filter(|(name, _)| !item.facts.contains_key(*name)) {
            match f.rule {
                Rule::Gives => say(Step::Minor, format!("new: {}", shown(name, f))),
                Rule::Asks => say(Step::Major, format!("asked now: {}", shown(name, f))),
                Rule::Held => say(Step::Major, format!("new, and users have to know it: {}", shown(name, f))),
            }
        }
    }
    out.extend(new.items.iter().filter(|(path, _)| !old.items.contains_key(*path)).map(|(path, i)| (Step::Minor, format!("{} {path} is new", i.what))));
    out.extend(new.rights.difference(&old.rights).map(|r| (Step::Minor, format!("a program has to accept: {r}"))));
    out.sort_by_key(|c| std::cmp::Reverse(c.0));
    out
}

struct Temporary(PathBuf);
impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn name_in(folder: &Path) -> Result<String, String> {
    Manifest::read(folder)?.and_then(|m| m.name).ok_or_else(|| format!("{} is no package: it has no {DESCRIPTION} with a `[package]`", folder.display()))
}

fn read(o: &Options, folder: &Path) -> Result<Interface, String> {
    let name = &name_in(folder)?;
    let whole = dream_base::system::whole(folder).map_err(|e| format!("cannot find {}: {e}", folder.display()))?;
    let place = Temporary(std::env::temp_dir().join(format!("dream-compare-{}", std::process::id())));
    let shown = whole.to_str().ok_or_else(|| format!("the name of {} is no text", whole.display()))?;
    std::fs::create_dir_all(&place.0).and_then(|()| std::fs::write(place.0.join(DESCRIPTION), format!("[dependencies]\n{name} = {{ path = \"{}\" }}\n", shown.replace('\\', "\\\\").replace('"', "\\\"")))).map_err(|e| format!("cannot write below {}: {e}", place.0.display()))?;
    let whole = Whole::of(&Options { inputs: vec![place.0.clone()], ..o.clone() })?;
    if whole.checked.errors > 0 {
        return Err(format!("{} has errors, so its interface is not known: `dream check {}` shows them", folder.display(), folder.display()));
    }
    interface(&whole, name)
}

fn start(folder: &Path) -> Result<Child, String> {
    let program = std::env::current_exe().map_err(|e| format!("cannot find the compiler: {e}"))?;
    dream_base::par::with_the_room_of_helpers(|| std::process::Command::new(&program).arg("compare").env(READS, folder).stdin(Stdio::null()).stdout(Stdio::piped()).spawn()).map_err(|e| format!("cannot start another compiler: {e}"))
}
fn told(child: Child, folder: &Path) -> Result<Interface, String> {
    let out = child.wait_with_output().map_err(|e| format!("cannot read what the other compiler says: {e}"))?;
    let read = Interface::parse(&String::from_utf8_lossy(&out.stdout)).filter(|_| out.status.success());
    read.ok_or_else(|| format!("the interface of {} is not known, so nothing can be compared", folder.display()))
}

fn git(folder: &Path, args: &[&str]) -> Result<String, String> {
    let out = dream_base::par::with_the_room_of_helpers(|| std::process::Command::new("git").arg("-C").arg(if folder.as_os_str().is_empty() { Path::new(".") } else { folder }).args(args).output()).map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err(format!("{} lies in no repository of git, so a version of it can only be given by its folder: {}", folder.display(), String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn earlier(fetcher: &Fetcher, folder: &Path, name: &str, version: Option<&str>) -> Result<Option<(String, PathBuf)>, String> {
    let address = Address::of_folder(&git(folder, &["rev-parse", "--show-toplevel"])?)?;
    let within = git(folder, &["rev-parse", "--show-prefix"])?;
    let (shown, commit) = match version {
        Some(v) => (v.to_owned(), fetcher.named(&address, v)?),
        None => {
            let newest = fetcher.newest(name, &address, None)?;
            let Some(tag) = newest.tag else { return Ok(None) };
            (tag, newest.commit)
        }
    };
    match fetcher.content(name, &Source::Git { address, commit, folder: String::new() }, Path::new(""), None, (1, 1))? {
        Content::Kept(k) => Ok(Some((shown, k.path(within.trim_end_matches('/'))))),
        Content::Folder(f) => Ok(Some((shown, f.join(within)))),
    }
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    if let Some(folder) = std::env::var_os(READS) {
        print!("{}", read(o, Path::new(&folder))?.write());
        return Ok(ExitCode::SUCCESS);
    }
    if let Some((members, old)) = members_asked(o)? {
        let compared = par_map(members.len(), 1, |i| compared(old.as_deref(), &members[i].1.to_string_lossy()));
        let mut code = ExitCode::SUCCESS;
        for ((name, _), found) in members.iter().zip(compared) {
            match found {
                Ok(Some((text, true))) => print!("{text}"),
                Ok(Some((text, false))) => {
                    print!("{text}");
                    code = ExitCode::from(crate::EXIT_FAILURE);
                }
                Ok(None) => println!("{name}: no tag is a version of it yet, such as {name}-v1.0.0 or v1.0.0"),
                Err(e) if members.len() == 1 => return Err(e),
                Err(e) => {
                    println!("{name}: {e}");
                    code = ExitCode::from(crate::EXIT_FAILURE);
                }
            }
        }
        return Ok(code);
    }
    let given: Vec<&str> = o.words.iter().map(|w| &**w).collect();
    let (old, new) = match given[..] {
        [] => (None, "."),
        [old] => (Some(old), "."),
        [old, new] => (Some(old), new),
        _ => return Err("`dream compare` takes an old and a new version: folders, or commits and tags of git".into()),
    };
    let (text, is_kept) = compared(old, new)?.ok_or("no tag of this repository is a version, such as v1.0.0: name a commit or a folder to compare with")?;
    print!("{text}");
    Ok(if is_kept { ExitCode::SUCCESS } else { ExitCode::from(crate::EXIT_FAILURE) })
}

type Members = Vec<(String, PathBuf)>;

fn members_asked(o: &Options) -> Result<Option<(Members, Option<String>)>, String> {
    if name_in(Path::new("")).is_ok() {
        return Ok(None);
    }
    let Some((root, manifest, within)) = root_around(Path::new(""))? else { return Ok(None) };
    let space = Workspace::at(root, manifest, false)?;
    let whole = |p: &Path| dream_base::system::whole(packages::root_of(p)).ok();
    let named = |word: &str| space.packages().find(|p| p.name == word || Path::new(word).is_dir() && whole(&space.place(p)) == whole(Path::new(word)));
    let (mut found, mut old) = (vec![], None);
    for word in &o.words {
        match named(word) {
            Some(p) => found.push(p),
            None if old.is_none() => old = Some(word.clone()),
            None => return Err(format!("the workspace has no package `{word}`")),
        }
    }
    if found.is_empty() {
        found = space.packages().filter(|p| p.is_within(&within)).collect();
    }
    if found.is_empty() {
        return Err(format!("there is no package here: one has a {DESCRIPTION} with a `[package]`"));
    }
    Ok(Some((found.into_iter().map(|p| (p.name.clone(), space.place(p))).collect(), old)))
}

fn compared(old: Option<&str>, new: &str) -> Result<Option<(String, bool)>, String> {
    let here = if Path::new(new).is_dir() { PathBuf::from(new) } else { PathBuf::from(".") };
    let name = name_in(&here)?;
    let fetcher = packages::fetcher(Access::Build);
    let place = |version: Option<&str>| match version {
        Some(folder) if Path::new(folder).is_dir() => Ok(Some((folder.to_owned(), PathBuf::from(folder)))),
        _ => earlier(&fetcher, &here, &name, version),
    };
    let (Some(from), Some(to)) = (place(old)?, place(Some(new))?) else { return Ok(None) };
    let mut out = String::new();
    let before = name_in(&from.1)?;
    if before != name {
        return Err(format!("{} is the package `{before}`, not `{name}`", from.0));
    }
    let (old, new) = (start(&from.1)?, start(&to.1)?);
    let (a, b) = (told(old, &from.1), told(new, &to.1));
    let (a, b) = (a?, b?);
    let found = changes(&a, &b);
    let step = found.first().map_or(Step::Patch, |c| c.0);
    let next = a.version.after(step);
    for (s, line) in &found {
        out += &format!("  {}  {line}\n", if *s == Step::Major { "breaks" } else { "new   " });
    }
    let why = match step {
        Step::Major => "programs that use it can break",
        Step::Minor => "it offers more, and what uses it goes on",
        Step::Patch => "its interface is the same",
    };
    out += &format!("{name} {} ({}): {why}, so the next version is {next}\n", a.version, from.0);
    if b.version == a.version && found.is_empty() || b.version >= next {
        return Ok(Some((out, true)));
    }
    out += &format!("{} says {}: write `version = \"{next}\"`\n", Path::new(&to.0).join(DESCRIPTION).display(), b.version);
    Ok(Some((out, false)))
}
