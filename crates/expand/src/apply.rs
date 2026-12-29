use crate::declared::ItemInfo;
use crate::elsewhere::Wanted;
use crate::eval::{Ctl, Evaluator, Limits, R};
use crate::quote::{input, taken};
use crate::settle::{MarkMap, Marks, Names, Settler, Sizes, import_items};
use crate::value::*;
use crate::world::{Def, ItemRef, ModId, Module, World};
use crate::{Expansion, MAX_DEPTH, Options};
use dream_ast::attribute::is_of_the_language;
use dream_ast::*;
use dream_base::generated::QUOTED;
use dream_base::source::Fragment;
use dream_base::written::base_name;
use dream_base::{Diag, FxHashMap, FxHashSet, List as Range, Span, Symbol, sym};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Site {
    Expr(ExprId),
    Pat(PatId),
    Ty(TyId),
    Item(ItemId),
    Derive(ItemId, ExprId),
    Sampled(ItemId, Span),
    Fuzzed(ItemId),
    Attributes(ItemId),
}
impl Site {
    pub fn span(self, ast: &Ast) -> Span {
        match self {
            Site::Expr(e) | Site::Derive(_, e) => ast.exprs[e].span,
            Site::Pat(p) => ast.pats[p].span,
            Site::Ty(t) => ast.tys[t].span,
            Site::Item(i) => ast.items[i].span,
            Site::Fuzzed(i) => ast.items[i].name.span,
            Site::Sampled(_, s) => s,
            Site::Attributes(i) => ast.attrs[ast.items[i].attrs].iter().find(|a| !a.applied && !is_of_the_language(a.name.sym)).map_or(ast.items[i].span, |a| a.span),
        }
    }
    pub fn may_make_macros(self) -> bool {
        matches!(self, Site::Item(_) | Site::Fuzzed(_) | Site::Attributes(_))
    }
    fn token(self, ast: &Ast) -> u32 {
        match (self, self.call(ast)) {
            (_, Some((_, tokens))) => tokens.start,
            (Site::Derive(i, _) | Site::Sampled(i, _) | Site::Attributes(i) | Site::Item(i) | Site::Fuzzed(i), _) => ast.items[i].tokens.start,
            _ => 0,
        }
    }
    fn call(self, ast: &Ast) -> Option<(Path, TokenRange)> {
        match self {
            Site::Expr(e) => match ast.exprs[e].kind {
                ExprKind::MacroCall { path, tokens } => Some((path, tokens)),
                _ => None,
            },
            Site::Pat(p) => match ast.pats[p].kind {
                PatKind::MacroCall { path, tokens } => Some((path, tokens)),
                _ => None,
            },
            Site::Ty(t) => match ast.tys[t].kind {
                TyKind::MacroCall { path, tokens } => Some((path, tokens)),
                _ => None,
            },
            Site::Item(i) => match ast.items[i].kind {
                ItemKind::MacroCall { path, tokens } => Some((path, tokens)),
                _ => None,
            },
            Site::Derive(..) | Site::Sampled(..) | Site::Fuzzed(_) | Site::Attributes(_) => None,
        }
    }
}

#[derive(Clone, Copy)]
struct Step {
    attribute: usize,
    with: ItemRef,
    replaces: bool,
}

#[derive(Clone)]
pub struct Unknown {
    pub site: Site,
    pub diag: Option<Diag>,
    pub wanted: Option<Wanted>,
}

pub struct FileState {
    pub file: u32,
    pub sites: Vec<Site>,
    pub waiting: Vec<Site>,
    pub unknown: Vec<Unknown>,
    steps: FxHashMap<ItemId, Vec<Step>>,
    marks: MarkMap,
    pub names: Names,
    mark: u32,
    imported: FxHashSet<Symbol>,
}
impl FileState {
    pub fn first(file: u32, ast: &Ast) -> FileState {
        FileState { file, sites: find_sites(ast, &Sizes::default()), waiting: vec![], unknown: vec![], steps: Default::default(), marks: Default::default(), names: Default::default(), mark: 0, imported: Default::default() }
    }
    pub fn is_done(&self) -> bool {
        self.sites.is_empty() && self.waiting.is_empty() && self.unknown.is_empty()
    }
    pub fn prepare(&mut self, world: &World) {
        self.steps.clear();
        if !self.sites.iter().any(|s| matches!(s, Site::Attributes(_))) {
            return;
        }
        let ast = &world.asts[self.file as usize];
        let mut replaced: Vec<(TokenRange, ItemId)> = vec![];
        for s in std::mem::take(&mut self.sites) {
            let Site::Attributes(item) = s else {
                self.sites.push(s);
                continue;
            };
            let of_item = &ast.attrs[ast.items[item].attrs];
            let named = of_item.iter().enumerate().filter(|(_, a)| !a.applied && !is_of_the_language(a.name.sym));
            let steps: Vec<Step> = named.filter_map(|(i, a)| world.find_attribute(ModId(self.file), a.name.sym).map(|with| Step { attribute: i, with, replaces: world.returns_an_item(with) })).collect();
            if steps.is_empty() {
                self.unknown.push(Unknown { site: s, diag: None, wanted: None });
                continue;
            }
            if steps.iter().any(|s| s.replaces) {
                replaced.push((ast.items[item].tokens, item));
            }
            self.steps.insert(item, steps);
            self.sites.push(s);
        }
        if replaced.is_empty() {
            return;
        }
        replaced.sort_by_key(|r| (r.0.start, std::cmp::Reverse(r.0.end)));
        let mut outermost: Vec<(TokenRange, ItemId)> = vec![];
        for r in replaced {
            if outermost.last().is_none_or(|o| o.0.end <= r.0.start) {
                outermost.push(r);
            }
        }
        let stays = |s: &Site| {
            let at = s.token(ast);
            let i = outermost.partition_point(|o| o.0.start <= at);
            i == 0 || at >= outermost[i - 1].0.end || *s == Site::Attributes(outermost[i - 1].1)
        };
        self.sites.retain(stays);
        self.waiting.retain(stays);
        self.unknown.retain(|u| stays(&u.site));
    }
}

fn find_sites(ast: &Ast, from: &Sizes) -> Vec<Site> {
    let mut out = vec![];
    for (i, it) in ast.items.raw.iter().enumerate().skip(from.items) {
        let id = ItemId(i as u32);
        if matches!(it.kind, ItemKind::MacroCall { .. }) {
            out.push(Site::Item(id));
        }
        if matches!(it.kind, ItemKind::Test { params, .. } if !params.is_empty()) {
            out.push(Site::Fuzzed(id));
        }
        for a in &ast.attrs[it.attrs] {
            if a.name.sym == sym::DERIVE {
                out.extend(ast.expr_lists[a.args].iter().map(|e| Site::Derive(id, *e)));
            }
            if a.name.sym == sym::SAMPLED && matches!(it.kind, ItemKind::Law { .. }) {
                out.push(Site::Sampled(id, a.name.span));
            }
        }
        if has_own_attributes(ast, id) {
            out.push(Site::Attributes(id));
        }
    }
    let exprs = ast.exprs.raw.iter().enumerate().skip(from.exprs);
    out.extend(exprs.filter(|(_, e)| matches!(e.kind, ExprKind::MacroCall { .. })).map(|(i, _)| Site::Expr(ExprId(i as u32))));
    let pats = ast.pats.raw.iter().enumerate().skip(from.pats);
    out.extend(pats.filter(|(_, e)| matches!(e.kind, PatKind::MacroCall { .. })).map(|(i, _)| Site::Pat(PatId(i as u32))));
    let tys = ast.tys.raw.iter().enumerate().skip(from.tys);
    out.extend(tys.filter(|(_, e)| matches!(e.kind, TyKind::MacroCall { .. })).map(|(i, _)| Site::Ty(TyId(i as u32))));
    out
}

pub fn silence(ast: &mut Ast, site: Site) {
    match site {
        Site::Expr(e) => ast.exprs[e].kind = ExprKind::Error,
        Site::Pat(p) => ast.pats[p].kind = PatKind::Error,
        Site::Ty(t) => ast.tys[t].kind = TyKind::Error,
        Site::Item(i) | Site::Fuzzed(i) => ast.items[i].kind = ItemKind::Error,
        Site::Attributes(i) => {
            let attrs = ast.items[i].attrs;
            ast.attrs.raw[attrs.start as usize..][..attrs.len as usize].iter_mut().for_each(|a| {
                a.refused |= !a.applied && !is_of_the_language(a.name.sym);
                a.applied = true;
            });
        }
        Site::Derive(..) | Site::Sampled(..) => {}
    }
}

fn has_own_attributes(ast: &Ast, item: ItemId) -> bool {
    ast.attrs[ast.items[item].attrs].iter().any(|a| !a.applied && !is_of_the_language(a.name.sym))
}

pub struct Outcome {
    pub made: Vec<Fragment>,
    pub made_macros: bool,
    pub lost_items: bool,
    pub is_special: bool,
    pub takes_from_afar: bool,
    pub state: FileState,
    pub diags: Vec<Diag>,
    pub expansions: Vec<Expansion>,
}

pub fn snake(s: &str) -> String {
    let mut out = String::new();
    let mut lower = false;
    for c in s.chars() {
        if c.is_ascii_uppercase() && lower {
            out.push('_');
        }
        lower = !c.is_ascii_uppercase();
        out.push(c.to_ascii_lowercase());
    }
    out
}

pub fn called(ast: &Ast) -> Vec<Symbol> {
    let mut out = vec![];
    for s in &ast.sites {
        let at = *s as usize;
        if ast.tokens[at].kind != TokenKind::At {
            out.extend(at.checked_sub(1).map(|i| &ast.tokens[i]).filter(|t| t.kind == TokenKind::Ident).map(|t| t.sym()));
            continue;
        }
        let args = &ast.tokens[(at + 2).min(ast.tokens.len())..];
        let path = ast.tokens[at + 1..].iter().take_while(|t| matches!(t.kind, TokenKind::Ident | TokenKind::Dot)).filter(|t| t.kind == TokenKind::Ident);
        out.extend(path.map(|t| t.sym()).filter(|n| !is_of_the_language(*n)));
        if ast.tokens.get(at + 1).is_some_and(|t| t.kind == TokenKind::Ident && t.sym() == sym::DERIVE) {
            let names = args.iter().take_while(|t| t.kind != TokenKind::RParen).filter(|t| t.kind == TokenKind::Ident);
            out.extend(names.flat_map(|t| [t.sym(), Symbol::intern(&format!("derive_{}", snake(t.sym().as_str())))]));
        }
    }
    out
}

impl Evaluator<'_> {
    pub fn problem(&mut self, c: Ctl, what: &str, site: Span) -> Diag {
        let mut d = self.problem_at(c, what, site);
        if d.span.lo >= QUOTED {
            d.span = site;
        }
        d.labels.retain_mut(|(at, _)| {
            (at.lo, at.hi) = (at.lo & !QUOTED, at.hi & !QUOTED);
            !at.is_none()
        });
        d
    }
    fn problem_at(&mut self, c: Ctl, what: &str, site: Span) -> Diag {
        if c == Ctl::Fail {
            let e = self.take_carry();
            if let Value::Struct(r) = &e
                && r.adt == AdtId::ERROR
                && let [Value::Str(msg), Value::Span(at)] = &r.fields[..]
            {
                let at = if at.is_none() { site } else { *at };
                return Diag::error("E0311", at, msg.as_str());
            }
            let shown = self.debug(&e);
            return Diag::error("E0311", site, format!("{what} failed: {shown}"));
        }
        match self.trap.take() {
            Some(t) if t.code != "E0310" => Diag { span: if t.span.is_none() { site } else { t.span }, ..t },
            Some(t) => {
                let d = Diag::error("E0310", site, format!("{what} stopped: {}", t.msg));
                if t.span.is_none() { d } else { d.label(t.span, "while running this") }
            }
            None => Diag::error("E0310", site, format!("{what} left its body with `break` or `continue`")),
        }
    }
    fn result_code(&mut self, v: Value) -> R<Code> {
        let v = self.unwrapped(v)?;
        self.to_code(&v)
    }
    fn run_macro(&mut self, r: ItemRef, input: Value) -> R<Code> {
        self.maker = self.world.item(r).name.span.lo;
        let f = self.function(r);
        let input = if let Value::Tokens(t) = input { Value::Tokens(taken(t, f.module)) } else { input };
        let v = self.call(&f, vec![input])?;
        self.result_code(v)
    }

    fn run_attributes(&mut self, ast: &Ast, item: ItemRef, steps: &[Step]) -> Result<(Option<Rc<ItemInfo>>, Vec<Code>), Stopped> {
        let mut now = self.item_value(item, self.world.impl_of(item));
        let mut added = vec![];
        let mut replaced = false;
        let is_shared = |s: &&Step| self.world.sm.packages.number_of(&self.world.module_of(s.with).name).is_some();
        self.maker = steps.iter().find(is_shared).or(steps.last()).map_or(0, |s| self.world.item(s.with).name.span.lo);
        for step in steps {
            let attribute = ast.attrs[ast.items[item.item].attrs][step.attribute];
            let name = base_name(attribute.name.sym);
            if now.attribute(name.rsplit_once('.').map_or(name, |p| p.1)).next().is_none() {
                continue;
            }
            self.site = attribute.span;
            let end = ast.tokens.get(attribute.arguments.end as usize).filter(|_| attribute.arguments != TokenRange::default()).map_or(attribute.span, |t| t.span());
            let f = self.function(step.with);
            let args = Value::Tokens(taken(input(&ast.tokens, attribute.arguments, end), f.module));
            let given = Value::Item(now.clone());
            let made = self.on_its_own(|ev| {
                let v = ev.call(&f, vec![args, given])?;
                ev.unwrapped(v)
            });
            let failed = |ev: &mut Self, c: Ctl| match c {
                Ctl::Later => Stopped::Later,
                Ctl::Unknown => Stopped::Unknown(ev.problem(c, &format!("`@{name}`"), attribute.span)),
                c => Stopped::Failed(ev.problem(c, &format!("`@{name}`"), attribute.span)),
            };
            match made {
                Ok(Value::Item(new)) => {
                    if let Some(lost) = self.lost_contract(&now, &new) {
                        return Err(Stopped::Failed(Diag::error("E0317", attribute.span, format!("`@{name}` loses {lost}")).note("a macro keeps the contracts of what it changes, or gives them up in words with `item.without_contracts()`")));
                    }
                    replaced = true;
                    now = new;
                }
                Ok(v) if step.replaces => return Err(Stopped::Failed(Diag::error("E0310", attribute.span, format!("`@{name}` says that it returns an `Item`, but it returned {}", v.describe())))),
                Ok(v) => added.push(self.to_code(&v).map_err(|c| failed(self, c))?),
                Err(c) => return Err(failed(self, c)),
            }
        }
        Ok((replaced.then_some(now), added))
    }
    pub fn unwrapped(&mut self, v: Value) -> R<Value> {
        match v {
            Value::Enum(e) if e.adt == AdtId::RESULT => {
                let p = e.fields.map_or(Value::Unit, |p| p[0].clone());
                if e.name == sym::OK { Ok(p) } else { self.fail_with(p) }
            }
            v => Ok(v),
        }
    }

    pub fn expand_inside(&mut self, module: ModId, name: Symbol, toks: &[Token], span: Span) -> R<Vec<Token>> {
        let Some(r) = self.world.find_macro(module, name) else {
            return self.trapped(format!("there is no macro `{}` here", base_name(name))).map_err(|_: Ctl| Ctl::Unknown);
        };
        if self.compiling.contains(&r) {
            return self.trapped(format!("`{}!` is used in its own body, which is expanded before the macro can run", base_name(name)));
        }
        if self.nesting >= MAX_DEPTH {
            return self.trapped(format!("macros used by macros nest more than {MAX_DEPTH} levels deep"));
        }
        self.nesting += 1;
        let saved = std::mem::take(&mut self.mark_cache);
        let inside = self.next_inside();
        let mark = std::mem::replace(&mut self.mark, inside);
        let range = TokenRange { start: 0, end: toks.len() as u32 };
        let mut tokens = toks.to_vec();
        token::link_brackets(&mut tokens, 0..toks.len());
        let out = self.on_its_own(|ev| ev.run_macro(r, Value::Tokens(input(&tokens, range, span))));
        self.mark = mark;
        self.mark_cache = saved;
        self.nesting -= 1;
        match out {
            Ok(c) => Ok(self.flatten(&c)),
            Err(Ctl::Unknown) => Err(Ctl::Unknown),
            Err(c) => {
                let d = self.problem(c, &format!("`{}!`", base_name(name)), span);
                self.where_ = d.span;
                self.trapped(d.msg)
            }
        }
    }
}

enum Stopped {
    Later,
    Unknown(Diag),
    Failed(Diag),
}

pub struct Made {
    replaces: Option<usize>,
    site: Site,
    piece: Fragment,
    marks: MarkMap,
}

#[derive(Default)]
pub struct Batch {
    made: Vec<Made>,
    waiting: Vec<Site>,
    unknown: Vec<Unknown>,
    failed: Vec<Site>,
    diags: Vec<(usize, Diag)>,
}

impl Batch {
    pub fn size(&self) -> usize {
        self.made.iter().map(|m| m.piece.tokens.len() + 1).sum()
    }
}

#[derive(Default)]
pub struct Runaway {
    first: Mutex<FxHashMap<ItemRef, usize>>,
    is_noted: AtomicBool,
}

impl Runaway {
    pub fn is_noted(&self) -> bool {
        self.is_noted.load(Ordering::Relaxed)
    }
    fn is_before(&self, state: &FileState, site: usize, at: usize, world: &World) -> bool {
        self.is_noted() && maker_of(world, state, state.sites[site]).is_some_and(|by| self.first.lock().unwrap().get(&by).is_some_and(|first| *first < at))
    }
    fn note(&self, by: Option<ItemRef>, at: usize) {
        let Some(by) = by else { return };
        self.first.lock().unwrap().entry(by).and_modify(|first| *first = at.min(*first)).or_insert(at);
        self.is_noted.store(true, Ordering::Relaxed);
    }
}

fn maker_of(world: &World, state: &FileState, site: Site) -> Option<ItemRef> {
    let ast = &world.asts[state.file as usize];
    let here = ModId(state.file);
    let names = |p: Path| ast.segs[p.segs].iter().map(|s| s.name.sym).collect::<Vec<_>>();
    if let Some((path, _)) = site.call(ast) {
        let segs = names(path);
        return if let [name] = segs[..] { world.find_macro(here, name) } else { world.macro_at(here, &segs) };
    }
    match site {
        Site::Attributes(item) => state.steps.get(&item)?.last().map(|s| s.with),
        Site::Derive(_, e) => {
            let ExprKind::Path(p) = ast.exprs[e].kind else { return None };
            let segs = names(p);
            find_derive(world, here, &segs, derives(*segs.last()?))
        }
        _ => None,
    }
}

fn derives(name: Symbol) -> Symbol {
    Symbol::intern(&format!("derive_{}", snake(base_name(name))))
}

pub fn evaluate(ev: &mut Evaluator, state: &FileState, range: std::ops::Range<usize>, o: &Options, first: usize, runaway: &Runaway) -> Batch {
    let world = ev.world;
    let old = &world.asts[state.file as usize];
    let here = ModId(state.file);
    let mut diags = vec![];
    let mut made = Vec::with_capacity(range.len());
    let (mut waiting, mut unknown, mut failed) = (vec![], vec![], vec![]);
    for i in range {
        let site = state.sites[i];
        if runaway.is_before(state, i, first + i, world) {
            failed.push(site);
            continue;
        }
        let span = site.span(old);
        ev.begin(&Limits { fuel: o.fuel, memory: o.memory }, state.mark + i as u32, here, span);
        let (by, what, run) = match site.call(old) {
            Some((path, tokens)) => {
                let segs: Vec<Symbol> = old.segs[path.segs].iter().map(|s| s.name.sym).collect();
                let name = segs[segs.len() - 1];
                let found = if segs.len() == 1 { world.find_macro(here, name) } else { world.macro_at(here, &segs) };
                let shown = base_name(name);
                let Some(r) = found else {
                    let d = Diag::error("E0314", path.span, format!("there is no macro `{shown}` in scope")).note(format!("macros are declared with `macro {shown}(input: Tokens) -> Code` and imported with `use`"));
                    unknown.push(Unknown { site, diag: Some(d), wanted: Some(Wanted::Macro(Symbol::intern(shown))) });
                    continue;
                };
                if world.takes_an_item(r) {
                    diags.push((i, Diag::error("E0314", path.span, format!("`{shown}` is an attribute: write `@{shown}` above the item it is for"))));
                    failed.push(site);
                    continue;
                }
                let end = old.tokens.get(tokens.end as usize).map_or(span, |t| t.span());
                (name, format!("`{shown}!`"), ev.run_macro(r, Value::Tokens(input(&old.tokens, tokens, end))))
            }
            None if let Site::Sampled(item, _) = site => {
                let of = Symbol::intern("sampled");
                let Some(r) = world.module_named("std.sample").and_then(|m| world.module(m).items.get(&of)) else { continue };
                let it = &old.items[item];
                let name = it.tokens.range().find(|i| old.tokens[*i].span() == it.name.span).unwrap_or(it.tokens.start as usize);
                let tokens = TokenRange { start: name as u32, end: it.tokens.end };
                (Symbol::intern("@sampled"), "`@sampled`".to_string(), ev.run_macro(*r, Value::Tokens(input(&old.tokens, tokens, it.span))))
            }
            None if let Site::Fuzzed(item) = site => {
                let of = Symbol::intern("fuzzed");
                let Some(r) = world.module_named("std.fuzz").and_then(|m| world.module(m).items.get(&of)) else { continue };
                let it = &old.items[item];
                (Symbol::intern("a test with parameters"), "a test with parameters".to_string(), ev.run_macro(*r, Value::Tokens(input(&old.tokens, it.tokens, it.span))))
            }
            None => {
                if let Site::Attributes(item) = site {
                    let steps = &state.steps[&item];
                    let names: Vec<&str> = steps.iter().map(|s| world.item(s.with).name.sym.as_str()).collect();
                    let by = Symbol::intern(&format!("@{}", names.join("`, `@")));
                    let of = ItemRef { file: state.file, item };
                    ev.subject = Some(of);
                    let run = ev.run_attributes(old, of, steps);
                    ev.subject = None;
                    match run {
                        Ok((now, added)) => {
                            let mut tokens = vec![];
                            let mut replaces = None;
                            let beside = now.as_ref().map(|i| i.beside.clone()).filter(|c| !c.is_empty());
                            if let Some(i) = &now {
                                tokens.extend_from_slice(&i.tokens.rc.tokens);
                                replaces = Some(tokens.len());
                            }
                            for code in added.iter().chain(&beside) {
                                let mut more = ev.flatten(code);
                                if let Some(t) = more.first_mut() {
                                    t.nl = true;
                                }
                                tokens.extend(more);
                            }
                            let n = tokens.len();
                            token::link_brackets(&mut tokens, 0..n);
                            made.push(Made { replaces, site, piece: Fragment { start: 0, site: span, by, maker: ev.maker, tokens: dream_base::source::Tokens::Open(tokens) }, marks: std::mem::take(&mut ev.marks) });
                        }
                        Err(Stopped::Later) => waiting.push(site),
                        Err(Stopped::Unknown(d)) => unknown.push(Unknown { site, diag: Some(d), wanted: None }),
                        Err(Stopped::Failed(d)) => {
                            if ev.is_exhausted() {
                                runaway.note(maker_of(world, state, site), first + i);
                            }
                            diags.push((i, d));
                            failed.push(site);
                        }
                    }
                    continue;
                }
                let Site::Derive(item, e) = site else { continue };
                let ExprKind::Path(p) = old.exprs[e].kind else {
                    diags.push((i, Diag::error("E0314", span, "`@derive` takes names, as in `@derive(Eq, Json)`")));
                    continue;
                };
                let segs: Vec<Symbol> = old.segs[p.segs].iter().map(|s| s.name.sym).collect();
                let shown = base_name(segs[segs.len() - 1]);
                if !matches!(old.items[item].kind, ItemKind::Struct { .. } | ItemKind::Enum { .. }) {
                    diags.push((i, Diag::error("E0314", span, "`@derive` works on structs and enums")));
                    continue;
                }
                let name = derives(segs[segs.len() - 1]);
                let Some(r) = find_derive(world, here, &segs, name) else {
                    if let Some(d) = foreign_derive(old, old.exprs[e].span, shown) {
                        diags.push((i, d));
                        continue;
                    }
                    let d = Diag::error("E0314", span, format!("`{shown}` cannot be derived: there is no `{name}` in scope"));
                    unknown.push(Unknown { site, diag: Some(d), wanted: Some(Wanted::Derive { name: Symbol::intern(shown), by: name }) });
                    continue;
                };
                let of = ItemRef { file: state.file, item };
                let t = ev.type_value(of);
                ev.subject = Some(of);
                (Symbol::intern(&format!("@derive({shown})")), format!("deriving `{shown}`"), ev.run_macro(r, t))
            }
        };
        ev.subject = None;
        match run {
            Ok(code) => made.push(Made { replaces: None, site, piece: Fragment { start: 0, site: span, by, maker: ev.maker, tokens: dream_base::source::Tokens::Open(ev.flatten(&code)) }, marks: std::mem::take(&mut ev.marks) }),
            Err(Ctl::Later) => waiting.push(site),
            Err(Ctl::Unknown) => unknown.push(Unknown { site, diag: Some(ev.problem(Ctl::Unknown, &what, span)), wanted: None }),
            Err(c) => {
                if ev.is_exhausted() {
                    runaway.note(maker_of(world, state, site), first + i);
                }
                diags.push((i, ev.problem(c, &what, span)));
                failed.push(site);
            }
        }
    }
    Batch { made, waiting, unknown, failed, diags }
}

pub fn without_later(batch: Batch, world: &World, state: &FileState, range: std::ops::Range<usize>, first: usize, runaway: &Runaway) -> Batch {
    if !runaway.is_noted() {
        return batch;
    }
    let later: Vec<usize> = range.filter(|i| runaway.is_before(state, *i, first + i, world)).collect();
    let sites: Vec<Site> = later.iter().map(|i| state.sites[*i]).collect();
    let Batch { mut made, mut waiting, mut unknown, mut failed, mut diags } = batch;
    made.retain(|m| !sites.contains(&m.site));
    waiting.retain(|s| !sites.contains(s));
    unknown.retain(|u| !sites.contains(&u.site));
    failed.retain(|s| !sites.contains(s));
    diags.retain(|(i, _)| !later.contains(i));
    failed.extend(sites);
    Batch { made, waiting, unknown, failed, diags }
}

const SAMPLE: usize = 64;

enum Parsed {
    Statements(Range<Stmt>, ExprId),
    Expr(ExprId),
    Pat(PatId),
    Ty(TyId),
    Items(Vec<ItemId>, TokenRange),
    Nothing,
}
impl Parsed {
    fn moved(self, by: &Offsets) -> Parsed {
        match self {
            Parsed::Statements(all, tail) => Parsed::Statements(all.moved(by), tail.moved(by)),
            Parsed::Expr(e) => Parsed::Expr(e.moved(by)),
            Parsed::Pat(p) => Parsed::Pat(p.moved(by)),
            Parsed::Ty(t) => Parsed::Ty(t.moved(by)),
            Parsed::Items(all, piece) => Parsed::Items(all.into_iter().map(|i| i.moved(by)).collect(), piece.moved(by)),
            Parsed::Nothing => Parsed::Nothing,
        }
    }
}

pub struct Prepared {
    pub state: FileState,
    made: Vec<Made>,
    parsed: Vec<Parsed>,
    ast: Ast,
    failed: Vec<Site>,
    diags: Vec<Diag>,
    said: Vec<(usize, Diag)>,
}

pub fn prepare(world: &World, mut state: FileState, batches: Vec<Batch>, first_position: u32) -> Prepared {
    let old = &world.asts[state.file as usize];
    let mut diags = vec![];
    let mut made = Vec::with_capacity(state.sites.len());
    let mut position = first_position;
    let mut failed = vec![];
    for b in batches {
        for mut m in b.made {
            m.piece.start = position;
            position += m.piece.tokens.len() as u32 + 1;
            made.push(m);
        }
        diags.extend(b.diags.into_iter().map(|d| d.1));
        state.waiting.extend(b.waiting);
        state.unknown.extend(b.unknown);
        failed.extend(b.failed);
    }
    state.mark += state.sites.len() as u32;
    state.sites = vec![];

    let in_statement: FxHashSet<ExprId> = if made.iter().any(|m| matches!(m.site, Site::Expr(_))) {
        old.stmts.raw.iter().filter_map(|s| if let StmtKind::Expr(e) = s.kind { Some(e) } else { None }).collect()
    } else {
        Default::default()
    };
    let mut p = Pieces { ast: old.beside(), world, state: &mut state, before: &diags, said: vec![], at: 0 };
    let from = Sizes::of(&p.ast);
    let mut parsed = Vec::with_capacity(made.len());
    for (i, m) in made.iter().enumerate() {
        if i == SAMPLE {
            from.reserve(&mut p.ast, made[i..].iter().map(|m| m.piece.tokens.len()).sum());
        }
        p.at = i;
        let found = p.read(m, matches!(m.site, Site::Expr(e) if in_statement.contains(&e)));
        parsed.push(found.unwrap_or(Parsed::Nothing));
    }
    let Pieces { mut ast, said, .. } = p;
    ast.speaks_c &= !world.module(ModId(state.file)).name.starts_with("std.");
    Prepared { state, made, parsed, ast, failed, diags, said }
}

pub fn attach(ast: &mut Ast, p: Prepared, depth: u32, o: &Options) -> Outcome {
    let Prepared { mut state, made, parsed, ast: pieces, failed, mut diags, said } = p;
    let from = Sizes::of(ast);
    for (item, steps) in std::mem::take(&mut state.steps) {
        if state.waiting.contains(&Site::Attributes(item)) {
            continue;
        }
        let start = ast.items[item].attrs.start as usize;
        let refused = failed.contains(&Site::Attributes(item));
        steps.iter().for_each(|s| {
            let a = &mut ast.attrs.raw[start + s.attribute];
            (a.applied, a.refused) = (true, refused);
        });
    }
    failed.iter().for_each(|s| silence(ast, *s));
    let mut lost_items = failed.iter().any(|s| s.may_make_macros());
    let by = ast.append(pieces);
    let mut said = said.into_iter().peekable();
    let mut b = Builder { ast, diags: &mut diags, stmts: Default::default(), items: Default::default(), again: vec![], derived: Default::default(), grown_members: false };
    for (i, (m, parsed)) in made.iter().zip(parsed).enumerate() {
        let before = b.diags.len();
        while let Some((_, d)) = said.next_if(|s| s.0 == i) {
            b.diags.push(d);
        }
        b.place(m, parsed.moved(&by));
        lost_items |= b.diags.len() > before && m.site.may_make_macros();
    }
    b.finish();
    let again = std::mem::take(&mut b.again);
    import_items(ast, &state.names, &mut state.imported);
    state.sites = again;
    state.sites.extend(find_sites(ast, &from));
    if !state.is_done() {
        state.marks.extend(made.iter().flat_map(|m| &m.marks).map(|(s, origin)| (*s, *origin)));
    }
    let made: Vec<Fragment> = made.into_iter().map(|m| m.piece).filter(|p| !p.tokens.is_empty()).collect();
    let expansions = if o.record { made.iter().map(|p| Expansion { name: Symbol::intern(base_name(p.by)), file: ast.file.0, site: p.site, depth, tokens: p.tokens.to_vec() }).collect() } else { vec![] };
    let new = &ast.items.raw[from.items..];
    let made_macros = new.iter().any(|i| matches!(i.kind, ItemKind::Fn(f) if matches!(f.flavor, FnFlavor::Macro | FnFlavor::Comptime)));
    let takes_from_afar = new.iter().any(|i| i.name.sym.as_str().contains('#'));
    Outcome { made, made_macros, lost_items, is_special: made_macros, takes_from_afar, state, diags, expansions }
}

fn find_derive(world: &World, here: ModId, segs: &[Symbol], name: Symbol) -> Option<ItemRef> {
    let is_fn = |d: Option<Def>| match d {
        Some(Def::Item(r)) if matches!(world.item(r).kind, ItemKind::Fn(_)) => Some(r),
        _ => None,
    };
    is_fn(world.lookup(here, name)).or_else(|| {
        let Some(Def::Item(t)) = world.resolve_path(here, segs) else { return None };
        let beside = |m: &Module| m.items.get(&name).and_then(|r| is_fn(Some(Def::Item(*r))));
        beside(world.module_of(t)).or_else(|| beside(world.module(world.module_it_is_taken_from(here, segs)?)))
    })
}

struct Pieces<'b, 'w> {
    ast: Ast,
    world: &'b World<'w>,
    state: &'b mut FileState,
    before: &'b [Diag],
    said: Vec<(usize, Diag)>,
    at: usize,
}

impl Pieces<'_, '_> {
    fn read(&mut self, m: &Made, in_statement: bool) -> Option<Parsed> {
        let start = self.ast.tokens.len() as u32;
        Some(match m.site {
            Site::Expr(_) if in_statement => {
                let (list, tail) = self.parse(m, |p| p.stmts_until(TokenKind::Eof))?;
                Parsed::Statements(list, tail)
            }
            Site::Expr(_) => Parsed::Expr(self.parse(m, |p| p.block_contents())?),
            Site::Pat(_) => Parsed::Pat(self.parse(m, |p| p.pattern())?.ok()?),
            Site::Ty(_) => Parsed::Ty(self.parse(m, |p| p.ty())?.ok()?),
            _ => Parsed::Items(self.parse(m, |p| p.root_items())?, TokenRange { start, end: start + m.piece.tokens.len() as u32 }),
        })
    }
    fn say(&mut self, d: Diag) {
        self.said.push((self.at, d));
    }
    fn parse<T>(&mut self, m: &Made, f: impl FnOnce(&mut dream_parse::Parser) -> T) -> Option<T> {
        let from = Sizes::of(&self.ast);
        let first = self.ast.tokens.len();
        let (r, problems) = dream_parse::parse_fragment(&mut self.ast, &m.piece.tokens, Some(m.piece.start), m.piece.site, |p| {
            let r = f(p);
            (r, p.at_end(), p.position())
        });
        let what = m.piece.maker();
        if let Some(d) = problems.into_iter().next() {
            let at = if d.span.is_none() { m.piece.site } else { d.span };
            let mut out = Diag::error("E0315", at, format!("the code made by {what} does not parse: {}", d.msg));
            out.notes = d.notes;
            self.say(out);
            return None;
        }
        if !r.1 {
            let place = match m.site {
                Site::Expr(_) => "an expression",
                Site::Pat(_) => "a pattern",
                Site::Ty(_) => "a type",
                _ => "items",
            };
            let at = self.ast.tokens.get(r.2.max(first)).map_or(m.piece.site, |t| t.span());
            self.say(Diag::error("E0315", at, format!("the code made by {what} is not {place}")));
            return None;
        }
        let mut s = Settler { world: self.world, marks: Marks { here: &m.marks, before: &self.state.marks }, names: &mut self.state.names, call: ModId(self.state.file), site: m.piece.site, diags: vec![] };
        s.run(&mut self.ast, &from);
        for d in std::mem::take(&mut s.diags) {
            if !self.before.iter().chain(self.said.iter().map(|s| &s.1)).any(|x| x.msg == d.msg && x.span == d.span) {
                self.say(d);
            }
        }
        Some(r.0)
    }
}

struct Builder<'b> {
    ast: &'b mut Ast,
    diags: &'b mut Vec<Diag>,
    stmts: FxHashMap<ExprId, Vec<Stmt>>,
    items: FxHashMap<ItemId, Vec<ItemId>>,
    derived: FxHashMap<ItemId, Vec<ItemId>>,
    again: Vec<Site>,
    grown_members: bool,
}

impl Builder<'_> {
    fn place(&mut self, m: &Made, parsed: Parsed) {
        match (m.site, parsed) {
            (site, Parsed::Nothing) => silence(self.ast, site),
            (Site::Expr(e), Parsed::Statements(list, tail)) => {
                let mut stmts = self.ast.stmts[list].to_vec();
                if tail.is_some() {
                    stmts.push(Stmt { kind: StmtKind::Expr(tail), span: self.ast.exprs[tail].span });
                }
                self.stmts.insert(e, stmts);
            }
            (Site::Expr(e), Parsed::Expr(root)) => {
                self.ast.exprs[e] = self.ast.exprs[root];
                self.ast.exprs[root].kind = ExprKind::Error;
                if matches!(self.ast.exprs[e].kind, ExprKind::MacroCall { .. }) {
                    self.again.push(m.site);
                }
            }
            (Site::Pat(id), Parsed::Pat(root)) => {
                self.ast.pats[id] = self.ast.pats[root];
                self.ast.pats[root].kind = PatKind::Error;
                if matches!(self.ast.pats[id].kind, PatKind::MacroCall { .. }) {
                    self.again.push(m.site);
                }
            }
            (Site::Ty(id), Parsed::Ty(root)) => {
                self.ast.tys[id] = self.ast.tys[root];
                self.ast.tys[root].kind = TyKind::Error;
                if matches!(self.ast.tys[id].kind, TyKind::MacroCall { .. }) {
                    self.again.push(m.site);
                }
            }
            (Site::Item(i) | Site::Fuzzed(i), Parsed::Items(items, _)) => _ = self.items.insert(i, items),
            (Site::Derive(i, _) | Site::Sampled(i, _), Parsed::Items(items, _)) => {
                for n in &items {
                    self.generalize(*n, i);
                }
                self.derived.entry(i).or_default().extend(items);
            }
            (Site::Attributes(i), Parsed::Items(mut items, piece)) => {
                if let Some(len) = m.replaces {
                    let end = piece.start + len as u32;
                    let whole = items.first().is_some_and(|n| self.ast.items[*n].tokens.end <= end) && items.get(1).is_none_or(|n| self.ast.items[*n].tokens.start >= end);
                    if !whole {
                        self.diags.push(Diag::error("E0315", m.piece.site, format!("the item made by {} is not one item", m.piece.maker())));
                        return;
                    }
                    self.replace_item(i, items.remove(0));
                }
                if !items.is_empty() {
                    items.iter().for_each(|n| self.generalize(*n, i));
                    self.grown_members = true;
                    self.derived.entry(i).or_default().extend(items);
                }
            }
            _ => unreachable!("each site is read as what stands there"),
        }
    }
    fn replace_item(&mut self, old: ItemId, new: ItemId) {
        let before = self.ast.items[old];
        let inside = |t: TokenRange| t.start >= before.tokens.start && t.end <= before.tokens.end;
        for k in 0..self.ast.stmts.raw.len() {
            if let StmtKind::Item(i) = self.ast.stmts.raw[k].kind
                && i != old
                && inside(self.ast.items[i].tokens)
            {
                self.ast.stmts.raw[k].kind = StmtKind::Expr(ExprId::NONE);
            }
        }
        let applied: Vec<Symbol> = self.ast.attrs[before.attrs].iter().filter(|a| a.applied).map(|a| a.name.sym).collect();
        let made = self.ast.items[new];
        for a in &mut self.ast.attrs.raw[made.attrs.start as usize..][..made.attrs.len as usize] {
            a.applied |= applied.contains(&a.name.sym);
        }
        self.ast.items[old] = Item { span: before.span, ..made };
        self.ast.items[new] = Item { kind: ItemKind::Error, attrs: Range::EMPTY, tokens: TokenRange::default(), ..made };
        for a in &self.ast.attrs[made.attrs] {
            if a.name.sym == sym::DERIVE {
                self.again.extend(self.ast.expr_lists[a.args].iter().map(|e| Site::Derive(old, *e)));
            }
        }
        if has_own_attributes(self.ast, old) {
            self.again.push(Site::Attributes(old));
        }
    }
    fn generalize(&mut self, made: ItemId, source: ItemId) {
        let (ItemKind::Struct { generics: g, .. } | ItemKind::Enum { generics: g, .. }) = self.ast.items[source].kind else { return };
        let ItemKind::Impl { generics, of, ty, items } = self.ast.items[made].kind else { return };
        if g.params.is_empty() {
            return;
        }
        let TyKind::Path(p) = self.ast.tys[ty].kind else { return };
        if self.ast.segs[p.segs].last().unwrap().name.sym != self.ast.items[source].name.sym {
            return;
        }
        let declared = self.ast.generic_params[g.params].to_vec();
        let names_them = !generics.params.is_empty();
        let mut params = if names_them { self.ast.generic_params[generics.params].to_vec() } else { declared.clone() };
        for p in &mut params {
            if names_them {
                let Some(d) = declared.iter().find(|d| d.name.sym == p.name.sym) else { continue };
                if p.bounds.is_empty() && p.const_ty.is_none() {
                    (p.bounds, p.const_ty) = (d.bounds, d.const_ty);
                }
            } else if p.const_ty.is_none() && of.is_some() {
                let bounds: Vec<TyId> = self.ast.ty_lists[p.bounds].iter().copied().chain([of]).collect();
                p.bounds = self.ast.ty_lists.extend(bounds);
            }
        }
        let params = self.ast.generic_params.extend(params);
        let generics = Generics { params, wheres: if generics.wheres.is_empty() { g.wheres } else { generics.wheres } };
        self.ast.items[made].kind = ItemKind::Impl { generics, of, ty, items };
    }

    fn finish(&mut self) {
        if !self.stmts.is_empty() || !self.derived.is_empty() {
            self.finish_statements();
        }
        if self.items.is_empty() && self.derived.is_empty() {
            return;
        }
        let mut root = Vec::with_capacity(self.ast.root.len() + self.items.len());
        for i in std::mem::take(&mut self.ast.root) {
            match self.items.get(&i) {
                Some(v) => root.extend(v),
                None => root.push(i),
            }
            root.extend(self.derived.get(&i).into_iter().flatten());
        }
        self.ast.root = root;
        let known: FxHashSet<ItemId> = self.items.keys().copied().collect();
        if known.is_empty() && !self.grown_members {
            return;
        }
        for k in 0..self.ast.items.len() {
            let mut kind = self.ast.items.raw[k].kind;
            let (ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) = &mut kind else { continue };
            if !self.ast.item_lists[*items].iter().any(|i| known.contains(i) || self.derived.contains_key(i)) {
                continue;
            }
            let list: Vec<ItemId> = self.ast.item_lists[*items].iter().flat_map(|i| {
                let made = self.items.get(i).cloned().unwrap_or_else(|| vec![*i]);
                made.into_iter().chain(self.derived.get(i).into_iter().flatten().copied())
            }).collect();
            *items = self.ast.item_lists.extend(list);
            self.ast.items.raw[k].kind = kind;
        }
    }
    fn finish_statements(&mut self) {
        let wanted = |b: &Self, s: &Stmt| match s.kind {
            StmtKind::Expr(e) => b.stmts.contains_key(&e),
            StmtKind::Item(i) => b.derived.contains_key(&i),
            _ => false,
        };
        for k in 0..self.ast.exprs.len() {
            let ExprKind::Block { stmts, tail } = self.ast.exprs.raw[k].kind else { continue };
            if !self.ast.stmts[stmts].iter().any(|s| wanted(self, s)) {
                continue;
            }
            let new = self.spread(stmts);
            self.ast.exprs.raw[k].kind = ExprKind::Block { stmts: new, tail };
        }
    }
    fn spread(&mut self, stmts: Range<Stmt>) -> Range<Stmt> {
        let mut out = vec![];
        for s in &self.ast.stmts[stmts] {
            match s.kind {
                StmtKind::Expr(e) if self.stmts.contains_key(&e) => out.extend(self.stmts[&e].iter().copied()),
                StmtKind::Item(i) if self.derived.contains_key(&i) => {
                    out.push(*s);
                    out.extend(self.derived[&i].iter().map(|i| Stmt { kind: StmtKind::Item(*i), span: s.span }));
                }
                _ => out.push(*s),
            }
        }
        self.ast.stmts.extend(out)
    }
}

fn foreign_derive(ast: &Ast, at: Span, name: &str) -> Option<Diag> {
    let (instead, why) = match name {
        "Copy" => ("", "a value is copied by itself when all its fields can be copied"),
        "Owned" => ("", "the compiler knows which types borrow nothing"),
        "PartialEq" => ("Eq", "`==` comes with `Eq`"),
        "PartialOrd" => ("Ord", "`<` comes with `Ord`"),
        "Serialize" | "Deserialize" | "Codable" => ("Json", "`Json` writes and reads JSON"),
        "Hashable" => ("Hash", "the keys of a `Map` need `Eq` and `Hash`"),
        "Error" => ("", "any type can be an error; `Display` says how it is printed"),
        _ => return None,
    };
    let d = Diag::error("E0314", at, format!("`{name}` cannot be derived: {why}"));
    let i = ast.tokens.iter().position(|t| t.lo == at.lo)?;
    let kind = |i: usize| ast.tokens.get(i).map(|t| t.kind);
    let from = (0..i).rev().find(|i| kind(*i) == Some(TokenKind::LParen))?;
    let to = (i..ast.tokens.len()).find(|i| kind(*i) == Some(TokenKind::RParen))?;
    let present = ast.tokens[from..to].iter().any(|t| t.kind == TokenKind::Ident && t.sym().as_str() == instead);
    Some(if !instead.is_empty() && !present {
        d.replace(at, instead)
    } else if kind(i + 1) == Some(TokenKind::Comma) {
        d.replace(Span::new(at.lo, ast.tokens[i + 2].lo), "")
    } else if kind(i - 1) == Some(TokenKind::Comma) {
        d.replace(Span::new(ast.tokens[i - 1].lo, at.hi), "")
    } else if from >= 2 {
        d.replace(Span::new(ast.tokens[from - 2].lo, ast.tokens[to].hi), "")
    } else {
        d
    })
}
