use super::text::{Lines, Units};
use crate::analysis::Seen;
use crate::modules;
use dream_ast::ItemKind;
use dream_base::json::Json;
use dream_base::source::is_made;
use dream_base::{FxHashSet, SourceFile, SourceMap, Span};
use dream_index::{Index, Thing};
use dream_sema::uses::Meaning;
use dream_thir::{DefId, DefKind, ImplOf, Local, Program};
use std::path::Path;

const MOST_LINES: usize = 40;

pub fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}
pub fn word_around(text: &str, at: usize) -> std::ops::Range<usize> {
    let b = text.as_bytes();
    let start = (0..at).rev().take_while(|i| is_word(b[*i])).last().unwrap_or(at);
    let end = (at..b.len()).find(|i| !is_word(b[*i])).unwrap_or(b.len());
    start..end
}

pub struct Answers<'a> {
    seen: &'a Seen<'a>,
    ix: Index<'a>,
    p: &'a Program,
    sources: &'a SourceMap,
}

impl<'a> Answers<'a> {
    pub fn new(seen: &'a Seen<'a>) -> Answers<'a> {
        Answers { seen, ix: seen.index(), p: seen.known.program(), sources: seen.sources }
    }
    fn file_at(&self, at: u32) -> Option<&'a SourceFile> {
        self.sources.file_at(at).map(|f| self.sources.file(f))
    }
    fn in_program<T>(&self, at: u32, find: impl FnMut(u32) -> Option<T>) -> Option<T> {
        self.sources.unsettled_all(at).find_map(find)
    }
    fn meanings(&self, at: u32) -> Vec<Meaning> {
        let names = &self.seen.names;
        let from = names.partition_point(|n| n.0 < at);
        let mut found: Vec<Meaning> = names[from..].iter().take_while(|n| n.0 == at).map(|n| n.1).collect();
        if found.is_empty() {
            found.extend(self.in_program(at, |at| self.declared_part(at)));
        }
        found
    }
    fn declared_part(&self, at: u32) -> Option<Meaning> {
        let owner = self.ix.owner_at(at)?;
        let (ast, item) = self.ix.item(owner)?;
        let place = |fields: dream_base::List<dream_ast::FieldDecl>| ast.fields[fields].iter().position(|f| f.name.span.lo == at);
        match ast.items[item].kind {
            ItemKind::Struct { fields, .. } => Some(Meaning::Field(owner, 0, place(fields)? as u32)),
            ItemKind::Enum { variants, .. } => ast.variants[variants].iter().enumerate().find_map(|(i, v)| {
                let i = i as u32;
                if v.name.span.lo == at { Some(Meaning::Variant(owner, i)) } else { Some(Meaning::Field(owner, i, place(v.fields)? as u32)) }
            }),
            _ => None,
        }
    }
    fn local(&self, at: u32, declared: u32) -> Option<&'a Local> {
        let find = |at| self.p.body(self.ix.owner_at(at)?)?.locals.iter().find(|l| l.span.lo == declared);
        self.in_program(at, find)
    }
    fn word(&self, at: u32) -> Option<Span> {
        let file = self.file_at(at)?;
        let word = word_around(&file.text, (at - file.base) as usize);
        Some(Span::new(file.base + word.start as u32, file.base + word.end as u32))
    }

    pub fn place_of(&self, meaning: Meaning) -> Option<Span> {
        let span = match meaning {
            Meaning::Def(d) if self.p.defs[d].kind == DefKind::Module => {
                let path = self.p.path(d);
                let file = self.sources.files.iter().find(|f| f.module == path)?;
                return Some(Span::new(file.base, file.base));
            }
            Meaning::Def(d) => self.p.defs[d].span,
            Meaning::Variant(d, i) => self.variant(d, i)?.1.name.span,
            Meaning::Field(d, v, i) => self.field(d, v, i)?.1.name.span,
            Meaning::Local { declared, .. } => return self.word(self.sources.settled(declared)),
            Meaning::TypeParam => return None,
        };
        (!span.is_none()).then(|| self.sources.settled_span(span))
    }
    fn variant(&self, d: DefId, i: u32) -> Option<(&'a dream_ast::Ast, &'a dream_ast::VariantDecl)> {
        let (ast, item) = self.ix.item(d)?;
        let ItemKind::Enum { variants, .. } = ast.items[item].kind else { return None };
        Some((ast, ast.variants[variants].get(i as usize)?))
    }
    fn field(&self, d: DefId, v: u32, i: u32) -> Option<(&'a dream_ast::Ast, &'a dream_ast::FieldDecl)> {
        let (ast, item) = self.ix.item(d)?;
        let fields = match ast.items[item].kind {
            ItemKind::Struct { fields, .. } => fields,
            _ => self.variant(d, v)?.1.fields,
        };
        Some((ast, ast.fields[fields].get(i as usize)?))
    }

    fn home(&self, d: DefId) -> String {
        let defs = &self.p.defs;
        let mut around = vec![];
        let mut at = defs[d].parent;
        while at.is_some() && defs[at].kind != DefKind::Module {
            match self.p.impls.get(&at) {
                Some(i) => {
                    let of = match i.of {
                        ImplOf::Trait(t) => format!("{} for ", defs[t.def].name),
                        ImplOf::Service(s, _) => format!("{} for ", defs[s].name),
                        ImplOf::Inherent => String::new(),
                    };
                    around.push(format!("`impl {of}{}`", self.p.ty_str(i.ty)));
                }
                None => around.push(format!("`{}`", defs[at].name)),
            }
            at = defs[at].parent;
        }
        if at.is_some() {
            around.push(format!("`{}`", self.ix.path(at)));
        }
        around.join(" in ")
    }
    fn dedented(&self, span: Span) -> String {
        let span = self.sources.settled_span(span);
        let column = self.file_at(span.lo).map_or(0, |f| {
            let before = &f.text[..(span.lo - f.base) as usize];
            let line = &before[before.rfind('\n').map_or(0, |n| n + 1)..];
            line.len() - line.trim_start().len()
        });
        let text = self.sources.text_at(span);
        let strip = |l: &str| l[l.bytes().take(column).take_while(|b| *b == b' ').count()..].trim_end().to_owned();
        let mut lines: Vec<String> = text.lines().map(strip).collect();
        if lines.len() > MOST_LINES {
            lines.truncate(MOST_LINES);
            lines.push("...".to_owned());
        }
        lines.join("\n")
    }
    pub fn code_of(&self, d: DefId) -> String {
        let def = &self.p.defs[d];
        match def.kind {
            DefKind::Module => format!("module {}", self.ix.path(d)),
            DefKind::Struct | DefKind::Enum if !self.ix.is_user(d) => self.ix.declaration(d),
            kind => {
                let whole = matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Const | DefKind::Alias);
                self.ix.written(d, whole).filter(|s| !s.is_made()).map_or_else(|| self.ix.header(d), |s| self.dedented(s))
            }
        }
    }
    pub fn header(&self, d: DefId) -> String {
        self.ix.header(d)
    }
    pub fn variant_code(&self, d: DefId, i: u32) -> String {
        let v = &self.p.adts[&d].variants[i as usize];
        let ty = |f: &dream_thir::Field| self.p.ty_str(f.ty);
        match () {
            _ if v.fields.is_empty() => v.name.to_string(),
            _ if v.tuple => format!("{}({})", v.name, v.fields.iter().map(ty).collect::<Vec<_>>().join(", ")),
            _ => format!("{} {{ {} }}", v.name, v.fields.iter().map(|f| self.p.name_and_type(f.name.as_str(), f.ty)).collect::<Vec<_>>().join(", ")),
        }
    }
    pub fn notes_of(&self, d: DefId) -> String {
        let Some((ast, item)) = self.ix.item(d) else { return String::new() };
        let first = ast.items[item].tokens.start as usize;
        let start = ast.tokens[first].lo;
        if is_made(start) {
            return String::new();
        }
        let start = self.sources.settled(start);
        let Some(file) = self.file_at(start) else { return String::new() };
        let Some((above, _)) = file.text[..(start - file.base) as usize].rsplit_once('\n') else { return String::new() };
        let mut lines: Vec<&str> = above.lines().rev().map_while(|l| l.trim().strip_prefix("//")).map(|l| l.trim_start_matches('/').trim()).collect();
        lines.reverse();
        lines.join("\n")
    }

    fn describe(&self, meaning: Meaning, at: u32) -> Option<(String, String)> {
        Some(match meaning {
            Meaning::Def(d) => {
                let (home, notes) = (self.home(d), self.notes_of(d));
                let more = if home.is_empty() { notes } else if notes.is_empty() { format!("in {home}") } else { format!("in {home}\n\n{notes}") };
                (self.code_of(d), more)
            }
            Meaning::Variant(d, i) => (self.variant_code(d, i), format!("a case of `{}`, in {}", self.p.defs[d].name, self.home(d))),
            Meaning::Field(d, v, i) => {
                let of = self.p.adts.get(&d)?.variants.get(v as usize)?;
                let f = of.fields.get(i as usize)?;
                let owner = if of.name == self.p.defs[d].name { of.name.to_string() } else { format!("{}.{}", self.p.defs[d].name, of.name) };
                (self.p.name_and_type(f.name.as_str(), f.ty), format!("a field of `{owner}`"))
            }
            Meaning::Local { declared, mutable, param } => {
                let name = self.word(self.sources.settled(declared)).map_or("", |s| self.sources.text_at(s));
                let typed = self.local(at, declared).map_or(name.to_owned(), |l| self.p.name_and_type(name, l.ty));
                let how = match (param, mutable) {
                    (true, true) => "mut ",
                    (true, false) => "",
                    (false, true) => "var ",
                    (false, false) => "let ",
                };
                (match typed.strip_prefix("ghost ") {
                    Some(rest) => format!("ghost {how}{rest}"),
                    None => format!("{how}{typed}"),
                }, if param { "a parameter".to_owned() } else { String::new() })
            }
            Meaning::TypeParam => (self.word(at).map(|s| self.sources.text_at(s).to_owned())?, "a type parameter".to_owned()),
        })
    }

    pub fn hover(&self, at: u32, units: Units) -> Json {
        let Some(span) = self.word(at).filter(|s| s.lo < s.hi) else { return Json::Null };
        let mut parts: Vec<(String, String)> = self.meanings(span.lo).into_iter().filter_map(|m| self.describe(m, span.lo)).collect();
        if parts.is_empty() {
            parts.extend(self.unnamed(span));
        }
        if parts.is_empty() {
            return Json::Null;
        }
        parts.dedup();
        let shown: Vec<String> = parts.iter().map(|(code, more)| format!("```dream\n{code}\n```{}{more}", if more.is_empty() { "" } else { "\n\n" })).collect();
        let contents = Json::object([("kind", "markdown".into()), ("value", shown.join("\n\n---\n\n").into())]);
        let Some(file) = self.file_at(span.lo) else { return Json::Null };
        let range = Lines::new(&file.text, units).range((span.lo - file.base) as usize..(span.hi - file.base) as usize);
        Json::object([("contents", contents), ("range", range)])
    }
    fn unnamed(&self, span: Span) -> Option<(String, String)> {
        let found = self.in_program(span.lo, |at| self.ix.at(at))?;
        let name = self.sources.text_at(span);
        let whole = self.sources.settled_span(found.span);
        match found.thing {
            Thing::Local { owner, local } => Some((format!("{name}: {}", self.p.ty_str(self.p.body(owner)?.locals[local].ty)), String::new())),
            Thing::Value { ty } if whole.hi == span.hi => Some((format!("{name}: {}", self.p.ty_str(ty)), String::new())),
            _ => None,
        }
    }

    fn location(&self, span: Span, units: Units) -> Option<Json> {
        let file = self.file_at(span.lo)?;
        let place = self.sources.place_of(file);
        let path = if place.is_absolute() { place } else { modules::on_disk(&file.path)? };
        let range = Lines::new(&file.text, units).range((span.lo - file.base) as usize..(span.hi - file.base) as usize);
        Some(Json::object([("path", (*path.to_string_lossy()).into()), ("range", range)]))
    }
    pub fn definition(&self, at: u32, units: Units) -> Json {
        let Some(span) = self.word(at) else { return Json::Null };
        let mut places: Vec<Span> = self.meanings(span.lo).into_iter().filter_map(|m| self.place_of(m)).collect();
        if places.is_empty()
            && let Some(Thing::Local { owner, local }) = self.in_program(span.lo, |at| self.ix.at(at)).map(|f| f.thing)
        {
            places.extend(self.p.body(owner).map(|b| self.sources.settled_span(b.locals[local].span)));
        }
        places.dedup();
        places.into_iter().filter_map(|s| self.location(s, units)).collect::<Vec<_>>().into()
    }
    pub fn references(&self, at: u32, units: Units, with_declaration: bool, only: Option<&Path>) -> Json {
        let Some(span) = self.word(at) else { return Json::Null };
        let wanted = self.meanings(span.lo);
        let mut found: FxHashSet<Span> = Default::default();
        let same = |m: &Meaning| {
            wanted.iter().any(|w| match (w, m) {
                (Meaning::Local { declared: a, .. }, Meaning::Local { declared: b, .. }) => a == b,
                _ => w == m && *m != Meaning::TypeParam,
            })
        };
        found.extend(self.seen.names.iter().filter(|n| same(&n.1)).filter_map(|n| self.word(n.0)));
        for m in &wanted {
            let place = self.place_of(*m);
            if let Meaning::Def(d) = *m
                && self.p.defs[d].kind == DefKind::Fn
                && self.p.impls.get(&self.p.defs[d].parent).is_some_and(|i| i.of != ImplOf::Inherent)
            {
                let name = self.p.defs[d].name;
                found.extend(self.ix.uses_of(d).iter().filter(|u| !u.span.is_made()).map(|u| self.sources.settled_span(u.span)).filter(|s| self.sources.text_at(*s) == name.as_str()));
            }
            match place {
                Some(p) if with_declaration && !matches!(m, Meaning::Def(d) if self.p.defs[*d].kind == DefKind::Module) => _ = found.insert(p),
                Some(p) => _ = found.remove(&p),
                None => {}
            }
        }
        let user = |s: &Span| self.sources.file_at(s.lo).is_some_and(|f| f.0 as usize >= self.seen.first_file && only.is_none_or(|p| self.sources.file(f).path == p));
        let mut found: Vec<Span> = found.into_iter().filter(user).collect();
        found.sort();
        found.into_iter().filter_map(|s| self.location(s, units)).collect::<Vec<_>>().into()
    }
}
