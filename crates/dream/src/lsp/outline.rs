use super::text::{Lines, Units};
use dream_ast::{Ast, FnFlavor, ItemId, ItemKind, TokenKind};
use dream_base::json::Json;
use dream_base::{List, SourceMap, Span};
use std::path::Path;
use std::sync::Arc;

struct Outline<'a> {
    ast: &'a Ast,
    text: &'a str,
    base: u32,
    lines: Lines<'a>,
}

impl Outline<'_> {
    fn range(&self, span: Span) -> Json {
        self.lines.range((span.lo - self.base) as usize..(span.hi - self.base) as usize)
    }
    fn text(&self, span: Span) -> String {
        let text = &self.text[(span.lo - self.base) as usize..(span.hi - self.base) as usize];
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
    fn symbol(&self, name: &str, kind: u32, whole: Span, own: Span, children: Vec<Json>) -> Json {
        let own = if own.lo >= whole.lo && own.hi <= whole.hi { own } else { whole };
        let mut fields = vec![("name", Json::from(name)), ("kind", kind.into()), ("range", self.range(whole)), ("selectionRange", self.range(own))];
        if !children.is_empty() {
            fields.push(("children", children.into()));
        }
        Json::Object(fields.into_iter().map(|(n, x)| (n.to_owned(), x)).collect())
    }
    fn items(&self, items: &[ItemId], inside: bool) -> Vec<Json> {
        items.iter().filter_map(|i| self.item(*i, inside)).collect()
    }
    fn members(&self, items: List<ItemId>) -> Vec<Json> {
        self.items(&self.ast.item_lists[items], true)
    }
    fn item(&self, id: ItemId, inside: bool) -> Option<Json> {
        let it = &self.ast.items[id];
        let tokens = self.ast.tokens.get(it.tokens.range()).filter(|t| !t.is_empty())?;
        let whole = Span::new(tokens[0].lo, tokens[tokens.len() - 1].hi.min(self.base + self.text.len() as u32));
        let (kind, children) = match it.kind {
            ItemKind::Fn(f) if f.flavor == FnFlavor::Macro => (12, vec![]),
            ItemKind::Fn(_) => (if inside { 6 } else { 12 }, vec![]),
            ItemKind::Struct { fields, tuple, .. } => {
                let fields = self.ast.fields[fields].iter().filter(|_| !tuple);
                (23, fields.map(|f| self.symbol(f.name.sym.as_str(), 8, Span::new(f.name.span.lo, self.ast.tys[f.ty].span.hi.max(f.name.span.hi)), f.name.span, vec![])).collect())
            }
            ItemKind::Enum { variants, .. } => (10, self.ast.variants[variants].iter().map(|v| self.symbol(v.name.sym.as_str(), 22, v.name.span, v.name.span, vec![])).collect()),
            ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } => (11, self.members(items)),
            ItemKind::TypeAlias { .. } => (5, vec![]),
            ItemKind::Const { .. } => (14, vec![]),
            ItemKind::Foreign { alone: true, items, .. } => return self.members(items).into_iter().next(),
            ItemKind::Foreign { library, items, .. } => return Some(self.symbol(&format!("foreign \"{library}\""), 2, whole, tokens[0].span(), self.members(items))),
            ItemKind::Law { .. } => (12, vec![]),
            ItemKind::Impl { of, ty, items, .. } => {
                let on = self.ast.tys[ty].span;
                let name = if of.is_some() { format!("impl {} for {}", self.text(self.ast.tys[of].span), self.text(on)) } else { format!("impl {}", self.text(on)) };
                return Some(self.symbol(&name, 19, whole, on, self.members(items)));
            }
            ItemKind::Test { .. } => {
                let title = tokens.iter().find(|t| t.kind == TokenKind::Str)?.span();
                return Some(self.symbol(&format!("test {}", self.text(title)), 12, whole, title, vec![]));
            }
            ItemKind::Error | ItemKind::Use(_) | ItemKind::MacroCall { .. } => return None,
        };
        let name = it.name.sym.as_str();
        (!name.is_empty() && !it.name.span.is_none()).then(|| self.symbol(name, kind, whole, it.name.span, children))
    }
}

pub fn outline(path: &Path, text: Arc<str>, units: Units) -> Json {
    let mut sources = SourceMap::default();
    let id = sources.add(path, "", text);
    let file = sources.file(id);
    let (ast, _) = dream_parse::parse_file(id, file);
    let o = Outline { ast: &ast, text: &file.text, base: file.base, lines: Lines::new(&file.text, units) };
    o.items(&ast.root, false).into()
}
