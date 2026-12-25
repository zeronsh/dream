use crate::collect::{Collector, Use};
use crate::cx::*;
use dream_thir::DefId;
use dream_ast::{Ident, ItemKind};
use dream_base::source::end_of_block;
use dream_base::{Diag, Span, Symbol};

struct Entry {
    from: usize,
    to: usize,
    comma: Option<usize>,
}

fn end_of_comment(text: &str, at: usize) -> Option<usize> {
    let rest = text.get(at..)?;
    if rest.starts_with("//") {
        return Some(at + rest.find('\n').unwrap_or(rest.len()));
    }
    if !rest.starts_with("/*") {
        return None;
    }
    Some(at + end_of_block(rest))
}

fn entries(text: &str) -> Option<(Vec<Entry>, usize, usize)> {
    let (mut all, mut now, mut depth, mut open): (Vec<Entry>, Option<Entry>, usize, usize) = (vec![], None, 0, 0);
    let mut i = 0;
    while i < text.len() {
        if let Some(end) = end_of_comment(text, i) {
            i = end;
            continue;
        }
        match text.as_bytes()[i] {
            b'{' if depth == 0 => (depth, open) = (1, i + 1),
            b'}' if depth == 1 => {
                all.extend(now);
                return Some((all, open, i));
            }
            b',' if depth == 1 => all.extend(now.take().map(|e| Entry { comma: Some(i), ..e })),
            c if depth > 0 && !c.is_ascii_whitespace() => {
                now.get_or_insert(Entry { from: i, to: i, comma: None }).to = i + 1;
                match c {
                    b'{' => depth += 1,
                    b'}' => depth -= 1,
                    _ => {}
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub(crate) fn named_as_before(new: &str, old: Symbol) -> String {
    if new.rsplit('.').next() == Some(old.as_str()) { new.to_owned() } else { format!("{new} as {old}") }
}

impl Cx<'_> {
    pub(crate) fn left_std(&self, home: DefId, at: Span, module: Symbol) -> Option<(Diag, Option<&'static str>)> {
        let packages = &self.sm.packages;
        let (name, new) = packages.moved(&format!("std.{module}"))?;
        let d = Diag::error("E0101", at, format!("`std.{module}` is no longer part of std: it is the package `{name}`, which comes with the compiler"));
        let d = d.note(format!("`dream add {name}` puts it into `dream.toml`, and its name is `{new}`"));
        Some(match packages.in_the_way(self.module_name_of(home), name) {
            Some(why) => (d.note(why), None),
            None => (d, Some(new)),
        })
    }
    pub(crate) fn left_std_in_code(&self, scope: ScopeId, name: Ident) -> Option<Diag> {
        let (d, new) = self.left_std(self.scopes[scope].module, name.span, name.sym)?;
        let file = self.sm.file_of(name.span.lo).filter(|_| !name.span.is_made()).map(|f| self.sm.file(f));
        let (Some(file), Some(new)) = (file, new) else { return Some(d) };
        let before = &file.text[..(self.sm.settled(name.span.lo) - file.base) as usize];
        let std = before.strip_suffix('.').map(|b| b.len() - b.trim_end_matches(|c: char| c == '_' || c.is_alphanumeric()).len()).filter(|n| *n > 0);
        let Some(std) = std else { return Some(d) };
        let written = Span::new(name.span.lo - std as u32 - 1, name.span.lo);
        let known = self.lookup(scope, name.sym, MODULE | TY | VAL);
        Some(match known.module.is_some().then(|| self.p.path(known.module)) {
            Some(path) if path == new => d.replace(written, ""),
            None if known.is_empty() => self.with_use(d, &named_as_before(new, name.sym)).replace(written, ""),
            _ => d,
        })
    }
}

impl Collector<'_> {
    pub(crate) fn of_a_package(&self, u: &Use, d: Diag, old: Symbol, written: String) -> Diag {
        let whole = d.span;
        let text = self.cx.sm.text(whole);
        if text.split_whitespace().collect::<String>() == format!("std.{old}") {
            return d.replace(whole, written);
        }
        let first = u.prefix[1].span;
        self.taken_out(u, first, d)
    }
    fn taken_out(&self, u: &Use, first: Span, d: Diag) -> Diag {
        let a = &self.cx.asts[u.ast as usize];
        let item = &a.items[u.item];
        let ItemKind::Use(tree) = item.kind else { return d };
        let text = self.cx.sm.text(item.span);
        let Some((entries, open, close)) = entries(text) else { return d };
        let children = &a.uses[tree.children];
        if tree.path.len() != 1 || children.len() != entries.len() {
            return d;
        }
        let moved = |i: usize| {
            let name = a.idents[children[i].path][0];
            let old = format!("std.{}", name.sym);
            let (package, new) = self.cx.sm.packages.moved(&old).filter(|_| !self.cx.modules.contains_key(&Symbol::intern(&old)))?;
            self.cx.sm.packages.in_the_way(self.cx.module_name_of(self.cx.scopes[u.scope].module), package).is_none().then_some((name, new))
        };
        let gone: Vec<_> = (0..children.len()).filter_map(|i| Some((i, moved(i)?))).collect();
        if gone.first().is_none_or(|(_, (name, _))| name.span != first) {
            return d;
        }
        let file = self.cx.sm.file(self.cx.sm.file_of(item.span.lo).expect("a file"));
        let before = file.text[..(self.cx.sm.settled(item.span.lo) - file.base) as usize].rsplit('\n').next().unwrap_or("");
        let margin = if before.trim().is_empty() { before } else { "" };
        let end = file.end_of_line();
        let word = if item.is_pub { "pub use" } else { "use" };
        let (mut lines, mut left, mut from) = (vec![], String::new(), open);
        for (i, (name, new)) in &gone {
            let e = &entries[*i];
            let rest = &text[e.from + name.sym.as_str().len()..e.to];
            let is_whole = children[*i].path.len() == 1 && !children[*i].braced && children[*i].alias.span == name.span;
            let new = if is_whole { named_as_before(new, name.sym) } else { new.to_string() };
            let after = e.comma.map_or(e.to, |c| c + 1);
            let line_from = text[..e.from].rfind('\n').map_or(open, |p| p + 1).max(open);
            let line_to = text[after..close].find('\n').map(|p| after + p + 1);
            let tail = line_to.map(|to| text[after..to].trim());
            let owns = |tail: &str| (tail.is_empty() || tail.starts_with("//")) && line_from >= from && text[line_from..e.from].trim().is_empty() && line_from > open;
            let (cut, told) = match (tail.filter(|t| owns(t)), line_to) {
                (Some(tail), Some(to)) => ((line_from, to), tail),
                _ => ((e.from, after + text[after..close].len() - text[after..close].trim_start_matches([' ', '\t']).len()), ""),
            };
            left += &text[from..cut.0.max(from)];
            from = cut.1;
            let space = if told.is_empty() { "" } else { " " };
            lines.push(format!("{word} {new}{rest}{space}{told}"));
        }
        left += &text[from..close];
        let is_last_gone = gone.last().is_some_and(|g| g.0 + 1 == entries.len()) && entries.last().is_some_and(|e| e.comma.is_none());
        if is_last_gone && !left.contains('\n') {
            left.truncate(left.trim_end().trim_end_matches(',').len());
        }
        let joined = |lines: &[String]| lines.join(&format!("{end}{margin}"));
        if gone.len() == entries.len() {
            let comments: Vec<String> = left.lines().map(str::trim).filter(|l| !l.trim_matches([',', ' ']).is_empty()).map(str::to_owned).collect();
            return d.replace(item.span, joined(&[comments, lines].concat()));
        }
        let at = |i: usize| item.span.lo + i as u32;
        d.insert_before(item.span, format!("{}{end}{margin}", joined(&lines))).replace(Span::new(at(open), at(close)), left)
    }
}
