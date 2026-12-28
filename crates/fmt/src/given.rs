use crate::{Formatted, bodies, format_with, verify};
use dream_ast::{Ast, Token, TokenKind};
use dream_base::{Diag, FileId, SourceFile, Symbol, Text};
use dream_parse::comments::comments;
use dream_parse::lexer;
use std::cell::Cell;
use std::ops::Range;

const MOST_TURNS: usize = 4;
const INDENT: usize = 4;
const LONGEST: usize = 40;

#[derive(Clone, Default)]
pub struct Marks {
    pub plain: Vec<Symbol>,
    pub given: Vec<Symbol>,
}

pub struct LaidOut {
    pub text: String,
    pub free: Vec<Range<usize>>,
}

pub struct Left {
    pub name: Symbol,
    pub at: usize,
    pub why: String,
}

pub type Lays<'a> = dyn FnMut(Symbol, &str, usize) -> Result<LaidOut, String> + 'a;

struct Body {
    name: Symbol,
    at: usize,
    inside: Range<usize>,
    indent: usize,
    room: usize,
}

fn bodies_of(id: FileId, file: &SourceFile, limit: usize, marks: &Marks) -> Vec<Body> {
    let mut ast = dream_parse::parse_as_written(id, file).0;
    bodies::read(&mut ast, &[&marks.plain[..], &bodies::declared(id, file)].concat());
    let mut calls = bodies::calls(&ast, &mut [0; 4]);
    calls.sort_by_key(|c| c.1.start);
    let mut out: Vec<Body> = vec![];
    for (path, tokens) in calls {
        let name = Symbol::intern(&ast.path_string(path));
        let Some(close) = ast.tokens.get(tokens.end as usize).filter(|t| t.kind.is_close()) else { continue };
        let at = |place: u32| (place - file.base) as usize;
        let inside = at(ast.tokens[tokens.start as usize - 1].hi)..at(close.lo);
        if tokens.is_empty() || !marks.given.contains(&name) || out.last().is_some_and(|b| b.inside.end > inside.start) {
            continue;
        }
        let begin = file.text[..inside.start].rfind('\n').map_or(0, |n| n + 1);
        let line = &file.text[begin..];
        let indent = line.len() - line.trim_start_matches(' ').len();
        let room = limit.saturating_sub(file.text[begin..inside.start].chars().count() + 3);
        out.push(Body { name, at: at(path.span.lo), inside, indent, room });
    }
    out
}

fn between_tokens(text: &str, gap: impl Fn(&mut String, &str)) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 4);
    let mut end = 0;
    for t in &tokens_of(text).unwrap_or_default() {
        let (lo, hi) = place(t);
        gap(&mut out, &text[end..lo]);
        out.push_str(&text[lo..hi]);
        end = hi;
    }
    gap(&mut out, &text[end..]);
    out
}

pub fn shifted(text: &str, to: impl Fn(usize) -> usize) -> String {
    between_tokens(text, |out, gap| {
        for (i, line) in gap.split('\n').enumerate() {
            let own = line.trim_start_matches([' ', '\t']);
            if i > 0 {
                out.push('\n');
                out.extend(std::iter::repeat_n(' ', to(line.len() - own.len())));
            }
            out.push_str(if i > 0 { own } else { line });
        }
    })
}

fn without_blanks_at_ends(text: &str) -> String {
    between_tokens(text, |out, gap| {
        for (i, line) in gap.split('\n').enumerate() {
            if i > 0 {
                out.truncate(out.trim_end_matches([' ', '\t']).len());
                out.push('\n');
            }
            out.push_str(line);
        }
    })
}

fn place(t: &Token) -> (usize, usize) {
    ((t.lo - (t.kind == TokenKind::FmtSpec) as u32 - lexer::BEFORE_INSIDE) as usize, (t.hi - lexer::BEFORE_INSIDE) as usize)
}

fn tokens_of(text: &str) -> Option<Vec<Token>> {
    let read = lexer::lex_inside_a_macro(text, lexer::BEFORE_INSIDE)?;
    Some(read.tokens[read.range.range()].to_vec())
}

pub fn difference(before: &str, after: &str, free: &[Range<usize>]) -> Option<String> {
    let (Some(first), Some(second)) = (tokens_of(before), tokens_of(after)) else { return Some("its text cannot be read".into()) };
    let (old, new) = (&first[..], &second[..]);
    let same = |a: &Token, b: &Token| a.kind == b.kind && before[place(a).0..place(a).1] == after[place(b).0..place(b).1];
    if old.len() != new.len() || !old.iter().zip(new).all(|(a, b)| same(a, b)) {
        return Some("it has other tokens, or the same in another order".into());
    }
    let gaps = |text: &str, tokens: &[Token]| {
        let mut end = 0;
        let mut out = vec![];
        for t in tokens {
            let (lo, hi) = place(t);
            out.push(end..lo);
            end = hi;
        }
        out.push(end..text.len());
        out
    };
    let (gaps_before, gaps_after) = (gaps(before, old), gaps(after, new));
    let said = |gap: &str| {
        let mut found = vec![];
        comments(gap, &mut found);
        found.iter().map(|c| c.text.lines().map(str::trim).collect::<Vec<_>>().join("\n")).collect::<Vec<_>>()
    };
    let last = old.len();
    for (i, (a, b)) in gaps_before.iter().zip(&gaps_after).enumerate() {
        if said(&before[a.clone()]) != said(&after[b.clone()]) {
            return Some("a comment is lost, changed or moved".into());
        }
        let is_free = i == 0 || i == last || free.iter().any(|f| f.start < a.start && a.end < f.end);
        if !is_free && a.is_empty() != b.is_empty() {
            let shown = |t: &Token| before[place(t).0..place(t).1].lines().next().unwrap_or_default().chars().take(LONGEST).collect::<String>();
            let (first, second) = (shown(&old[i - 1]), shown(&old[i]));
            return Some(format!("`{first}` and `{second}` {}", if a.is_empty() { "touched, and stand apart now" } else { "stood apart, and touch now" }));
        }
    }
    None
}

fn placed(text: &str, body: &Body, was_on_one_line: bool) -> String {
    let text = without_blanks_at_ends(text.trim_matches('\n').trim_end());
    if was_on_one_line && !text.contains('\n') && !text.contains("//") && text.chars().count() <= body.room {
        return format!(" {} ", text.trim());
    }
    let by = body.indent + INDENT;
    let first = text.len() - text.trim_start_matches(' ').len();
    let inside = without_blanks_at_ends(&shifted(&text[first..], |n| n + by));
    format!("\n{}{inside}\n{}", " ".repeat(first + by), " ".repeat(body.indent))
}

fn laid_out(file: &SourceFile, limit: usize, all: &[Body], refused: &[(usize, String)], lays: &mut Lays) -> (String, Vec<(usize, String)>) {
    let text = &file.text;
    let (mut out, mut end) = (String::with_capacity(text.len()), 0);
    let mut left = vec![];
    for (i, body) in all.iter().enumerate() {
        if refused.iter().any(|r| r.0 == i) {
            continue;
        }
        let before = &shifted(&text[body.inside.clone()], |n| n.saturating_sub(body.indent + INDENT));
        let made = lays(body.name, before, limit.saturating_sub(body.indent + INDENT)).and_then(|made| match difference(before, &made.text, &made.free) {
            Some(why) => Err(why),
            None => Ok(made),
        });
        match made {
            Ok(made) => {
                out.push_str(&text[end..body.inside.start]);
                out.push_str(&placed(&made.text, body, !before.contains('\n')));
                end = body.inside.end;
            }
            Err(why) => left.push((i, why)),
        }
    }
    (out + &text[end..], left)
}

fn as_file(file: &SourceFile, text: &str) -> SourceFile {
    SourceFile { path: file.path.clone(), module: file.module.clone(), text: Text::from(text), base: file.base }
}

pub fn format_given(id: FileId, file: &SourceFile, limit: usize, marks: &Marks, lays: &mut Lays) -> Result<(Formatted, Vec<Left>), Diag> {
    let first = format_with(id, file, limit, &marks.plain)?;
    if marks.given.is_empty() || !first.problems.is_empty() {
        return Ok((first, vec![]));
    }
    let bodies = bodies_of(id, &as_file(file, &first.text), limit, marks);
    if bodies.is_empty() {
        return Ok((first, vec![]));
    }
    let mut refused: Vec<(usize, String)> = vec![];
    'again: loop {
        let mut now = as_file(file, &first.text);
        for turn in 0..MOST_TURNS {
            let all = bodies_of(id, &now, limit, marks);
            if all.len() != bodies.len() {
                break;
            }
            let (text, left) = laid_out(&now, limit, &all, &refused, lays);
            if !left.is_empty() {
                refused.extend(left);
                continue 'again;
            }
            if text == *now.text {
                break;
            }
            let Ok(next) = format_with(id, &as_file(file, &text), limit, &marks.plain) else { break };
            if turn + 1 == MOST_TURNS {
                let next = as_file(file, &next.text);
                let changed = |i: &usize| {
                    let after = bodies_of(id, &next, limit, marks);
                    after.get(*i).is_none_or(|b| next.text[b.inside.clone()] != now.text[all[*i].inside.clone()])
                };
                let unsteady: Vec<usize> = (0..all.len()).filter(|i| !refused.iter().any(|r| r.0 == *i)).filter(changed).collect();
                let of: Vec<usize> = if unsteady.is_empty() { (0..all.len()).filter(|i| !refused.iter().any(|r| r.0 == *i)).collect() } else { unsteady };
                refused.extend(of.into_iter().map(|i| (i, "it lays out what it has laid out differently".to_owned())));
                continue 'again;
            }
            now = as_file(file, &next.text);
        }
        let (ast, problems) = dream_parse::parse_as_written(id, file);
        let is_right = same_file(id, file, ast, &problems, &now.text, &marks.plain);
        if !is_right {
            refused = (0..bodies.len()).map(|i| (i, "the file would mean something else".to_owned())).collect();
        }
        refused.sort_by_key(|r| r.0);
        let begins = bodies_of(id, file, limit, marks);
        let left = refused.into_iter().map(|(i, why)| Left { name: bodies[i].name, at: begins.get(i).map_or(0, |b| b.at), why }).collect();
        return Ok((if is_right { Formatted { text: now.text.to_string(), problems: vec![] } } else { first }, left));
    }
}

fn same_file(id: FileId, file: &SourceFile, mut ast: Ast, problems: &[Diag], text: &str, plain: &[Symbol]) -> bool {
    let plain = &[plain, &bodies::declared(id, file)].concat()[..];
    bodies::read(&mut ast, plain);
    verify(id, file, &ast, problems, text, plain).is_ok()
}

const FRAMES: [(&str, &str); 3] = [("", ""), ("", " {}"), ("if a {} ", " {}")];

pub fn laid_out_piece(text: &str, width: usize, indent: usize, marks: &Marks, lays: &mut Lays) -> String {
    shifted(&piece(text, width, marks, lays).unwrap_or_else(|| dedented(text)), |n| n + indent)
}

fn dedented(text: &str) -> String {
    let least = Cell::new(usize::MAX);
    let written = between_tokens(text, |out, gap| {
        for line in gap.split('\n').skip(1).filter(|l| !l.trim().is_empty()) {
            least.set(least.get().min(line.len() - line.trim_start().len()));
        }
        if let Some((_, last)) = gap.rsplit_once('\n').filter(|g| g.1.trim().is_empty()) {
            least.set(least.get().min(last.len()));
        }
        out.push_str(gap);
    });
    let least = least.get();
    without_blanks_at_ends(&shifted(&written, |n| n.saturating_sub(least)))
}

fn piece(text: &str, width: usize, marks: &Marks, lays: &mut Lays) -> Option<String> {
    const OPEN: &str = "fn f() {\n";
    const CLOSE: &str = "}\n";
    FRAMES.iter().find_map(|(before, after)| {
        let whole = format!("{OPEN}{before}{text}{after}\n{CLOSE}");
        let file = SourceFile { path: "piece".into(), module: String::new(), text: whole.into(), base: 0 };
        let (made, _) = format_given(FileId(0), &file, width + INDENT, marks, lays).ok()?;
        let inside = made.text.strip_prefix(OPEN).filter(|_| made.problems.is_empty())?.strip_suffix(CLOSE)?;
        let inside = shifted(inside.trim_start_matches(' ').trim_end(), |n| n.saturating_sub(INDENT));
        let inside = without_blanks_at_ends(inside.strip_prefix(before)?.strip_suffix(after)?);
        difference(text, &inside, &[0..usize::MAX]).is_none().then_some(inside)
    })
}
