mod bodies;
mod edits;
mod given;
mod layout;
mod plan;
mod roles;
#[cfg(test)]
mod tests;

use dream_ast::{Ast, Token, TokenKind};
use dream_base::par::par_map;
use dream_base::{Diag, FileId, SourceFile, Span, Symbol};
use dream_parse::lexer;
pub use bodies::{called, laid_out, may_lay_out};
pub use edits::{Edit, apply, edits};
pub use given::{LaidOut, Lays, Left, Marks, format_given, laid_out_piece};
use layout::Ends;
use plan::Region;
use std::ops::Range;

pub const LIMIT: usize = 100;
const PIECE: usize = 48 << 10;

pub struct Formatted {
    pub text: String,
    pub problems: Vec<Diag>,
}

pub fn format(id: FileId, file: &SourceFile) -> Result<Formatted, Diag> {
    format_with(id, file, LIMIT, &[])
}

pub fn format_with(id: FileId, file: &SourceFile, limit: usize, macros: &[Symbol]) -> Result<Formatted, Diag> {
    let macros = &[macros, &bodies::declared(id, file)].concat()[..];
    let pieces = pieces(file);
    let whole = || format_piece(id, file, limit, macros).map(|p| Formatted { text: p.text, problems: p.problems });
    if pieces.len() < 2 {
        return whole();
    }
    let done = par_map(pieces.len(), 1, |i| {
        let range = pieces[i].clone();
        let base = file.base + range.start as u32;
        format_piece(id, &SourceFile { path: file.path.clone(), module: file.module.clone(), text: file.text[range].into(), base }, limit, macros)
    });
    let mut out = Formatted { text: String::with_capacity(file.text.len() + file.text.len() / 4), problems: vec![] };
    let mut before: Option<Ends> = None;
    for (piece, range) in done.into_iter().zip(&pieces) {
        let Ok(piece) = piece else { return whole() };
        if piece.problems.iter().any(is_unbalanced) {
            return whole();
        }
        if let Some(before) = before.replace(piece.ends) {
            let gap = &file.text[range.start..][..file.text[range.start..].len() - file.text[range.start..].trim_start().len()];
            if gap.matches('\n').count() > 1 || before.last_is_import || before.last_is_tall || piece.ends.first_is_tall {
                out.text.push('\n');
            }
        }
        out.text.push_str(&piece.text);
        out.problems.extend(piece.problems);
    }
    Ok(out)
}

struct Piece {
    text: String,
    ends: Ends,
    problems: Vec<Diag>,
}

fn format_piece(id: FileId, file: &SourceFile, limit: usize, macros: &[Symbol]) -> Result<Piece, Diag> {
    let (mut ast, problems) = dream_parse::parse_as_written(id, file);
    let raw = damaged_regions(&ast, &problems);
    let bodies = bodies::read(&mut ast, macros);
    let plan = plan::plan(&ast, &file.text, file.base, &raw, &bodies);
    let (text, ends) = layout::Layout::new(file, &ast.tokens, plan, &raw, limit).run();
    match verify(id, file, &ast, &problems, &text, macros) {
        Err(_) if !bodies.is_empty() => format_piece(id, file, limit, &[]),
        done => done.map(|()| Piece { text, ends, problems }),
    }
}

fn pieces(file: &SourceFile) -> Vec<Range<usize>> {
    const STARTS: [&str; 15] = ["asm ", "pub asm ", "foreign ", "pub foreign ", "fn ", "pub fn ", "struct ", "pub struct ", "enum ", "pub enum ", "impl ", "impl<", "trait ", "test \"", "@"];
    let text = &*file.text;
    let mut out = vec![];
    let mut start = 0;
    while text.len() - start > 2 * PIECE {
        let from = (start + PIECE..).find(|i| text.is_char_boundary(*i)).unwrap();
        let ends = text[from..].match_indices("\n}\n").map(|(i, _)| from + i + 2);
        let Some(end) = ends.into_iter().find(|end| STARTS.iter().any(|s| text[*end..].trim_start_matches('\n').starts_with(s))) else { break };
        out.push(start..end);
        start = end;
    }
    out.push(start..text.len());
    out
}

pub fn format_range(id: FileId, file: &SourceFile, range: Range<usize>, macros: &[Symbol]) -> Result<Vec<Edit>, Diag> {
    only_in(id, file, range, macros, &format_with(id, file, LIMIT, macros)?.text)
}

pub fn only_in(id: FileId, file: &SourceFile, range: Range<usize>, macros: &[Symbol], formatted: &str) -> Result<Vec<Edit>, Diag> {
    let macros = &[macros, &bodies::declared(id, file)].concat()[..];
    let (mut ast, problems) = dream_parse::parse_as_written(id, file);
    bodies::read(&mut ast, macros);
    let Some(units) = units_around(&ast, file.base, range.clone()) else { return Ok(vec![]) };
    let mut chosen = edits(&file.text, formatted);
    chosen.retain(|e| e.range.end >= units.start && (e.range.start < units.end || e.range.end <= range.end) && !(e.range.end == units.start && e.range.is_empty()));
    verify(id, file, &ast, &problems, &apply(&file.text, &chosen), macros)?;
    Ok(chosen)
}

fn verify(id: FileId, file: &SourceFile, ast: &Ast, problems: &[Diag], text: &str, macros: &[Symbol]) -> Result<(), Diag> {
    let refusal = |at: usize| {
        let at = ast.tokens.get(at).map_or(Span::NONE, |t| t.span());
        Diag::error("E0999", at, "formatting would change what this means, so the file was left alone")
    };
    let mut lexed = lexer::lex(text, file.base);
    if let Some(at) = first_change(&ast.tokens, &lexed.tokens) {
        return Err(refusal(at));
    }
    if !lexed.damaged.is_none() {
        let moved = |p: u32| lexed.tokens.iter().zip(ast.tokens.iter()).find_map(|(new, old)| if new.lo == p { Some(old.lo) } else { (new.hi == p).then_some(old.hi) });
        lexed.damaged = Span::new(moved(lexed.damaged.lo).unwrap_or(lexed.damaged.lo), moved(lexed.damaged.hi).unwrap_or(u32::MAX));
    }
    for (new, old) in lexed.tokens.iter_mut().zip(ast.tokens.iter()) {
        (new.lo, new.hi) = (old.lo, old.hi);
    }
    let (mut again, diags) = dream_parse::parse_lexed(id, lexed, dream_parse::Manner::AsWritten);
    bodies::read(&mut again, macros);
    if diags.len() == problems.len() && diags.iter().zip(problems).all(|(a, b)| a.code == b.code) && again.same_tree(ast) { Ok(()) } else { Err(refusal(0)) }
}

fn first_change(before: &[Token], after: &[Token]) -> Option<usize> {
    let same = |a: &Token, b: &Token| a.kind == b.kind && (a.val == b.val || a.kind.is_open());
    let n = before.len().min(after.len());
    (0..n).find(|i| !same(&before[*i], &after[*i])).or((before.len() != after.len()).then_some(n))
}

fn is_unbalanced(d: &Diag) -> bool {
    matches!(d.code, "E0001" | "E0002" | "E0003")
}

fn damaged_regions(ast: &Ast, problems: &[Diag]) -> Vec<Region> {
    let last = ast.tokens.len() - 1;
    let mut found = vec![];
    let broken_from = |at: usize| {
        let whole = ast.root.iter().map(|i| ast.items[*i].tokens.range());
        whole.filter(|r| r.contains(&at) || r.end <= at).map(|r| if r.end <= at { r.end } else { r.start }).max().unwrap_or(0)
    };
    for d in problems.iter().filter(|d| d.is_error()) {
        let at = ast.tokens.partition_point(|t| t.hi <= d.span.lo).min(last);
        let unbalanced = is_unbalanced(d);
        let ranges = ast.items.raw.iter().map(|i| i.tokens.range());
        let around = ranges.filter(|r| r.contains(&at)).min_by_key(|r| r.len());
        let mut region = around.unwrap_or_else(|| {
            let ends = ast.root.iter().map(|i| ast.items[*i].tokens.range());
            ends.fold(0..last, |gap, item| if item.end <= at { gap.start.max(item.end)..gap.end } else if item.start > at { gap.start..gap.end.min(item.start) } else { gap })
        });
        if unbalanced {
            region.start = broken_from(at).min(region.start);
            region.end = last;
        }
        if !region.is_empty() {
            found.push(region);
        }
    }
    let is_open = |t: &Token| t.kind.is_open() && t.close_index() >= last;
    if problems.iter().any(is_unbalanced) && let Some(at) = ast.tokens.iter().position(is_open) {
        found.push(broken_from(at)..last);
    }
    if !found.is_empty() {
        let mut from = 0;
        for i in &ast.root {
            let item = ast.items[*i].tokens.range();
            if item.start > from {
                found.push(from..item.start);
            }
            from = from.max(item.end);
        }
        if from < last {
            found.push(from..last);
        }
        for s in strings_with_holes(ast) {
            for r in found.iter_mut().filter(|r| r.start < s.end && s.start < r.end) {
                *r = r.start.min(s.start)..r.end.max(s.end);
            }
        }
    }
    found.sort_by_key(|r| (r.start, std::cmp::Reverse(r.end)));
    let mut out: Vec<Region> = vec![];
    for r in found {
        match out.last_mut() {
            Some(before) if r.start < before.end || r.start == before.end && !ast.tokens[r.start].nl => before.end = before.end.max(r.end),
            _ => out.push(Region { start: r.start, end: r.end }),
        }
    }
    out
}

fn strings_with_holes(ast: &Ast) -> Vec<Range<usize>> {
    let last = ast.tokens.len() - 1;
    let mut found: Vec<Range<usize>> = vec![];
    let mut depth = 0;
    for (i, t) in ast.tokens.iter().enumerate() {
        match t.kind {
            TokenKind::StrHead => {
                if depth == 0 {
                    found.push(i..last);
                }
                depth += 1;
            }
            TokenKind::StrTail if depth > 0 => {
                depth -= 1;
                if depth == 0 {
                    found.last_mut().unwrap().end = i + 1;
                }
            }
            _ => {}
        }
    }
    found
}

fn units_around(ast: &Ast, base: u32, range: Range<usize>) -> Option<Range<usize>> {
    let (lo, hi) = (base + range.start as u32, base + range.end as u32);
    let touched: Vec<&Token> = ast.tokens.iter().filter(|t| t.kind != TokenKind::Eof && t.hi > lo && t.lo < hi.max(lo + 1)).collect();
    let (first, last) = (touched.first()?.lo, touched.last()?.hi);
    let items = ast.items.raw.iter().map(|i| i.span);
    let arms = ast.arms.raw.iter().map(|a| ast.pats[a.pat].span.to(ast.exprs[a.body].span));
    let blocks = ast.exprs.raw.iter().filter_map(|e| match e.kind {
        dream_ast::ExprKind::Block { tail, .. } if tail.is_some() => Some(ast.exprs[tail].span),
        _ => None,
    });
    let units: Vec<Span> = items.chain(ast.stmts.raw.iter().map(|s| s.span)).chain(arms).chain(blocks).filter(|u| u.lo < last && u.hi > first).collect();
    let around = units.iter().filter(|u| u.lo <= first && u.hi >= last).min_by_key(|u| u.hi - u.lo);
    let inside = |u: &&Span| around.is_none_or(|a| a.lo <= u.lo && u.hi <= a.hi && a != *u);
    let from = units.iter().filter(inside).map(|u| u.lo).min().filter(|lo| *lo <= first);
    let to = units.iter().filter(inside).map(|u| u.hi).max().filter(|hi| *hi >= last);
    let chosen = match (from, to, around) {
        (Some(from), Some(to), _) => Span::new(from, to),
        (_, _, Some(around)) => *around,
        _ => Span::new(first, last),
    };
    Some((chosen.lo - base) as usize..(chosen.hi - base) as usize)
}
