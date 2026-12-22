mod layout;
mod roles;
#[cfg(test)]
mod tests;

use dream_ast::{Ast, Token, TokenKind};
use dream_base::{Diag, FileId, SourceFile, Span};

pub fn format(id: FileId, file: &SourceFile) -> Result<String, Vec<Diag>> {
    let (ast, diags) = dream_parse::parse_file(id, file);
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    let out = layout::Layout::new(file, &ast).run();
    let (again, problems) = dream_parse::parse_lexed(id, dream_parse::lexer::lex(&out, 0), false);
    let sizes = |a: &Ast| [a.items.len(), a.stmts.raw.len(), a.exprs.len(), a.pats.len(), a.tys.len()];
    let changed = first_change(&ast.tokens, &again.tokens).or((!problems.is_empty() || sizes(&ast) != sizes(&again)).then_some(0));
    if let Some(i) = changed {
        let at = ast.tokens.get(i).map_or(Span::NONE, |t| t.span());
        return Err(vec![Diag::error("E0017", at, "formatting would change what this means, so the file was left alone")]);
    }
    Ok(out)
}

fn first_change(before: &[Token], after: &[Token]) -> Option<usize> {
    let same = |a: &Token, b: &Token| a.kind == b.kind && a.val == b.val && a.nl == b.nl;
    let n = before.len().min(after.len());
    (0..n).find(|i| !same(&before[*i], &after[*i]) && before[*i].kind != TokenKind::Eof).or((before.len() != after.len()).then_some(n))
}
