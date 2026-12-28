use dream_ast::{Ast, ExprId, ExprKind, FnFlavor, ItemKind, PatKind, Path, TokenKind, TokenRange, TyKind};
use dream_base::{FileId, SourceFile, Symbol, sym};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroBody {
    pub open: usize,
    pub block: ExprId,
}

pub fn read(ast: &mut Ast, macros: &[Symbol]) -> Vec<MacroBody> {
    let mut found = vec![];
    if macros.is_empty() {
        return found;
    }
    let tokens = std::mem::take(&mut ast.tokens);
    let mut seen = [0; 4];
    loop {
        let calls = calls(ast, &mut seen);
        if calls.is_empty() {
            break;
        }
        for (path, inside) in calls {
            let whole = TokenRange { start: inside.start - 1, end: inside.end + 1 };
            let is_one = macros.contains(&Symbol::intern(&ast.path_string(path))) && inside.end as usize + 1 < tokens.len();
            if is_one && dream_parse::parse_block_as_written(&mut Ast::default(), &tokens, whole).is_some() {
                let block = dream_parse::parse_block_as_written(ast, &tokens, whole).unwrap();
                found.push(MacroBody { open: whole.start as usize, block });
            }
        }
    }
    ast.tokens = tokens;
    found
}

pub fn calls(ast: &Ast, seen: &mut [usize; 4]) -> Vec<(Path, TokenRange)> {
    let mut out = vec![];
    out.extend(ast.items.raw[seen[0]..].iter().filter_map(|i| if let ItemKind::MacroCall { path, tokens } = i.kind { Some((path, tokens)) } else { None }));
    out.extend(ast.exprs.raw[seen[1]..].iter().filter_map(|e| if let ExprKind::MacroCall { path, tokens } = e.kind { Some((path, tokens)) } else { None }));
    out.extend(ast.tys.raw[seen[2]..].iter().filter_map(|t| if let TyKind::MacroCall { path, tokens } = t.kind { Some((path, tokens)) } else { None }));
    out.extend(ast.pats.raw[seen[3]..].iter().filter_map(|p| if let PatKind::MacroCall { path, tokens } = p.kind { Some((path, tokens)) } else { None }));
    *seen = [ast.items.len(), ast.exprs.len(), ast.tys.len(), ast.pats.len()];
    out
}

pub fn laid_out(ast: &Ast) -> impl Iterator<Item = (Symbol, Option<Symbol>)> {
    ast.items.raw.iter().filter(|i| matches!(i.kind, ItemKind::Fn(f) if f.flavor == FnFlavor::Macro)).filter_map(|i| {
        let mark = ast.attrs[i.attrs].iter().find(|a| a.name.sym == sym::FORMAT)?;
        let by = ast.expr_lists[mark.args].first().and_then(|e| if let ExprKind::Path(p) = ast.exprs[*e].kind { ast.single_ident(p) } else { None });
        (mark.args.is_empty() || by.is_some()).then_some((i.name.sym, by.map(|n| n.sym)))
    })
}

pub fn may_lay_out(text: &str) -> bool {
    text.contains("@format") && text.contains("macro ")
}

pub fn declared(id: FileId, file: &SourceFile) -> Vec<Symbol> {
    if may_lay_out(&file.text) { laid_out(&dream_parse::parse_as_written(id, file).0).filter(|m| m.1.is_none()).map(|m| m.0).collect() } else { vec![] }
}

pub fn called(ast: &Ast) -> Vec<Vec<Symbol>> {
    let tokens = &ast.tokens;
    let mut out: Vec<Vec<Symbol>> = vec![];
    for i in 1..tokens.len().saturating_sub(1) {
        if tokens[i].kind != TokenKind::Bang || tokens[i + 1].kind != TokenKind::LBrace || tokens[i - 1].kind != TokenKind::Ident {
            continue;
        }
        let mut path = vec![tokens[i - 1].sym()];
        let mut at = i - 1;
        while at > 1 && tokens[at - 1].kind == TokenKind::Dot && tokens[at - 2].kind == TokenKind::Ident {
            at -= 2;
            path.insert(0, tokens[at].sym());
        }
        if !out.contains(&path) {
            out.push(path);
        }
    }
    out
}
