use dream_base::SourceMap;
use std::time::Instant;

fn renamed(text: &str, n: usize) -> String {
    let mut out = String::with_capacity(text.len() * 11 / 10);
    let mut word = String::new();
    for c in text.chars().chain(['\0']) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        out.push_str(&word);
        if word.len() > 5 && word.as_bytes()[0].is_ascii_lowercase() && dream_ast::TokenKind::keyword(dream_base::Symbol::intern(&word)).is_none() && word.len().is_multiple_of(2) && word != "expect" {
            out.push_str(&(n % 97).to_string());
        }
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

fn best(runs: usize, mut f: impl FnMut()) -> f64 {
    (0..runs)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_secs_f64()
        })
        .fold(f64::MAX, f64::min)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let text = if args.is_empty() {
        let unit = include_str!("../testdata/design.dream");
        (0..2000).map(|n| renamed(unit, n)).collect::<String>()
    } else {
        args.iter().map(|p| std::fs::read_to_string(p).unwrap()).collect()
    };
    measure("whole", &text);
    let cut = |n: usize| text.match_indices("\n}\n").map(|(i, _)| i + 3).find(|i| *i >= n).unwrap_or(text.len());
    measure("256k", &text[..cut(256 << 10)]);
    measure("32k", &text[..cut(32 << 10)]);
}

fn measure(name: &str, text: &str) {
    let lines = text.lines().count() as f64;
    let mut sm = SourceMap::default();
    let id = sm.add("big.dream", "big", text);
    let file = sm.file(id);
    let (ast, diags) = dream_parse::parse_file(id, file);
    println!("{name}: {} lines, {} bytes, {} tokens, {} exprs, {} errors", lines, file.text.len(), ast.tokens.len(), ast.exprs.len(), diags.len());
    #[cfg(debug_assertions)]
    println!("Token {} Expr {} Item {} Stmt {} Pat {} Ty {}", size_of::<dream_ast::Token>(), size_of::<dream_ast::Expr>(), size_of::<dream_ast::Item>(), size_of::<dream_ast::Stmt>(), size_of::<dream_ast::Pat>(), size_of::<dream_ast::Ty>());
    drop(ast);
    let inner = ((4 << 20) / file.text.len()).max(1);
    let lex = best(25, || (0..inner).for_each(|_| drop(std::hint::black_box(dream_parse::lexer::lex(&file.text, file.base))))) / inner as f64;
    let all = best(25, || (0..inner).for_each(|_| drop(std::hint::black_box(dream_parse::parse_file(id, file))))) / inner as f64;
    println!("lex   {:7.2} M lines/s {:7.0} MB/s", lines / lex / 1e6, file.text.len() as f64 / lex / 1e6);
    println!("parse {:7.2} M lines/s {:7.0} MB/s", lines / all / 1e6, file.text.len() as f64 / all / 1e6);
}
