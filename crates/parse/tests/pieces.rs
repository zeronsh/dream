use dream_ast::{ExprId, Sheet};
use dream_base::SourceMap;
use std::path::{Path, PathBuf};

fn programs(directory: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            programs(&path, found);
        } else if path.extension().is_some_and(|e| e == "dream") {
            found.push(path);
        }
    }
}

fn same_as_whole(name: &Path, text: &str, pieces: usize) -> Option<bool> {
    let mut sources = SourceMap::default();
    sources.add("before.dream", "before", "const BEFORE: u32 = 1\n");
    let id = sources.add(name, "a", text);
    let (whole, diags) = dream_parse::parse_whole(id, sources.file(id));
    let joined = dream_parse::parse_in_pieces(id, sources.file(id), pieces);
    if !diags.is_empty() {
        assert!(joined.is_none(), "{} has errors only as a whole", name.display());
        return None;
    }
    let joined = joined?;
    assert!(joined.same_tree(&whole), "{} in {pieces} pieces has another tree", name.display());
    assert!(joined.tokens == whole.tokens && joined.sites == whole.sites, "{} in {pieces} pieces has other tokens", name.display());
    Some(true)
}

#[test]
fn a_file_parsed_in_pieces_is_the_file_parsed_as_a_whole() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = vec![];
    ["std", "examples", "tests", "bench"].iter().for_each(|d| programs(&root.join(d), &mut files));
    let mut joined = 0;
    for file in &files {
        let Ok(text) = std::fs::read_to_string(file) else { continue };
        for pieces in [2, 3, 7, 40] {
            joined += same_as_whole(file, &text, pieces).is_some() as usize;
        }
    }
    assert!(joined > files.len(), "only {joined} of {} files were cut", files.len());
}

#[test]
fn a_folded_tree_unfolds_as_it_was() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = vec![];
    ["std", "packages", "examples", "tests", "bench"].iter().for_each(|d| programs(&root.join(d), &mut files));
    let mut with_errors = 0;
    for file in &files {
        let Ok(text) = std::fs::read_to_string(file) else { continue };
        let mut sources = SourceMap::default();
        sources.add("before.dream", "before", "const BEFORE: u32 = 1\n");
        let id = sources.add(file, "a", &text[..]);
        let (mut ast, diags) = dream_parse::parse_whole(id, sources.file(id));
        with_errors += !diags.is_empty() as usize;
        let (folded, found) = dream_parse::parse_folded(id, sources.file(id));
        for first in [0, 1, 63, 64, 200] {
            let mut seen = vec![];
            folded.exprs.each_from(first, |i, e| seen.push((i, *e)));
            assert!(seen.iter().eq(ast.exprs.raw.iter().enumerate().skip(first).map(|(i, e)| (i, *e)).collect::<Vec<_>>().iter()), "from {first} of {}", file.display());
        }
        assert!(folded.tokens == ast.tokens && folded.same_tree(&ast) && found.len() == diags.len(), "{}", file.display());
        let again = ast.tokens[..ast.tokens.len().min(9)].to_vec();
        ast.tokens.extend(again);
        let mut sheet = Sheet::from(ast.clone());
        for step in [1, 7, 97] {
            sheet.fold();
            let (n, exprs) = (ast.tokens.len(), ast.exprs.len());
            assert!(sheet.tokens.len() == n && sheet.tokens.get(n).is_none() && sheet.tokens.get(n..n + 1).is_none() && sheet.tokens[n..].is_empty());
            let look = |skip: usize| {
                for i in (skip..n).step_by(step).rev() {
                    let end = n.min(i + skip * step);
                    assert!(sheet.tokens[i] == ast.tokens[i] && sheet.tokens[i..end] == ast.tokens[i..end], "token {i} of {}", file.display());
                }
                for i in (skip..exprs).step_by(step).map(|i| ExprId(i as u32)) {
                    assert!(format!("{:?}", sheet.exprs[i]) == format!("{:?}", ast.exprs[i]), "{i} of {}", file.display());
                }
            };
            std::thread::scope(|s| [0, 1, 2].map(|skip| s.spawn(move || look(skip))).map(|t| t.join().unwrap()));
        }
        for _ in 0..3 {
            sheet.fold();
            assert!(sheet.same_tree(&ast) && sheet.tokens == ast.tokens, "{}", file.display());
        }
        let first = ast.tokens[0];
        sheet.fold();
        sheet.tokens.push(first);
        ast.tokens.push(first);
        assert!(sheet.clone().tokens == ast.tokens);
        sheet.fold();
        assert!(sheet.tokens == ast.tokens && sheet.same_tree(&ast), "{}", file.display());
    }
    assert!(with_errors > 100 && with_errors < files.len() / 2, "{with_errors} of {} files with errors", files.len());
}

#[test]
fn text_that_only_looks_like_the_end_of_an_item_is_not_cut() {
    let item = "fn f() -> u32 {\n    1\n}\n";
    let name = Path::new("looks.dream");
    for middle in ["const TEXT: str = \"\n}\nfn g() {}\n}\nfn h() {}\n\"\n", "/*\n}\nfn g() {\n}\n*/\n", "const RAW: str = r#\"\n}\nfn g() {\"\n}\nfn h() {}\n\"#\n", "fn g(x: u32) -> u32 {\n    let y = if x > 1 {\n    2\n}\nelse {\n    3\n}\ny\n}\n"] {
        for pieces in 2..30 {
            same_as_whole(name, &(item.repeat(3) + middle + &item.repeat(3)), pieces);
        }
    }
    assert_eq!(same_as_whole(name, &item.repeat(100), 8), Some(true));
}
