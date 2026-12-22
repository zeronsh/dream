use crate::queries::{Editor, highlights};
use crate::{editors, textmate, tree_sitter};
use dream_base::hash::hash_bytes;
use dream_base::json::{Json, Quoted};
use dream_highlight::{Class, Modifiers};
use std::path::Path;
use std::process::Command;

const HOW: &str = "`DREAM_BLESS=1 cargo test -p dream-highlight --test grammars` writes the files of the editors again; it needs `tree-sitter` 0.25 or later, from https://github.com/tree-sitter/tree-sitter/releases, on the PATH or named by TREE_SITTER";

fn pretty(x: &Json, depth: usize, out: &mut String) {
    let line = |out: &mut String, depth: usize| *out += &format!("\n{}", "  ".repeat(depth));
    let flat = x.to_string();
    let small = |x: &Json| !matches!(x, Json::List(l) if l.iter().any(|x| matches!(x, Json::Object(_))));
    match x {
        Json::List(items) if !items.is_empty() && !(small(x) && flat.len() < 100) => {
            out.push('[');
            for (i, x) in items.iter().enumerate() {
                *out += if i > 0 { "," } else { "" };
                line(out, depth + 1);
                pretty(x, depth + 1, out);
            }
            line(out, depth);
            out.push(']');
        }
        Json::Object(fields) if !fields.is_empty() && !(flat.len() < 100 && fields.iter().all(|f| !matches!(f.1, Json::Object(_) | Json::List(_)))) => {
            out.push('{');
            for (i, (name, x)) in fields.iter().enumerate() {
                *out += if i > 0 { "," } else { "" };
                line(out, depth + 1);
                *out += &format!("{}: ", Quoted(name));
                pretty(x, depth + 1, out);
            }
            line(out, depth);
            out.push('}');
        }
        Json::Object(fields) if !fields.is_empty() => {
            let fields: Vec<String> = fields.iter().map(|(n, x)| format!("{}: {x}", Quoted(n))).collect();
            *out += &format!("{{ {} }}", fields.join(", "));
        }
        _ => *out += &flat,
    }
}
fn printed(x: &Json) -> String {
    let mut out = String::new();
    pretty(x, 0, &mut out);
    out + "\n"
}

fn without_comments(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = String::new();
    let (mut i, mut from) = (0, 0);
    while i < b.len() {
        match b[i] {
            q @ (b'"' | b'\'') => {
                i += 1;
                while b[i] != q {
                    i += 1 + (b[i] == b'\\') as usize;
                }
                i += 1;
            }
            b'/' if matches!(b[i + 1], b'/' | b'*') => {
                out += &text[from..i];
                let end = if b[i + 1] == b'/' { "\n" } else { "*/" };
                i += text[i..].find(end).unwrap() + if end == "\n" { 0 } else { 2 };
                from = i;
            }
            _ => i += 1,
        }
    }
    out += &text[from..];
    let mut lines: Vec<&str> = vec![];
    for l in out.lines().map(str::trim_end) {
        if !(l.is_empty() && lines.last().is_none_or(|p| p.is_empty())) {
            lines.push(l);
        }
    }
    lines.join("\n") + "\n"
}

fn is_custom(token_type: &str) -> bool {
    matches!(token_type, "contract" | "effect" | "error")
}

fn package(before: &Json) -> Json {
    let mut types: Vec<Class> = vec![];
    for c in Class::ALL.iter().filter(|c| !c.token_type().is_empty()) {
        if !types.iter().any(|t| t.token_type() == c.token_type()) {
            types.push(*c);
        }
    }
    let kinds = types.iter().filter(|c| is_custom(c.token_type())).map(|c| {
        let (parent, about) = match c.token_type() {
            "contract" => ("keyword", "a word of a contract or a law"),
            "effect" => ("interface", "a service that a function needs"),
            _ => ("type", "an error that a function fails with"),
        };
        Json::object([("id", c.token_type().into()), ("superType", parent.into()), ("description", about.into())])
    });
    let kinds: Json = kinds.collect::<Vec<_>>().into();
    let modifiers = Modifiers::ALL.iter().filter(|m| matches!(m.2, "mutable" | "moved")).map(|m| {
        let about = if m.2 == "mutable" { "a variable that can change" } else { "a use that gives the value away" };
        Json::object([("id", m.2.into()), ("description", about.into())])
    });
    let modifiers: Json = modifiers.collect::<Vec<_>>().into();
    let mut scopes: Vec<(String, Json)> = types.iter().map(|c| (c.token_type().to_owned(), vec![textmate::scope(*c)].into())).collect();
    scopes.push(("variable.readonly".into(), vec![textmate::scope(Class::Constant)].into()));
    let scopes = vec![Json::object([("language", "dream".into()), ("scopes", Json::Object(scopes))])].into();
    let mut after = before.clone();
    let Json::Object(fields) = &mut after else { panic!("package.json is not an object") };
    let Json::Object(contributes) = &mut fields.iter_mut().find(|f| f.0 == "contributes").unwrap().1 else { panic!("nothing is contributed") };
    contributes.retain(|c| !c.0.starts_with("semanticToken"));
    contributes.extend([("semanticTokenTypes".into(), kinds), ("semanticTokenModifiers".into(), modifiers), ("semanticTokenScopes".into(), scopes)]);
    after
}

fn token_rules() -> Json {
    let rule = |kind: &str, styles: Vec<&str>| Json::object([("token_type", kind.into()), ("style", styles.into())]);
    let mutable = Json::object([("token_modifiers", vec!["mutable"].into()), ("underline", true.into())]);
    vec![rule("contract", vec!["keyword.contract", "keyword"]), rule("effect", vec!["type.effect", "type.interface", "type"]), rule("error", vec!["type.error", "type"]), rule("label", vec!["label"]), mutable].into()
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_default()
}

fn make_parser(grammar: &str, target: &Path) {
    let program = std::env::var("TREE_SITTER").unwrap_or("tree-sitter".into());
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("parser");
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(folder.join("src")).unwrap();
    std::fs::write(folder.join("grammar.json"), grammar).unwrap();
    let made = Command::new(program).args(["generate", "--abi", "14", "-o", "src", "grammar.json"]).current_dir(&folder).output().expect(HOW);
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    std::fs::create_dir_all(target.join("tree_sitter")).unwrap();
    for name in ["parser.c", "tree_sitter/parser.h"] {
        std::fs::write(target.join(name), without_comments(&read(&folder.join("src").join(name)))).unwrap();
    }
}

#[test]
fn the_files_of_the_editors_are_what_the_compiler_says() {
    let bless = std::env::var_os("DREAM_BLESS").is_some();
    let grammar = printed(&tree_sitter::grammar());
    let made_from = format!("{:016x}\n", hash_bytes(grammar.as_bytes()));
    let parser = editors().join("tree-sitter/src");
    if bless && read(&parser.join("grammar.hash")) != made_from {
        make_parser(&grammar, &parser);
    }
    let manifest = Json::parse(&read(&editors().join("vscode/package.json"))).unwrap();
    let files = [
        ("tree-sitter/src/grammar.json", grammar),
        ("tree-sitter/src/grammar.hash", made_from),
        ("tree-sitter/queries/highlights.scm", highlights(Editor::Standard)),
        ("neovim/queries/dream/highlights.scm", highlights(Editor::Standard)),
        ("zed/languages/dream/highlights.scm", highlights(Editor::Zed)),
        ("zed/languages/dream/semantic_token_rules.json", printed(&token_rules())),
        ("helix/queries/dream/highlights.scm", highlights(Editor::Helix)),
        ("vscode/syntaxes/dream.tmLanguage.json", printed(&textmate::grammar())),
        ("vscode/package.json", printed(&package(&manifest))),
    ];
    let mut stale = vec![];
    for (name, wanted) in files {
        let path = editors().join(name);
        if read(&path) != wanted {
            stale.push(name);
            if bless {
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, wanted).unwrap();
            }
        }
    }
    assert!(bless || stale.is_empty(), "the compiler has changed and {} are out of date: {HOW}", stale.join(", "));
}

#[test]
fn comments_are_taken_out() {
    assert_eq!(without_comments("/* a */\nint x = '\"'; // b\n\n\nchar *s = \"/* \\\" */\";\n"), "int x = '\"';\n\nchar *s = \"/* \\\" */\";\n");
}
