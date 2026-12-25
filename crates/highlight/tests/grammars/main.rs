mod engine;
mod files;
mod queries;
mod regex;
mod textmate;
mod tree_sitter;
mod words;

use dream_ast::TokenKind::*;
use dream_ast::{FnFlavor, Item, ItemKind};
use dream_base::{Diag, SourceMap, par::par_map};
use dream_highlight::{Class, Modifiers, Piece};
use std::collections::BTreeMap;
use std::ops::Range;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn editors() -> PathBuf {
    root().join("editors")
}

fn dream_files() -> Vec<(PathBuf, String)> {
    let mut found = vec![];
    let mut pending: Vec<PathBuf> = ["std", "examples", "tests", "bench", "crates"].iter().map(|d| root().join(d)).collect();
    while let Some(dir) = pending.pop() {
        for path in std::fs::read_dir(&dir).into_iter().flatten().flatten().map(|e| e.path()) {
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "dream") {
                found.push(path);
            }
        }
    }
    assert!(found.len() > 500);
    found.sort();
    found.into_iter().filter_map(|p| Some((p.clone(), std::fs::read_to_string(p).ok()?))).collect()
}

fn compiler_says(text: &str) -> (Vec<Piece>, bool) {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let (ast, diags) = dream_parse::parse_file(id, sources.file(id));
    (dream_highlight::highlight(sources.file(id), &ast, None), !diags.iter().any(Diag::is_error))
}

fn is_certain(c: Class) -> bool {
    use Class::*;
    matches!(c, Keyword | Contract | Comment | String | Char | Escape | Interpolation | Format | Number | Literal | Label)
}

fn alike(a: Class, b: Option<Class>) -> bool {
    use Class::*;
    let family = |c| match c {
        Method => Function,
        Error | Trait => Type,
        c => c,
    };
    b.is_some_and(|b| family(a) == family(b))
}

fn compare(text: &str, wanted: &[Piece], given: &[(Range<usize>, Class)]) -> (Vec<(usize, Class, Option<Class>)>, usize) {
    let mut class_at = vec![None; text.len()];
    for (range, class) in given {
        class_at[range.clone()].fill(Some(*class));
    }
    let mut wrong = vec![];
    let mut same = 0;
    for p in wanted {
        let other = p.range.clone().map(|i| class_at[i]).find(|c| !alike(p.class, *c));
        let certain = is_certain(p.class) && !matches!(&text[p.range.clone()], "result" | "old");
        let strict = certain || p.modifiers.has(Modifiers::DECLARATION) && !matches!(p.class, Class::Variable | Class::Parameter | Class::Field | Class::TypeParam | Class::Variant);
        match other {
            None => same += 1,
            Some(c) if strict || c.is_some_and(is_certain) => wrong.push((p.range.start, p.class, c)),
            Some(_) => {}
        }
    }
    (wrong, same)
}

fn agreement(name: &str, files: &[(PathBuf, String)], classes: impl Fn(usize) -> Vec<(Range<usize>, Class)> + Sync) {
    let found = par_map(files.len(), 1, |i| {
        let (path, text) = &files[i];
        let (wanted, clean) = compiler_says(text);
        let (wrong, alike) = compare(text, &wanted, &classes(i));
        (path, text, clean, wrong, alike, wanted.len())
    });
    let mut kinds: BTreeMap<(Class, Option<Class>), usize> = BTreeMap::new();
    let mut shown = vec![];
    let (mut same, mut all, mut checked) = (0, 0, 0);
    for (path, text, clean, wrong, alike, total) in &found {
        (same, all) = (same + alike, all + total);
        if !clean {
            continue;
        }
        checked += 1;
        for (at, wanted, given) in wrong {
            *kinds.entry((*wanted, *given)).or_default() += 1;
            let line = text[..*at].matches('\n').count();
            shown.push(format!("{}:{}: {} for the compiler, {} here: {}", path.display(), line + 1, wanted.name(), given.map_or("nothing", |c| c.name()), text.lines().nth(line).unwrap_or("")));
        }
    }
    println!("{name}: {checked} of {} files checked, {same} of {all} names and tokens have the same class", files.len());
    assert!(checked > 500 && same * 100 > all * 90);
    assert!(shown.is_empty(), "{} differences: {kinds:?}\n{}", shown.len(), shown[..shown.len().min(60)].join("\n"));
}

#[test]
fn the_textmate_grammar_agrees_with_the_compiler() {
    let engine = engine::Engine::new(&textmate::grammar());
    let class_of: BTreeMap<String, Class> = Class::ALL.iter().rev().map(|c| (textmate::scope(*c), *c)).collect();
    let files = dream_files();
    agreement("textmate", &files, |i| engine.scopes(&files[i].1).into_iter().map(|s| (s.range, class_of[&s.name])).collect());
}

fn declarations(text: &str) -> Vec<(&'static str, Range<usize>)> {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let base = sources.file(id).base as usize;
    let (ast, _) = dream_parse::parse_file(id, sources.file(id));
    let place = |it: &Item| {
        let (kind, start) = match it.kind {
            ItemKind::Fn(f) if f.flavor != FnFlavor::Macro && !f.body_tokens.is_empty() => ("function_declaration", KwFn),
            ItemKind::Struct { .. } => ("struct_declaration", KwStruct),
            ItemKind::Enum { .. } => ("enum_declaration", KwEnum),
            ItemKind::Trait { .. } => ("trait_declaration", KwTrait),
            ItemKind::Service { .. } => ("service_declaration", KwService),
            ItemKind::Impl { .. } => ("impl_block", KwImpl),
            ItemKind::Law { .. } => ("law_declaration", Ident),
            ItemKind::Test { .. } => ("test_declaration", Ident),
            _ => return None,
        };
        let tokens = &ast.tokens[it.tokens.range()];
        let after = ast.attrs[it.attrs].last().map_or(0, |a| a.span.hi);
        let mut first = tokens.iter().position(|t| t.kind == start && t.lo >= after)?;
        first -= matches!(it.kind, ItemKind::Struct { linear: true, .. }) as usize;
        Some((kind, tokens[first].lo as usize - base..tokens.last()?.hi as usize - base))
    };
    ast.items.raw.iter().filter_map(place).collect()
}

struct Tree {
    leaves: Vec<(Range<usize>, Class)>,
    declarations: Vec<(String, Range<usize>)>,
}

fn parser_says(parser: &Path, files: &[(PathBuf, String)]) -> Vec<Result<Tree, usize>> {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let program = folder.join("dream-tree-sitter");
    let here = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/grammars/driver.c");
    let built = Command::new("cc").args(["-O1", "-o"]).arg(&program).arg(format!("-DPARSER=\"{}\"", parser.display())).arg(here).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let mut child = Command::new(program).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut to = child.stdin.take().unwrap();
    let paths: String = files.iter().map(|f| format!("{}\n", f.0.display())).collect();
    let writer = std::thread::spawn(move || to.write_all(paths.as_bytes()));
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(output.status.success());
    let output = String::from_utf8(output.stdout).unwrap();
    let rows = queries::rows();
    let parts: Vec<&str> = output.split("@@ ").skip(1).collect();
    par_map(files.len(), 1, |i| {
        let (first, rest) = parts[i].split_once('\n').unwrap();
        if first != "ok" {
            return Err(first.parse().unwrap());
        }
        let leaf = |line: &str| {
            let [from, to, node, parent, field] = line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
            let (node, parent) = if node == "_" { (parent, "") } else { (node, parent) };
            let range = from.parse().unwrap()..to.parse().unwrap();
            queries::class_of(&rows, node, parent, field, &files[i].1[range.clone()]).map(|c| (range, c))
        };
        let declaration = |line: &str| {
            let (range, name) = line.split_once(" #")?;
            let (from, to) = range.split_once(' ')?;
            Some((name.split(' ').next()?.to_owned(), from.parse().ok()?..to.parse().ok()?))
        };
        Ok(Tree { leaves: rest.lines().filter(|l| !l.contains(" #")).filter_map(leaf).collect(), declarations: rest.lines().filter_map(declaration).collect() })
    })
}

#[test]
#[cfg_attr(windows, ignore = "the parser is built with cc, which Windows does not bring")]
fn the_tree_sitter_grammar_agrees_with_the_compiler() {
    let files = dream_files();
    let found = parser_says(&editors().join("tree-sitter/src/parser.c"), &files);
    let refused: Vec<String> = files.iter().zip(&found).filter(|(f, _)| compiler_says(&f.1).1).filter_map(|(f, r)| {
        let at = *r.as_ref().err()?;
        Some(format!("{}:{}: {}", f.0.display(), f.1[..at].matches('\n').count() + 1, f.1[at..].lines().next().unwrap_or("")))
    }).collect();
    assert!(refused.is_empty(), "the grammar refuses\n{}", refused.join("\n"));
    agreement("tree-sitter", &files, |i| found[i].as_ref().map_or(vec![], |t| t.leaves.clone()));
    let mut count = 0;
    let mut wrong = vec![];
    for ((path, text), tree) in files.iter().zip(&found).filter(|(f, _)| compiler_says(&f.1).1) {
        let Ok(tree) = tree else { continue };
        for (kind, range) in declarations(text) {
            count += 1;
            if !tree.declarations.iter().any(|d| d.0 == kind && d.1 == range) {
                wrong.push(format!("{}:{}: {kind} {}", path.display(), text[..range.start].matches('\n').count() + 1, text[range].lines().next().unwrap_or("")));
            }
        }
    }
    println!("tree-sitter: {count} declarations");
    assert!(count > 5000 && wrong.is_empty(), "{} of {count} declarations begin or end elsewhere\n{}", wrong.len(), wrong[..wrong.len().min(40)].join("\n"));
}
