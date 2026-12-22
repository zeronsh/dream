use dream_ast::token::TokenKind;
use dream_ast::{Ast, ItemId, ItemKind, TyId, TyKind, UseTree};
use dream_base::{List, SourceMap, Symbol};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

const LOADED_WHEN_MENTIONED: [&str; 13] = ["std.derive", "std.float", "std.html", "std.json", "std.map", "std.math", "std.os", "std.rand", "std.regex", "std.sort", "std.sql", "std.task", "std.thread"];
const FLOATS: [&str; 2] = ["f32", "f64"];

struct Module {
    name: String,
    relative: String,
    file: PathBuf,
    ast: Ast,
    sound: bool,
    packed: Option<Vec<u8>>,
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    println!("cargo::rerun-if-changed={}", dir.display());
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for path in entries.flatten().map(|e| e.path()) {
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|e| e == "dream") {
            println!("cargo::rerun-if-changed={}", path.display());
            out.push(path);
        }
    }
}

fn load(root: &Path, file: PathBuf) -> Module {
    let relative = file.strip_prefix(root).unwrap().to_str().unwrap().to_owned();
    let name = relative.trim_end_matches(".dream").replace('/', ".");
    let text = std::fs::read_to_string(&file).unwrap();
    let mut sources = SourceMap::default();
    let id = sources.add(&relative, &name, text);
    let source = sources.file(id);
    let packed = dream_parse::packed::pack(&dream_parse::lexer::lex(&source.text, 0));
    let (ast, diags) = dream_parse::parse_file(id, source);
    Module { name, relative, file, sound: diags.is_empty(), ast, packed }
}

fn leaves(ast: &Ast, tree: &UseTree, prefix: &[&'static str], out: &mut Vec<(Vec<&'static str>, &'static str)>) {
    let mut path = prefix.to_vec();
    path.extend(ast.idents[tree.path].iter().map(|i| i.sym.as_str()));
    if tree.braced {
        ast.uses[tree.children].iter().for_each(|t| leaves(ast, t, &path, out));
    } else {
        let alias = tree.alias.sym.as_str();
        let name = if alias.is_empty() { path.last().copied().unwrap_or("") } else { alias };
        out.push((path, name));
    }
}

fn head(ast: &Ast, ty: TyId) -> Option<&'static str> {
    match ast.tys[ty].kind {
        TyKind::Path(p) => ast.segs[p.segs].last().map(|s| s.name.sym.as_str()),
        _ => None,
    }
}

fn callable_without(own: &[&str], ast: &Ast, items: List<ItemId>) -> Vec<&'static str> {
    let takes_own_type = |item: ItemId| {
        let ItemKind::Fn(f) = ast.items[item].kind else { return false };
        let tokens = &ast.tokens[ast.items[item].tokens.range()];
        ast.params[f.params].iter().filter(|p| p.ty.is_some()).any(|p| {
            let span = ast.tys[p.ty].span;
            tokens.iter().any(|t| t.kind == TokenKind::Ident && (span.lo..span.hi).contains(&t.lo) && own.contains(&t.sym().as_str()))
        })
    };
    ast.item_lists[items].iter().filter(|i| !takes_own_type(**i)).map(|i| ast.items[*i].name.sym.as_str()).collect()
}

fn reachable_without_an_import(m: &Module) -> Option<Vec<&'static str>> {
    let ast = &m.ast;
    let own: Vec<&str> = ast.root.iter().filter(|i| matches!(ast.items[**i].kind, ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::Trait { .. })).map(|i| ast.items[*i].name.sym.as_str()).collect();
    let mentions_own = |item: ItemId, ty: TyId| ast.tys[ty].span.lo < ast.tys[ty].span.hi && ast.tokens[ast.items[item].tokens.range()].iter().any(|t| t.kind == TokenKind::Ident && (ast.tys[ty].span.lo..ast.tys[ty].span.hi).contains(&t.lo) && own.contains(&t.sym().as_str()));
    let is_own = |ty: TyId| head(ast, ty).is_some_and(|h| own.contains(&h));
    let mut found = vec![];
    for i in &ast.root {
        match ast.items[*i].kind {
            ItemKind::Trait { items, .. } => found.extend(callable_without(&own, ast, items)),
            ItemKind::Impl { of, ty, items, .. } if of.is_none() && !is_own(ty) => found.extend(callable_without(&own, ast, items)),
            ItemKind::Impl { of, ty, .. } if of.is_some() && !mentions_own(*i, of) && !is_own(ty) => {
                let float = head(ast, ty).filter(|h| FLOATS.contains(h))?;
                found.push(float);
            }
            _ => {}
        }
    }
    Some(found)
}

fn functions_on_floats(ast: &Ast, items: &[ItemId], out: &mut Vec<&'static str>) {
    for i in items {
        let item = &ast.items[*i];
        match item.kind {
            ItemKind::Fn(f) => {
                let end = if f.body_tokens.is_empty() { item.tokens.end } else { f.body_tokens.start };
                if ast.tokens[item.tokens.start as usize..end as usize].iter().any(is_float) {
                    out.push(item.name.sym.as_str());
                }
            }
            ItemKind::Impl { ty, .. } if head(ast, ty).is_some_and(|h| FLOATS.contains(&h)) => {}
            ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } => functions_on_floats(ast, &ast.item_lists[items], out),
            _ => {}
        }
    }
}

fn is_float(t: &dream_ast::Token) -> bool {
    t.kind == TokenKind::Float || t.kind == TokenKind::Ident && FLOATS.contains(&t.sym().as_str())
}

fn attribute_name(function: &str) -> Option<String> {
    let derived = function.strip_prefix("derive_")?;
    Some(derived.split('_').map(|w| w[..1].to_uppercase() + &w[1..]).collect())
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let root = Path::new(&std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../..").canonicalize().unwrap();
    let mut files = vec![];
    collect(&root.join("std"), &mut files);
    let mut modules: Vec<Module> = files.into_iter().map(|f| load(&root, f)).collect();
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    let named = |name: &str| modules.iter().find(|m| m.name == name);

    let mut imports = vec![];
    let sound = modules.iter().all(|m| m.sound);
    if let Some(prelude) = named("std.prelude").filter(|_| sound) {
        for i in &prelude.ast.root {
            if let ItemKind::Use(tree) = &prelude.ast.items[*i].kind {
                leaves(&prelude.ast, tree, &[], &mut imports);
            }
        }
    }
    let mut optional: Vec<&str> = vec![];
    let mut mentions: BTreeMap<String, u16> = BTreeMap::new();
    for name in LOADED_WHEN_MENTIONED {
        let Some(reachable) = named(name).and_then(reachable_without_an_import) else { continue };
        let bit = 1 << optional.len();
        let exported = imports.iter().filter(|(path, _)| path.join(".") == name || path.join(".").starts_with(&format!("{name}."))).map(|i| i.1);
        for n in reachable.into_iter().chain(exported) {
            let attribute = attribute_name(n).map(|a| if imports.iter().any(|i| i.1 == a) { "derive".to_owned() } else { a });
            for name in attribute.into_iter().chain([n.to_owned()]) {
                *mentions.entry(name).or_default() |= bit;
            }
        }
        optional.push(name);
    }
    let float = optional.iter().position(|m| *m == "std.float").map_or(0, |i| 1 << i);
    let mut on_floats = vec![];
    modules.iter().filter(|m| !optional.contains(&&*m.name)).for_each(|m| functions_on_floats(&m.ast, &m.ast.root, &mut on_floats));

    let directory = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    let mut table = String::from("pub static MODULES: &[Embedded] = &[\n");
    for m in &modules {
        let always = !optional.contains(&&*m.name);
        let mut needs = 0;
        let declared: BTreeSet<Symbol> = m.ast.items.iter().filter(|i| matches!(i.kind, ItemKind::Fn(_))).map(|i| i.name.sym).collect();
        for t in &m.ast.tokens {
            let mentioned = if t.kind == TokenKind::Ident && !declared.contains(&t.sym()) { mentions.get(t.sym().as_str()).copied().unwrap_or(0) } else { 0 };
            needs |= match (always, is_float(t)) {
                (true, true) => 0,
                (false, true) => float | mentioned,
                _ => mentioned,
            };
        }
        if m.name == "std.prelude" {
            needs = 0;
        }
        let packed = directory.join(format!("{}.tokens", m.name));
        std::fs::write(&packed, m.packed.as_deref().unwrap_or_default()).unwrap();
        writeln!(table, "Embedded {{ name: {:?}, path: {:?}, text: include_str!({:?}), tokens: include_bytes!({:?}), needs: {needs} }},", m.name, m.relative, m.file, packed).unwrap();
    }
    for n in on_floats {
        *mentions.entry(n.to_owned()).or_default() |= float;
    }
    table += "];\n";
    writeln!(table, "pub static OPTIONAL: &[&str] = &{optional:?};\npub const FLOAT: u16 = {float};\npub static MENTIONS: &[(&str, u16)] = &{:?};", mentions.into_iter().collect::<Vec<_>>()).unwrap();
    std::fs::write(directory.join("std_modules.rs"), table).unwrap();
}
