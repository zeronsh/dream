use dream_ast::{Ast, FnFlavor, ItemId, ItemKind, UseTree};
use dream_base::{SourceMap, Span};
use dream_parse::glance::{self, Glance, Kind, Piece, word};
use std::path::{Path, PathBuf};

fn all(folder: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(folder) else { return };
    for e in entries.flatten().map(|e| e.path()) {
        let name = e.file_name().unwrap().to_string_lossy().into_owned();
        if e.is_dir() && !name.starts_with('.') && name != "target" {
            all(&e, out);
        } else if name.ends_with(".dream") {
            out.push(e);
        }
    }
}

fn kind(ast: &Ast, item: ItemId) -> Option<Kind> {
    Some(match ast.items[item].kind {
        ItemKind::Error => return None,
        ItemKind::Fn(f) if f.flavor == FnFlavor::Macro => Kind::Macro,
        ItemKind::Fn(_) => Kind::Fn,
        ItemKind::Struct { .. } => Kind::Struct,
        ItemKind::Enum { .. } => Kind::Enum,
        ItemKind::TypeAlias { .. } => Kind::Alias,
        ItemKind::Const { .. } => Kind::Const,
        ItemKind::Trait { .. } => Kind::Trait,
        ItemKind::Service { .. } => Kind::Service,
        ItemKind::Impl { .. } => Kind::Impl,
        ItemKind::Foreign { .. } => Kind::Foreign,
        ItemKind::Law { .. } => Kind::Law,
        ItemKind::Test { .. } => Kind::Test,
        ItemKind::Use(_) => Kind::Use,
        ItemKind::MacroCall { .. } => Kind::Call,
    })
}

fn leaves(ast: &Ast, tree: &UseTree, prefix: &mut Vec<String>, out: &mut Vec<(String, u64)>) {
    let depth = prefix.len();
    prefix.extend(ast.idents[tree.path].iter().map(|i| i.sym.to_string()));
    if tree.braced {
        ast.uses[tree.children].iter().for_each(|t| leaves(ast, t, prefix, out));
    } else {
        out.push((prefix.join("."), tree.alias.sym.stable_hash()));
    }
    prefix.truncate(depth);
}

fn compare(text: &str, base: u32, ast: &Ast, g: &Glance) -> Result<(), String> {
    let extent = |i: ItemId| {
        let tokens = &ast.tokens[ast.items[i].tokens.range()];
        Span::new(tokens[0].lo - base, tokens[tokens.len() - 1].hi - base)
    };
    let seen = |p: &Piece| (Span::new(p.lo, p.hi), p.kind);
    let around = |at: Span| text[at.lo as usize..].lines().next().unwrap_or("").to_owned();
    let same = |what: &str, items: &[ItemId], pieces: &[Piece]| -> Result<(), String> {
        for (i, p) in items.iter().zip(pieces) {
            let (at, k) = seen(p);
            let is_foreign = k == Kind::Foreign;
            if at != extent(*i) || !is_foreign && Some(k) != kind(ast, *i) {
                return Err(format!("{what}: {:?} {:?} `{}` was seen as {at:?} {k:?} `{}`", extent(*i), kind(ast, *i), around(extent(*i)), around(at)));
            }
            let named = !matches!(k, Kind::Foreign | Kind::Impl | Kind::Test | Kind::Call | Kind::Use);
            if named && ast.items[*i].name.sym.stable_hash() != p.name {
                return Err(format!("{what}: the name of `{}`", around(at)));
            }
            if k != Kind::Test && k != Kind::Use && !is_foreign && ast.items[*i].is_pub != p.is_pub {
                return Err(format!("{what}: `pub` of `{}`", around(at)));
            }
        }
        if items.len() == pieces.len() { Ok(()) } else { Err(format!("{what}: {} items, {} pieces", items.len(), pieces.len())) }
    };
    let root: Vec<ItemId> = ast.root.iter().copied().filter(|i| !ast.items[*i].tokens.is_empty()).collect();
    same("root", &root, &g.root)?;
    for (i, p) in root.iter().zip(&g.root).filter(|x| x.1.kind != Kind::Foreign) {
        let members = if p.kind == Kind::Use { &[] } else { &g.members[p.members.start as usize..p.members.end as usize] };
        match &ast.items[*i].kind {
            ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } => same("members", &ast.item_lists[*items], members)?,
            ItemKind::Enum { variants, .. } => {
                let names: Vec<u64> = ast.variants[*variants].iter().map(|v| v.name.sym.stable_hash()).collect();
                if names != members.iter().map(|m| m.name).collect::<Vec<_>>() {
                    return Err(format!("the variants of `{}`", around(extent(*i))));
                }
            }
            ItemKind::Use(tree) => {
                let mut wanted = vec![];
                leaves(ast, tree, &mut vec![], &mut wanted);
                let found: Vec<(String, u64)> = g.leaves[p.members.start as usize..p.members.end as usize].iter().map(|l| (g.path(l).iter().map(|r| &text[r.lo as usize..r.hi as usize]).collect::<Vec<_>>().join("."), l.name)).collect();
                if wanted != found {
                    return Err(format!("imports {wanted:?} seen as {found:?}"));
                }
            }
            _ => {}
        }
    }
    let is_use = |i: &ItemId| matches!(ast.items[*i].kind, ItemKind::Use(_));
    if !g.may_import_within && ast.items.ids().filter(is_use).count() > ast.root.iter().copied().filter(is_use).count() {
        return Err("an import inside of an item was not seen".into());
    }
    Ok(())
}

#[test]
#[ignore = "a tool that shows something"]
fn how_fast_is_a_glance() {
    let mut files = vec![];
    all(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."), &mut files);
    let texts: Vec<String> = files.iter().filter_map(|f| std::fs::read_to_string(f).ok()).collect();
    let size: usize = texts.iter().map(String::len).sum();
    for _ in 0..5 {
        let began = std::time::Instant::now();
        let pieces: usize = texts.iter().filter_map(|t| glance::glance(t)).map(|g| g.root.len()).sum();
        let glanced = began.elapsed();
        let began = std::time::Instant::now();
        let tokens: usize = texts.iter().map(|t| dream_parse::lexer::lex(t, 1).tokens.len()).sum();
        let lexed = began.elapsed();
        println!("{size} bytes, {pieces} pieces {glanced:?}, {tokens} tokens {lexed:?}");
    }
}

#[test]
fn a_glance_sees_the_items_the_parser_sees() {
    let mut files = vec![];
    all(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."), &mut files);
    assert!(files.len() > 500);
    let (mut wrong, mut unread, mut read) = (vec![], vec![], 0);
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else { continue };
        let mut sm = SourceMap::default();
        let id = sm.add(f.clone(), "main", text.clone());
        let (ast, diags) = dream_parse::parse_as_written(id, sm.file(id));
        if !diags.is_empty() {
            continue;
        }
        match glance::glance(&text) {
            Some(g) => {
                read += 1;
                if let Err(e) = compare(&text, sm.file(id).base, &ast, &g) {
                    wrong.push(format!("{}: {e}", f.display()));
                }
            }
            None => unread.push(f.display().to_string()),
        }
    }
    assert!(wrong.is_empty(), "{} of {read}:\n{}", wrong.len(), wrong[..wrong.len().min(20)].join("\n"));
    assert!(unread.len() * 50 < read, "{} of {} are not read:\n{}", unread.len(), files.len(), unread[..unread.len().min(20)].join("\n"));
    assert_eq!(word("abc"), dream_base::Symbol::intern("abc").stable_hash());
}

#[test]
fn what_stands_on_one_line_ends_where_the_parser_ends_it() {
    let ends = ["type A", "type A = u32", "type A = Vec<u32>", "type A = u32?", "type A = (u32, u8)", "type A = [u8; 4]", "type A = fn(u32) -> u32", "type A = fn() -> fn() -> u32", "type A = move fn(u32)", "type A = once fn()", "type A = static fn()", "type A = foreign fn(i32)", "type A = mut Vec<u32>", "type A: Copy", "type A =\n    fn(u32) -> u32", "type A =\n    foreign fn(i32)", "const A: u32 = 1", "const A: u32 = b[2]", "const A: str = \"fn\"", "const A: str = r#\"fn\"#", "const A: u8 = b'f'", "const A: P = P { x: 1 }", "const A: fn(u32) = g", "const A: usize = f as fn(u32) -> u32", "const A: u32 =\n    7"];
    let next = ["fn f() {}", "pub fn f() {}", "@inline fn f() {}", "type B = u8", "const B: u8 = 2", "comptime fn f() {}"];
    let outside = ["struct S {}", "pub struct S { x: u32 }", "enum E { X }", "trait T { fn f(self) }", "impl T for S { fn f(self) {} }", "use a.b", "make! { fn g() {} }", "test \"a\" { }"];
    let mut texts = vec![];
    for end in ends {
        for between in [" ", "  ", "\n", " /* fn */ ", " // fn\n"] {
            let is_a_mistake = |n: &&&str| !end.contains('=') && !between.contains('\n') && ["struct", "enum", "trait", "make", "test"].iter().any(|w| n.starts_with(w));
            texts.extend(next.iter().chain(outside.iter().filter(|n| !is_a_mistake(n))).map(|n| format!("{end}{between}{n}\n")));
            texts.extend(next.iter().map(|n| format!("trait Own {{ {end}{between}{n} }}\n")));
            texts.extend(next.iter().map(|n| format!("impl Own for S {{\n    {end}{between}{n} }}\nfn last() {{}}\n")));
        }
    }
    let (mut wrong, mut read) = (vec![], 0);
    for text in &texts {
        let mut sm = SourceMap::default();
        let id = sm.add("a.dream", "main", text.clone());
        let (ast, diags) = dream_parse::parse_as_written(id, sm.file(id));
        if diags.is_empty() {
            read += 1;
            let said = glance::glance(text).map_or(Err("not read".into()), |g| compare(text, sm.file(id).base, &ast, &g));
            wrong.extend(said.err().map(|e| format!("{text:?}: {e}")));
        } else {
            wrong.push(format!("{text:?} is not a program: {}", diags[0].msg));
        }
    }
    assert!(wrong.is_empty(), "{} of {} ({read} read):\n{}", wrong.len(), texts.len(), wrong[..wrong.len().min(20)].join("\n"));
}

#[test]
fn an_import_inside_of_a_function_is_seen_wherever_the_text_ends() {
    let unseen: Vec<(usize, usize)> = (0..40).flat_map(|before| (0..100).map(move |after| (before, after))).filter(|&(before, after)| {
        let text = format!("{}fn f() {{\n    use a.b\n}}\n{}", "\n".repeat(before), "\n".repeat(after));
        !glance::glance(&text).unwrap().may_import_within
    }).collect();
    assert!(unseen.is_empty(), "{} not seen, the first {:?}", unseen.len(), unseen[0]);
}
