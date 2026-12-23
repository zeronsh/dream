use dream_ast::*;
use dream_base::SourceMap;

fn parse(src: &str) -> (Ast, Vec<String>) {
    let mut sm = SourceMap::default();
    let id = sm.add("t.dream", "t", src);
    let (a, d) = crate::parse_file(id, sm.file(id));
    let d = d.iter().map(|d| d.render(&sm, false)).collect();
    (a, d)
}
fn ok(src: &str) -> Ast {
    let (a, d) = parse(src);
    assert!(d.is_empty(), "{}", d.join("\n"));
    a
}

#[test]
fn design_examples() {
    let text = include_str!("../testdata/design.dream");
    let a = ok(text);
    assert_eq!(a.root.len(), 23, "{:?}", a.root.iter().map(|i| a.items[*i].name).collect::<Vec<_>>());
}

fn body(a: &Ast) -> (Vec<Stmt>, ExprId) {
    let ItemKind::Fn(f) = a.items[*a.root.last().unwrap()].kind else { panic!() };
    let ExprKind::Block { stmts, tail } = a.exprs[f.body].kind else { panic!() };
    (a.stmts[stmts].to_vec(), tail)
}

#[test]
fn newlines() {
    let a = ok("fn f() {\n a\n -b\n a\n - b\n a +\n b\n (c)\n x\n .y()\n .z\n [1]\n}");
    assert_eq!(body(&a).0.len() + 1, 7);
}

fn shape(src: &str) -> String {
    let mut sm = SourceMap::default();
    let id = sm.add("t.dream", "t", src);
    let ast = crate::parse_file(id, sm.file(id));
    assert!(ast.1.is_empty(), "{src}: {}", ast.1[0].msg);
    let without_place = |l: &str| l.rsplit_once(' ').filter(|(_, place)| place.contains("..")).map_or(l, |(l, _)| l).to_owned();
    crate::dump::tree(&ast.0, sm.file(id).base).lines().map(without_place).collect::<Vec<_>>().join("\n")
}

fn without_parens(src: &str) -> String {
    let mut open: Vec<usize> = vec![];
    let mut out = String::new();
    for l in shape(src).lines() {
        let depth = l.len() - l.trim_start().len();
        open.retain(|p| *p < depth);
        if l.trim_start() == "paren" {
            open.push(depth);
        } else if depth > 0 {
            out += &format!("{}{}\n", " ".repeat(depth - 2 * open.len()), l.trim_start());
        }
    }
    out
}

#[test]
fn what_follows_the_block_of_an_else_goes_on() {
    for (bare, grouped) in [
        ("let y = x else { 1 } == 2 && z", "let y = ((x else { 1 }) == 2) && z"),
        ("let y = x else { 1 } is Some(a)", "let y = (x else { 1 }) is Some(a)"),
        ("let y = x else { 1 } + 2 * z", "let y = (x else { 1 }) + (2 * z)"),
        ("if x else { 1 } == 2 { a }", "if (x else { 1 }) == 2 { a }"),
    ] {
        assert_eq!(without_parens(&format!("fn f() {{\n{bare}\n}}\n")), without_parens(&format!("fn f() {{\n{grouped}\n}}\n")), "{bare}");
    }
}

#[test]
fn lines_may_be_broken_anywhere_they_continue() {
    for (spread, joined) in [
        ("let more = sum\n * 2\n + 1\n && d", "let more = sum * 2 + 1 && d"),
        ("let minus = more\n - 1", "let minus = more - 1"),
        ("let sum = 1 +\n 2 +\n 3", "let sum = 1 + 2 + 3"),
        ("let n =\n 1", "let n = 1"),
        ("let c = four(\n 1,\n 2\n ,\n 3,\n )", "let c = four(1, 2, 3,)"),
        ("let l = [\n 1\n , 2\n , 3\n ]", "let l = [1, 2, 3]"),
        ("let y = if x > 3 { a }\n else { b }", "let y = if x > 3 { a } else { b }"),
        ("let y = f()\n catch { e => 1 }", "let y = f() catch { e => 1 }"),
        ("let w = Simd<u32, 4>\n .splat(x)\n .view_as<u8, 16>()", "let w = Simd<u32, 4>.splat(x).view_as<u8, 16>()"),
        ("let w = text\n .split(' ')\n .map(|w| w.trim())\n .filter { |w| !w.is_empty }\n ?\n .x", "let w = text.split(' ').map(|w| w.trim()).filter { |w| !w.is_empty }?.x"),
        ("a +%= 1; b *= 2; c >>= 1; d <<= 3", "a +%= 1;\n b *= 2;\n c >>= 1;\n d <<= 3"),
        ("if a &&\n b\n {\n c\n }", "if a && b { c }"),
        ("match x {\n A\n => 1\n B |\n C => 2 }", "match x { A => 1\n B | C => 2 }"),
        ("let t = x\n as u32\n is 3", "let t = x as u32 is 3"),
    ] {
        let within = |body: &str| shape(&format!("fn f() {{\n {body}\n}}"));
        let tree = |body: &str| within(body).lines().filter(|l| !l.contains(" tokens, ")).collect::<Vec<_>>().join("\n");
        assert_eq!(tree(spread), tree(joined), "{spread}");
    }
    assert_eq!(shape("enum E {\n Square(f64), Line(f64, T),\n @cold\n Empty\n}"), shape("enum E { Square(f64), Line(f64, T), @cold Empty }"));
    assert_eq!(shape("fn f(a: A,\n b: B)\n needs Out,\n Log\n fails E\n{\n}"), shape("fn f(a: A, b: B) needs Out, Log fails E {}"));
}

#[test]
fn quotes_in_macro_input_are_prose() {
    ok("fn f() { page! { don't say '\\201C' or 'a' } }");
    let (_, diags) = parse("fn f() { say('\\201C') }");
    assert_eq!(diags.len(), 1, "{diags:?}");
}

#[test]
fn addresses_in_macro_input_are_not_comments() {
    let text = "fn f() {\n    page! { <a href=http://x.org/a> }\n    let y: u8 = 1 // a: //b\n    page! {\n        http: // gone\n    }\n}\n";
    let (ast, diags) = parse(text);
    assert!(diags.is_empty(), "{diags:?}");
    let slashes = ast.tokens.iter().filter(|t| t.kind == dream_ast::TokenKind::Slash).count();
    assert_eq!(slashes, 3);
}

#[test]
fn generics_vs_less() {
    let a = ok("fn f() {\n let x = parse<u32>(s)\n let y = a < b\n let v = Vec<Vec<u8>>.new()\n let c = a < b && c > d\n let q: Vec<u8>= m\n}");
    assert_eq!(body(&a).0.len(), 5);
}

#[test]
fn trailing_blocks() {
    let a = ok("fn f() {\n lock(mut m) { x }\n each(xs) |x| { y }\n retry(3) || { z }\n scope { q }\n out.object { r }\n let f = move { 1 }\n let g = |a, b| a + b\n if check(x) { y }\n for l in lines(t) { l }\n while a < b\n  invariant hi <= n\n  decreases b - a\n {\n  a += 1\n }\n}");
    assert_eq!(body(&a).0.len() + 1, 10);
}

#[test]
fn errors_recover() {
    let (a, d) = parse("fn f() {\n let = 3\n g(\n}\n)\nfn ok() {}\nstruct {}\nfn ok2() { a < b < c }\nfn ok3() {}");
    assert!(d.len() >= 3, "{d:?}");
    let names: Vec<_> = a.root.iter().map(|i| a.items[*i].name.sym.as_str()).collect();
    assert!(names.contains(&"ok3"), "{names:?}");
}

#[test]
fn an_error_inside_of_an_item_within_an_expression_keeps_what_was_read() {
    let (a, d) = parse("const A: i64 = (0, false, ({ impl T { v } }))\nfn ok() {}");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(a.items[*a.root.last().unwrap()].name.sym.as_str(), "ok");
}

#[test]
fn an_attribute_after_a_pattern_starts_a_line() {
    let a = ok("const A: bool = B is v\n@checked\nfn f() {}\nfn g(x: i64) { match x { v @ 1..=3 => {} } }");
    assert_eq!(a.items[a.root[1]].attrs.len(), 1);
}

#[test]
fn never_panics_on_truncation() {
    let text = include_str!("../testdata/design.dream");
    for i in (0..text.len()).filter(|i| text.is_char_boundary(*i)) {
        parse(&text[..i]);
        parse(&text[i..]);
    }
}

#[test]
fn view_types() {
    let a = ok("fn first<T>(xs: [T]) -> view T? {}\nfn f(view: Map<str, view [String]>) -> (view String, u8) { view }");
    let ItemKind::Fn(f) = a.items[a.root[0]].kind else { panic!() };
    let TyKind::Option(t) = a.tys[f.ret].kind else { panic!() };
    assert!(matches!(a.tys[t].kind, TyKind::View(_)));
}

#[test]
fn whole_grammar() {
    let a = ok(include_str!("../testdata/grammar.dream"));
    assert_eq!(a.root.len(), 22);
    let (stmts, tail) = {
        let i = a.root.iter().find(|i| a.items[**i].name.sym.as_str() == "everything").unwrap();
        let ItemKind::Fn(f) = a.items[*i].kind else { panic!() };
        assert_eq!((f.needs.len(), f.fails.len(), f.requires.len(), f.ensures.len(), f.params.len(), f.generics.wheres.len()), (3, 2, 1, 2, 4, 1));
        let ExprKind::Block { stmts, tail } = a.exprs[f.body].kind else { panic!() };
        (stmts, tail)
    };
    assert!(matches!(a.exprs[tail].kind, ExprKind::Return(e) if matches!(a.exprs[e].kind, ExprKind::Propagate(_))));
    assert_eq!(stmts.len(), 36);
}

fn first_error(src: &str) -> String {
    let (_, d) = parse(src);
    d.first().cloned().unwrap_or_default()
}

#[test]
fn messages_explain() {
    for (src, wanted) in [
        ("fn f() { if a = b { c } }", "write `==` to compare"),
        ("fn f() { a::b }", "joined with a dot: `a.b`"),
        ("fn f() { let x = &y }", "there is no `&`: a plain argument is only borrowed, so write `y`"),
        ("fn f() { x++ }", "write `x += 1`"),
        ("fn f() { if a { b } elif c { d } }", "is written `else if`"),
        ("fn f() { let match = 1 }", "`match` is a word of the language"),
        ("func f() { }", "a function starts with `fn`"),
        ("fn f() { a < b < c }", "cannot be chained"),
        ("fn f() { \"a}\" }", "is written `\\}`"),
        ("fn f() { \"{}\" }", "empty `{}`"),
        ("fn f() { 0..= }", "needs an upper end"),
        ("fn f() { 12xyz }", "not an integer type"),
        ("fn f() { 0x }", "has no digits"),
        ("fn f(x) { }", "the type of `x` is missing"),
        ("fn f() u32 { }", "the return type is written `-> u32`"),
        ("fn a() {\n  if x {\n    y\n}\nfn b() {}", "seems to be missing before this"),
    ] {
        let e = first_error(src);
        assert!(e.contains(wanted), "{src}: {e}");
    }
}

#[test]
fn one_mistake_one_error() {
    for src in [
        "fn f() {\n let x = = 3\n let y = 4\n y\n}\nfn g() {}",
        "struct S {\n a: u32\n b c: u32\n d: u8\n}\nfn g() {}",
        "enum E {\n A\n B(\n C\n}\nfn g() {}",
        "fn f() {\n match x {\n  1 => 2\n  = 3\n  _ => 4\n }\n}",
        "fn f() {\n foo(1 2)\n bar()\n}",
        "impl T {\n fn a() {}\n b\n fn c() {}\n}",
    ] {
        let (_, d) = parse(src);
        assert_eq!(d.len(), 1, "{src}\n{}", d.join("\n"));
    }
}

#[test]
fn a_brace_that_closes_nothing_in_a_foreign_macro_is_reported() {
    for text in ["}", "a } b", "{", "{}", "}{", "{{ }"] {
        assert!(!parse(&format!("fn f() {{\n println!(\"{text}\")\n}}")).1.is_empty());
    }
}

#[test]
fn what_follows_a_brace_that_is_never_closed_is_read() {
    let names = |text: &str| {
        let (a, d) = parse(text);
        assert_eq!(d.len(), 1, "{}", d.join("\n"));
        a.root.iter().map(|i| a.items[*i].name.sym.as_str().to_owned()).collect::<Vec<_>>()
    };
    assert_eq!(names("fn a() {}\nfn b() {\n    if x {\n}\nfn c() {}\nstruct D { d: u32 }\n"), ["a", "c", "D"]);
    assert_eq!(names("fn a() {}\nimpl B {\n    fn b() {\n        1\n}\nfn c() {}\n"), ["a", "c"]);
    assert_eq!(names("fn b() {\nlet x = 1\n    if x {\n}\n"), [""; 0]);
}

#[test]
fn lazy_bodies_match_eager_ones() {
    let mut sm = SourceMap::default();
    for text in [include_str!("../testdata/design.dream"), include_str!("../testdata/grammar.dream")] {
        let id = sm.add("t.dream", "t", text);
        let (eager, _) = crate::parse_file(id, sm.file(id));
        let (lazy, _) = crate::parse_lazily(id, sm.file(id));
        assert_eq!(eager.root.len(), lazy.root.len());
        let mut skipped = 0;
        for (&e, &l) in eager.root.iter().zip(&lazy.root) {
            assert_eq!(eager.items[e].tokens, lazy.items[l].tokens);
            if crate::is_unparsed(&lazy.items[l]) {
                skipped += 1;
                let b = crate::parse_body(&lazy, l);
                assert!(b.diags.is_empty());
                let (ItemKind::Fn(FnDecl { body, .. }) | ItemKind::Test { body, .. }) = eager.items[e].kind else { panic!() };
                assert_eq!(b.ast.exprs[b.root].span, eager.exprs[body].span);
            }
        }
        assert!(skipped > 3);
    }
}
