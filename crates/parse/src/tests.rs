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
