use crate::format;
use dream_base::SourceMap;
use std::path::Path;

fn formatted(text: &str) -> String {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    format(id, sources.file(id)).unwrap_or_else(|d| panic!("{:?}\n{text}", d.iter().map(|d| &d.msg).collect::<Vec<_>>()))
}
#[track_caller]
fn becomes(text: &str, wanted: &str) {
    let got = formatted(text);
    assert!(got == wanted, "--- got\n{got}--- wanted\n{wanted}");
    assert_eq!(formatted(&got), got, "formatting twice changes it again");
}
#[track_caller]
fn stays(text: &str) {
    becomes(text, text);
}

#[test]
fn spacing() {
    becomes("fn f( a:i32,b :[ u8 ],c:Vec< T >  )->i32{a+b*- 1}\n", "fn f(a: i32, b: [u8], c: Vec<T>) -> i32 { a + b * -1 }\n");
    becomes("fn f() {\nlet x=a .b ( c )[ 0 ]? .d\nx+=! y&& ~ z\nreturn - 1\n}\n", "fn f() {\n    let x = a.b(c)[0]?.d\n    x += !y && ~z\n    return -1\n}\n");
    becomes("fn f() { g(1,limit:3 ,mut x) |a,b|{ a<b } }", "fn f() { g(1, limit: 3, mut x) |a, b| { a < b } }\n");
    becomes("fn f() { [1,2].map( |  x:i32 | x*2 ).each(||{ }) }", "fn f() { [1, 2].map(|x: i32| x * 2).each(|| {}) }\n");
    becomes("use std.fmt.{ Debug,Fmt }\nuse a.b as  c", "use std.fmt.{Debug, Fmt}\nuse a.b as c\n");
    becomes("fn f() { for i in 0 .. n+1 { a[ i.. ] = b[ ..=i ] } }", "fn f() { for i in 0..n + 1 { a[i..] = b[..=i] } }\n");
    becomes("impl< T:Ord+Eq > [T] { fn is< U >( self ){} }", "impl<T: Ord + Eq> [T] { fn is<U>(self) {} }\n");
    becomes("fn f() { let v=parse< Vec<Vec<u8>> >(s); P{x:1,..base} }", "fn f() { let v = parse<Vec<Vec<u8>>>(s); P { x: 1, ..base } }\n");
    becomes("fn f(x : view  [u8],g:fn( i32 )->u8,h : u8 ?) { }", "fn f(x: view [u8], g: fn(i32) -> u8, h: u8?) {}\n");
    becomes("fn f() { match x { A{ .. }|B( _ ,.. )=>1,n@3=>n,- 5..=9 if y=>2 } }", "fn f() { match x { A { .. } | B(_, ..) => 1, n @ 3 => n, -5..=9 if y => 2 } }\n");
    becomes("test \"a\" {\nexpect  (a+b).c==1\nexpect [1]==x\n}", "test \"a\" {\n    expect (a + b).c == 1\n    expect [1] == x\n}\n");
    becomes("@derive( Eq,Ord )   @inline\npub  struct A( i32 )", "@derive(Eq, Ord) @inline\npub struct A(i32)\n");
}

#[test]
fn indentation() {
    becomes(
        "fn f(\na: A,\nb: B\n)\nneeds Out,\nLog\nfails E\n{\nlet x = a\n.b()\n.c(|x| {\nx\n})\nlet y =\nif a {\n1\n} else {\n2\n}\n}\n",
        "fn f(\n    a: A,\n    b: B\n)\n    needs Out,\n        Log\n    fails E\n{\n    let x = a\n        .b()\n        .c(|x| {\n            x\n        })\n    let y =\n        if a {\n            1\n        } else {\n            2\n        }\n}\n",
    );
    becomes("fn f() {\nif a &&\nb ||\nc {\nd\n}\ng(a, {\nb\n}, |c| {\nd\n})\n}\n", "fn f() {\n    if a &&\n        b ||\n        c {\n        d\n    }\n    g(a, {\n        b\n    }, |c| {\n        d\n    })\n}\n");
    becomes("fn f() {\nmatch x {\nA =>\nb,\nC => {\nd\n}\n}\nlet t = (\na,\nb\n+ c\n)\n}\n", "fn f() {\n    match x {\n        A =>\n            b,\n        C => {\n            d\n        }\n    }\n    let t = (\n        a,\n        b\n            + c\n    )\n}\n");
    becomes("trait A {\nfn a()\nneeds X\nfn b()\n}\nfn g() {\nwhile a\ninvariant b\n{\nc\n}\n- d\n-e\n}\n", "trait A {\n    fn a()\n        needs X\n    fn b()\n}\nfn g() {\n    while a\n        invariant b\n    {\n        c\n    }\n        - d\n    -e\n}\n");
}

#[test]
fn blank_lines_and_ends() {
    becomes("\n\n\nfn a() {\n\n\nb\n\n\n\nc\n\n}\n\n\n\nfn d() {}\n\n\n", "fn a() {\n    b\n\n    c\n}\n\nfn d() {}\n");
    becomes("fn a() {}   \r\nfn b() {}\t\r\n", "fn a() {}\nfn b() {}\n");
    stays("");
    becomes("\n\n", "");
}

#[test]
fn comments_are_kept() {
    becomes(
        "// top  \n\n\n// second\nfn a() { // why\n// first\nlet x = 1    // one\nlet long = 2 // two\n\n// last\n}\n// end",
        "// top\n\n// second\nfn a() { // why\n    // first\n    let x = 1    // one\n    let long = 2 // two\n\n    // last\n}\n// end\n",
    );
    becomes("fn a(/* x */b: i32/*y*/,c: /* /* nested */ */ i32) {}\n", "fn a(/* x */ b: i32 /*y*/, c: /* /* nested */ */ i32) {}\n");
    becomes("fn a() {\nx // tail\n.y()\n/* two\n   lines */\nz\n}\n", "fn a() {\n    x // tail\n        .y()\n    /* two\n   lines */\n    z\n}\n");
    stays("// only\n");
}

#[test]
fn strings_and_macro_input_keep_their_text() {
    stays("fn a() { f(\"{x  :>4}  {g( a,b )}\", r\"a  b\", b\"x\\n\", '\\'') }\n");
    becomes("fn a() {\nlet s = \"one\n  two {x}\n three\"\nb\n}\n", "fn a() {\n    let s = \"one\n  two {x}\n three\"\n    b\n}\n");
    becomes(
        "fn a() {\n  let page = html! {\n    <p  class=\"x\">\n      a   b\n\n    </p>\n  }\n  c\n}\n",
        "fn a() {\n    let page = html! {\n      <p  class=\"x\">\n        a   b\n\n      </p>\n    }\n    c\n}\n",
    );
    becomes("macro m(t: Tokens) -> Code {\nquote {\n$for x in t {\nf( $x )  .g\n}\n}\n}\n", "macro m(t: Tokens) -> Code {\n    quote {\n        $for x in t {\n            f( $x ) .g\n        }\n    }\n}\n");
}

#[test]
fn files_with_errors_are_refused() {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", "fn a( {\n");
    assert!(format(id, sources.file(id)).is_err());
}

fn shaken(text: &str, seed: u64) -> String {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let (ast, _) = dream_parse::parse_file(id, sources.file(id));
    let mut state = seed;
    let mut out = String::new();
    let mut end = 0;
    let mut in_string = 0;
    for t in &ast.tokens {
        let gap = &text[end..(t.lo as usize - 1).max(end)];
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let free = in_string == 0 && !gap.is_empty();
        match (state >> 60, free) {
            (0..4, true) if gap.contains('\n') => out.push_str("\n  "),
            (4..6, true) if gap.contains('\n') => out.push_str(" // note\n\n\n"),
            (0..4, true) => out.push_str("   "),
            (4, true) => out.push_str(" /* note */ "),
            _ => out.push_str(gap),
        }
        in_string += (t.kind == dream_ast::TokenKind::StrHead) as i32;
        in_string -= (t.kind == dream_ast::TokenKind::StrTail) as i32;
        end = t.hi as usize - 1;
        out.push_str(&text[(t.lo as usize - 1).min(text.len())..end.min(text.len())]);
        end = end.min(text.len());
    }
    out
}

#[test]
fn std_survives_any_spacing() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut files: Vec<_> = std::fs::read_dir(std).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    assert!(files.len() > 10);
    for path in files {
        let text = std::fs::read_to_string(&path).unwrap();
        let once = formatted(&text);
        assert!(formatted(&once) == once, "{} changes again", path.display());
        for seed in 1..4 {
            let shaken = formatted(&shaken(&text, seed));
            assert!(formatted(&shaken) == shaken, "{} with other spacing changes again", path.display());
        }
    }
}
