use dream_base::written::render;
use crate::{Expanded, Options, expand_with};
use dream_ast::Sheet;
use dream_base::{FileId, SourceMap};

pub struct Run {
    pub sm: SourceMap,
    pub asts: Vec<Sheet>,
    pub out: Expanded,
}

fn std_modules() -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std");
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files.iter().map(|p| (format!("std.{}", p.file_stem().unwrap().to_str().unwrap()), std::fs::read_to_string(p).unwrap())).collect()
}

pub fn run(modules: &[(&str, &str)]) -> Run {
    run_within(modules, Options::default())
}
fn run_within(modules: &[(&str, &str)], limits: Options) -> Run {
    let mut sm = SourceMap::default();
    let mut asts = vec![];
    let mut all: Vec<(String, String)> = modules.iter().map(|(n, t)| (n.to_string(), t.to_string())).collect();
    all.extend(std_modules());
    for (name, text) in all {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, diags) = dream_parse::parse_file(id, sm.file(id));
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
        asts.push(ast.into());
    }
    let out = expand_with(&mut asts, &mut sm, &Default::default(), Options { record: true, ..limits });
    Run { sm, asts, out }
}

fn squeeze(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

impl Run {
    fn ok(self) -> Run {
        assert!(self.out.diags.is_empty(), "{}", self.out.diags.iter().map(|d| d.render(&self.sm, false)).collect::<String>());
        self
    }
    fn text(&self, i: usize) -> String {
        squeeze(&render(&self.out.expansions.iter().filter(|e| e.file == FileId(0)).nth(i).expect("an expansion").tokens))
    }
    fn made_in(&self, module: &str) -> Vec<String> {
        self.out.expansions.iter().filter(|e| self.sm.file(e.file).module == module).map(|e| squeeze(&render(&e.tokens))).collect()
    }
}

fn expands(src: &str, want: &[&str]) {
    let r = run(&[("main", src)]).ok();
    for (i, w) in want.iter().enumerate() {
        assert_eq!(r.text(i), squeeze(w), "expansion {i}");
    }
    assert_eq!(r.out.expansions.iter().filter(|e| e.file == FileId(0)).count(), want.len());
}
fn fails(src: &str, code: &str, msg: &str, at: &str) {
    fails_with(run(&[("main", src)]), code, msg, at)
}
fn fails_with(r: Run, code: &str, msg: &str, at: &str) {
    let d = r.out.diags.first().unwrap_or_else(|| panic!("expected {code}"));
    assert_eq!(d.code, code, "{}", d.render(&r.sm, false));
    assert!(d.msg.contains(msg), "{}", d.render(&r.sm, false));
    assert_eq!(r.sm.text(r.sm.called(d.span)), at, "{}", d.render(&r.sm, false));
}

#[test]
fn quotes_splice_values() {
    expands(
        r#"
macro twice(input: Tokens) -> Code { quote { $input + $input } }
macro all(input: Tokens) -> Code {
    let n = 3
    let s = "text"
    let xs = [1, 2, 3]
    quote { f($n, $s, $xs, $(n + 1)) }
}
fn f() {}
fn main() {
    let a = twice! { 2 * x }
    let b = all! {}
}
"#,
        &["2 * x + 2 * x", "f(3, \"text\", 1, 2, 3, 4)"],
    );
}

#[test]
fn the_derive_of_the_design() {
    expands(
        r#"
trait Json { fn write(self, mut out: Writer) needs Alloc }
struct Writer {}
comptime fn derive_json(t: Type) -> Code {
    quote {
        impl Json for $t {
            fn write(self, mut out: Writer)
                needs Alloc
            {
                out.object {
                    $for f in t.fields { out.field($f.name, self.$f) }
                }
            }
        }
    }
}
@derive(Json)
struct Stats {
    count: u64 = 0
    max_ms: u32 = 0
}
"#,
        &["impl Json for Stats { fn write(self, mut out: Writer) needs Alloc { out.object { out.field(\"count\", self.count) out.field(\"max_ms\", self.max_ms) } } }"],
    );
}

#[test]
fn errors_point_into_the_input() {
    let src = "macro number(input: Tokens) -> Code fails MacroError {
    if input[0].kind != TokenKind.Int { fail MacroError { msg: \"expected a number\", span: input[0].span } }
    quote { $input }
}
fn main() { number! { abc } }
";
    fails(src, "E0311", "expected a number", "abc");
}

const QUOTED: &str = "macro same(input: Tokens) -> Code { quote { $input } }\n";

#[test]
fn every_position() {
    expands(
        &format!(
            "{QUOTED}{}",
            "same! { fn made() -> i32 { 1 } }
struct S {}
impl S { same! { fn method(self) {} } }
fn main() {
    let x: same! { [u8; 4] } = [1, 2, 3, 4]
    match 3 { same! { 1 | 2 } => {}, _ => {} }
    same! { let y = 2
        let z = 3 }
    f(same! { 1 + 2 })
}
fn f(n: i32) {}
"
        ),
        &["fn made() -> i32 { 1 }", "fn method(self) {}", "let y = 2 let z = 3", "1 + 2", "1 | 2", "[u8; 4]"],
    );
}

#[test]
fn conditions_and_loops() {
    expands(
        r#"
macro m(input: Tokens) -> Code {
    let names = ["a", "b", "c"]
    quote {
        $for n in names { let $n = $n }
        $for (i, n) in names.iter().enumerate() {
            $if i == 0 { first($n) } else if i == 1 { second($n) } else { rest($n, $i) }
        }
        let t = [$for n in names { $n, }]
        let u = P { $for n in names { $n: 0, } }
        let e = $("a").$("b").$("c")
    }
}
struct P { a: i32, b: i32, c: i32 }
fn first(s: str) {}
fn second(s: str) {}
fn rest(s: str, i: usize) {}
fn main() { m! {} }
"#,
        &[r#"let a = "a" let b = "b" let c = "c" first("a") second("b") rest("c", 2) let t = ["a", "b", "c",] let u = P { a: 0, b: 0, c: 0, } let e = "a".b.c"#],
    );
}

#[test]
fn spliced_code_is_one_unit() {
    let r = run(&[("main", "macro double(input: Tokens) -> Code { quote { $input * 2 } }\nmacro neg(input: Tokens) -> Code { quote { -$input } }\nfn main() { let a = double! { 1 + 2 }\n let b = neg! { double! { 3 - 4 } } }")]).ok();
    let shapes: Vec<String> = ["Binary(Mul", "Unary(Neg"].iter().map(|s| s.to_string()).collect();
    let ast = &r.asts[0];
    let lets: Vec<_> = ast.stmts.raw.iter().filter_map(|s| if let dream_ast::StmtKind::Let { init, .. } = s.kind { Some(format!("{:?}", ast.exprs[init].kind)) } else { None }).collect();
    assert!(lets[0].starts_with(&shapes[0]) && lets[1].starts_with(&shapes[1]), "{lets:?}");
}

fn local_names(r: &Run) -> Vec<String> {
    r.asts[0].pats.raw.iter().filter_map(|p| if let dream_ast::PatKind::Bind { name, .. } = p.kind { Some(name.sym.to_string()) } else { None }).collect()
}

#[test]
fn hygiene_renames_what_a_quote_introduces() {
    let src = r#"
macro swap2(input: Tokens) -> Code fails MacroError {
    var p = Parser(input)
    let a = p.expr()?
    p.expect(",")?
    let b = p.expr()?
    quote {
        let tmp = $a
        $a = $b
        $b = tmp
    }
}
macro define(input: Tokens) -> Code { quote { let $input = 5 } }
fn main() {
    var tmp = 1
    var other = 2
    swap2! { tmp, other }
    define! { visible }
    let q = visible
}
"#;
    let r = run(&[("main", src)]).ok();
    assert_eq!(r.text(0), "let tmp = tmp tmp = other other = tmp");
    let names = local_names(&r);
    assert!(names.contains(&"visible".into()) && names.iter().any(|n| n.starts_with("tmp#")), "{names:?}");
}

#[test]
fn names_resolve_where_the_macro_is() {
    let lib = "macro call(input: Tokens) -> Code { quote { helper(LIMIT, Hidden {}, $input) } }\nfn helper(n: i32, h: Hidden, x: i32) {}\nconst LIMIT: i32 = 3\nstruct Hidden {}\n";
    let r = run(&[("main", "use lib.call\nfn main() { let helper = 1\n call! { helper } }"), ("lib", lib)]).ok();
    let paths: Vec<String> = r.asts[0].exprs.raw.iter().filter_map(|e| if let dream_ast::ExprKind::Path(p) = e.kind { Some(r.asts[0].path_string(p)) } else { None }).collect();
    assert!(paths.contains(&"helper#lib".into()) && paths.contains(&"LIMIT#lib".into()) && paths.contains(&"helper".into()), "{paths:?}");
    let uses = r.asts[0].root.iter().filter(|i| matches!(r.asts[0].items[**i].kind, dream_ast::ItemKind::Use(u) if u.alias.sym.as_str().contains('#'))).count();
    assert_eq!(uses, 3);
    fails("macro bad(input: Tokens) -> Code { quote { local + 1 } }\nfn main() { let local = 1\n let x = bad! {} }", "E0312", "`local` is not known", "bad! {}");
}

#[test]
fn macros_expand_into_macros() {
    expands(
        r#"
macro count(input: Tokens) -> Code {
    if input.len == 0 { return quote { 0 } }
    let rest = input[1..]
    quote { 1 + count! { $rest } }
}
fn main() { let n = count! { a b c } }
"#,
        &["1 + count! { b c }", "1 + count! { c }", "1 + count! { }", "0"],
    );
    fails("macro forever(input: Tokens) -> Code { quote { 1 + forever! { x } } }\nfn main() { let n = forever! { x } }", "E0313", "more than 128", "forever! { x }");
}

#[test]
fn macros_used_inside_macros() {
    expands(
        r#"
macro twice(input: Tokens) -> Code { quote { { let v = $input
        v + v } } }
macro outer(input: Tokens) -> Code {
    let v = 20
    let n = twice! { v + 1 }
    quote { $n }
}
fn main() { let n = outer! {} }
"#,
        &["{ let v = v + 1 v + v }", "42"],
    );
}

#[test]
fn evaluates_programs() {
    let body = r#"
enum Tree { Leaf(i32) , Node { left: [Tree], value: i32 } }
struct Counter { n: u8 = 0 }
impl Counter { fn bump(mut self) -> u8 { self.n += 1
    self.n } }
fn squares(n: i32) -> Iter<i32> { for i in 0..n { yield i * i } }
fn check(n: i32) -> i32 fails MacroError { if n > 3 { fail MacroError { msg: "big", span: Span.none() } }
    n }
fn add_all(mut out: Vec<i32>, xs: [i32]) { for x in xs { out.push(x) } }
fn sum(t: Tree) -> i32 { match t { Leaf(n) => n, Node { left, value } => value + left.iter().map(|x| sum(x)).sum() } }
macro results(input: Tokens) -> Code {
    var out: Vec<str> = []
    var c = Counter {}
    c.bump()
    c.bump()
    out.push("{c.n}")
    out.push("{squares(5).collect():?}")
    out.push("{squares(1000000).skip(3).first():?}")
    out.push("{check(9) else { 7 }} {check(2) else { 7 }}")
    out.push("{check(9) catch { e => e.msg.len as i32 }}")
    quote { [$out] }
}
"#;
    expands(
        &format!(
            "{}{}",
            body,
            r#"macro more(input: Tokens) -> Code {
    var out: Vec<str> = []
    var xs = [3, 1, 2]
    add_all(mut xs, [9, 8])
    xs.sort()
    out.push("{xs:?} {xs.iter().rev().map(|x| x * 2).collect():?}")
    let t = Tree.Node { left: [Tree.Leaf(1), Tree.Leaf(2)], value: 39 }
    out.push("{sum(t)} {t:?}")
    var m: Map<str, i32> = Map.new()
    for w in "a b a c a".split(' ') { m.update(w, 0, |n| n += 1) }
    out.push("{m.get("a"):?} {m.len} {m.contains("z")}")
    let [first, ..rest] = xs else { return quote {} }
    out.push("{first} {rest:?} {xs[1..3]:?}")
    var i = 0
    let found = 'outer: loop { while true { i += 1
        if i * i > 50 { break 'outer i } } }
    out.push("{found:>4}|{found:<4}|{found:04}|{255u8:x}|{1.5:.2}")
    out.push("{200u8 +% 100} {200u8 +| 100} {-7 / 2} {1u32 << 4}")
    var total = 0
    let bump = |x| { total += x }
    bump(4)
    bump(5)
    out.push("{total}")
    quote { [$out] }
}
fn main() { let a = results! {}
    let b = more! {} }
"#
        ),
        &[
            r#"["2", "[0, 1, 4, 9, 16]", "Some(9)", "7 2", "3"]"#,
            r#"["[1, 2, 3, 8, 9] [18, 16, 6, 4, 2]", "42 Node \{ left: [Leaf(1), Leaf(2)], value: 39 \}", "Some(3) 3 false", "1 [2, 3, 8, 9] [2, 3]", "   8|8   |0008|ff|1.50", "44 255 -3 16", "9"]"#,
        ],
    );
}

#[test]
fn assigns_to_several_places() {
    expands(
        r#"
macro results(input: Tokens) -> Code {
    var (a, b) = (0u64, 1u64)
    for _ in 0..5 { (a, b) = (b, a + b) }
    var xs = [1u32, 2, 3]
    (xs[0], (_, xs[2])) = (xs[2], (9, xs[0]))
    _ = xs.len
    let text = "{a} {b} {xs:?}"
    quote { $text }
}
const A: str = results! {}
"#,
        &[r#""5 8 [3, 2, 1]""#],
    );
}

#[test]
fn changes_values_in_place() {
    expands(
        r#"
struct Bag { items: Vec<u32>, count: usize = 0 }
impl Bag {
    fn put(mut self, x: u32) -> usize {
        self.items.push(x)
        self.items.len
    }
    fn last(self) -> u32 { self.items[self.items.len - 1] }
}
enum Item {
    Pair(u32, u32)
    Three(u32, str, u32)
}
fn first(xs: [u32]) -> Option<u32> { if xs.is_empty() { None } else { Some(xs[0]) } }
fn grown(mut xs: Vec<u32>, n: u32) -> u32 {
    xs.push(n)
    n + 1
}
macro results(input: Tokens) -> Code {
    var out: Vec<str> = []
    var b = Bag { items: [4] }
    b.put(b.last() + 1)
    b.count = b.put(b.last() + 1)
    out.push("{b.items:?} {b.count}")
    var xs: Vec<u32> = [1]
    let n = grown(mut xs, xs.len as u32 + 6)
    out.push("{xs:?} {n}")
    for x in mut xs { x *= 10 }
    for x in mut xs {
        if x > 10 { break }
        x += 1
    }
    out.push("{xs:?}")
    let y = first(xs) else { return quote {} }
    let Some(z) = first(xs) else { return quote {} }
    let e = first([]) else { 3 }
    out.push("{y} {z} {e}")
    let (a, .., c) = (1, 2, 3, 4)
    let t = match Item.Three(5, "x", 6) {
        Pair(..) => 0
        Three(p, ..) => p
    }
    out.push("{a} {c} {t}")
    quote { [$out] }
}
fn main() { let a = results! {} }
"#,
        &[r#"["[4, 5, 6] 3", "[1, 7] 8", "[11, 70]", "11 11 3", "1 4 5"]"#],
    );
}

#[test]
fn errors_point_into_a_token() {
    fails(
        r#"
macro bad(input: Tokens) -> Code fails MacroError { fail MacroError { msg: "here", span: input.span.part(2, 4) } }
fn main() { bad! { abcdef } }
"#,
        "E0311",
        "here",
        "cd",
    );
}

#[test]
fn reads_and_changes_places() {
    expands(
        r#"
struct Line { text: String, at: [u8] }
macro results(input: Tokens) -> Code {
    var out: Vec<str> = []
    out.push(input[0].text[1..].replace("<", "["))
    var calls = 0
    let next = || {
        calls += 1
        0
    }
    var lines = [Line { text: "a-b".to_string(), at: [1, 2, 3] }]
    out.push("{lines[next()].at[1..].len} {calls}")
    out.push(lines[next()].text.replace("-", "+"))
    lines[next()].text.push_str("!")
    out.push("{lines[0].text} {calls}")
    quote { [$out] }
}
fn main() { let a = results! { "x<y" } }
"#,
        &[r#"["[y", "2 1", "a+b", "a-b! 3"]"#],
    );
}

#[test]
fn code_can_be_placed() {
    let r = run(&[("main", "macro m(input: Tokens) -> Code { quote { f(1); $(quote { g($input) }.at(input[1].span)) } }\nfn f(x: i32) {}\nfn g(x: i32) {}\nfn main() { m! { 1 + 2 } }\n")]).ok();
    let e = r.out.expansions.iter().find(|e| e.file == FileId(0)).unwrap();
    let at = |name: &str| e.tokens.iter().find(|t| t.kind == dream_ast::TokenKind::Ident && t.sym().as_str().starts_with(name)).map(|t| r.sm.text(if t.span().is_made() { e.site } else { t.span() }).to_owned()).unwrap();
    assert_eq!((at("f").as_str(), at("g").as_str()), ("m! { 1 + 2 }", "+"));
}

#[test]
fn stops_runaway_macros() {
    let main = "\nfn main() { m! {} }";
    let stops = |src: &str, msg: &str| fails_with(run_within(&[("main", src)], Options { fuel: 20_000_000, memory: 64 << 20, record: false }), "E0310", msg, "m! {}");
    stops(&format!("macro m(input: Tokens) -> Code {{ loop {{}}\n quote {{}} }}{main}"), "ran longer");
    for change in ["a.push(b.len)", "a[0] = b.len"] {
        stops(&format!("macro m(input: Tokens) -> Code {{ var a = [0; 100000]\n loop {{ let b = a\n {change} }}\n quote {{}} }}{main}"), "ran longer");
    }
    stops(&format!("macro m(input: Tokens) -> Code {{ var a = input.code()\n loop {{ let b = a\n a = b + quote {{ x }} }}\n quote {{}} }}{main}"), "ran longer");
    stops(&format!("fn f(n: i32) -> i32 {{ f(n + 1) + 1 }}\nmacro m(input: Tokens) -> Code {{ f(0)\n quote {{}} }}{main}"), "recursed too deeply");
    stops(&format!("macro m(input: Tokens) -> Code {{ var v = [0]\n loop {{ v.extend(v) }}\n quote {{}} }}{main}"), "more memory");
    for (made, work) in [
        ("\"ab\".repeat(1000000)", "if a == b { n += 1 }"),
        ("[0; 1000000]", "if a == b { n += 1 }"),
        ("(0..1000000).collect()", "a.sort()"),
        ("(0..1000000).collect()", "n = a.iter().rev().next().unwrap()"),
    ] {
        stops(&format!("macro m(input: Tokens) -> Code {{ var a = {made}\n let b = {made}\n var n = 0\n loop {{ {work} }}\n quote {{}} }}{main}"), "ran longer");
    }
    stops(&format!("macro m(input: Tokens) -> Code {{ var a = [[0; 10000]; 10000]\n for i in 0..10000 {{ a[i][0] = 1 }}\n quote {{}} }}{main}"), "more memory");
    let doubled = "comptime fn grown(c: Code, n: i32) -> Code { if n == 0 { c } else { let d = grown(c, n - 1)\n quote { $d $d } } }";
    for used in ["c", "Code.str(\"{c}\")"] {
        stops(&format!("{doubled}\nmacro m(input: Tokens) -> Code {{ let c = grown(quote {{ x }}, 60)\n {used} }}{main}"), "tokens of code");
    }
    stops(&format!("macro m(input: Tokens) -> Code {{ let v = [1]\n let n = v[4]\n quote {{}} }}{main}"), "index 4 is out of bounds");
    stops(&format!("macro m(input: Tokens) -> Code {{ let n = 200u8 + 100\n quote {{}} }}{main}"), "overflows u8");
}

#[test]
fn a_runaway_macro_is_told_once() {
    let calls = " m! {}\n".repeat(200);
    let o = Options { fuel: 2_000_000, memory: 64 << 20, record: false };
    let r = run_within(&[("main", &format!("macro m(input: Tokens) -> Code {{ loop {{}}\n quote {{}} }}\nfn main() {{\n{calls}}}"))], o);
    let told: Vec<_> = r.out.diags.iter().map(|d| (d.code, d.span.lo)).collect();
    assert_eq!(told.len(), 1, "{told:?}");
    let source = r.sm.text(r.out.diags[0].span);
    assert_eq!(source, "m! {}");
}

#[test]
fn a_macro_that_never_ends_keeps_none_but_its_own_calls_from_being_made() {
    let o = Options { fuel: 2_000_000, memory: 64 << 20, record: true };
    let shapes = "macro ends(input: Tokens) -> Code { quote { struct Made {} } }\nends! {}\ncomptime fn derive_named(t: Type) -> Code { quote { fn named() {} } }\n@derive(Named)\nstruct Shape {}\n";
    let main = format!("macro never(input: Tokens) -> Code {{ loop {{}}\n quote {{}} }}\nfn main() {{\n{}}}", " never! {}\n".repeat(100));
    for modules in [[("main", &main[..]), ("shapes", shapes)], [("shapes", shapes), ("main", &main[..])]] {
        let r = run_within(&modules, o);
        let told: Vec<_> = r.out.diags.iter().map(|d| (d.code, r.sm.text(d.span))).collect();
        assert_eq!(told, [("E0310", "never! {}")]);
        assert_eq!(r.made_in("shapes"), ["struct Made {}", "fn named() {}"]);
    }
}

#[test]
fn what_looks_at_a_whole_module_is_made_though_another_macro_fails() {
    let fails = "macro refuses(input: Tokens) -> Code { panic(\"no\") }\nrefuses! {}\nfn main() {}";
    let counts = "macro counted(input: Tokens) -> Code { let n = Module.here().items().len()\n quote { const COUNT: usize = $n } }\ncounted! {}\nstruct Shape {}\n";
    for modules in [[("main", fails), ("shapes", counts)], [("shapes", counts), ("main", fails)]] {
        let r = run_within(&modules, Options { record: true, ..Options::default() });
        assert_eq!(r.out.diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E0310"]);
        let made = r.made_in("shapes");
        assert!(made.len() == 1 && made[0].starts_with("const COUNT: usize = "), "{made:?}");
    }
}

#[test]
fn useful_errors() {
    fails("fn main() { nothing! { x } }", "E0314", "there is no macro `nothing`", "nothing");
    fails("@derive(Shiny)\nstruct S {}", "E0314", "`Shiny` cannot be derived", "Shiny");
    let r = run(&[("main", "@derive(Pack)\nstruct S {}")]);
    assert!(r.out.diags[0].render(&r.sm, false).contains("        use std.pack.Pack\n        @derive(Pack)"), "{}", r.out.diags[0].render(&r.sm, false));
    fails_with(r, "E0314", "`Pack` cannot be derived", "Pack");
    fails("macro m(input: Tokens) -> Code { quote { let = } }\nfn main() { m! {} }", "E0315", "does not parse", "m! {}");
    fails("macro m(input: Tokens) -> Code fails MacroError { var p = Parser(input)\n p.expect(\"from\")?\n quote {} }\nfn main() { m! { select } }", "E0311", "expected `from`, found `select`", "select");
    fails("macro m(input: Tokens) -> Code fails MacroError { var p = Parser(input)\n p.ident()?\n p.ident()?\n quote {} }\nfn main() { m! { one } }", "E0311", "expected a name, found the end of the input", "}");
}

#[test]
fn derives_reach_generic_types() {
    let r = run(&[(
        "main",
        "trait Show { fn show(self) }
comptime fn derive_show(t: Type) -> Code { quote { impl Show for $t { fn show(self) { $for f in t.fields { self.$f.show() } } } } }
@derive(Show)
struct Pair<A, B: Copy> { a: A, b: B }
",
    )])
    .ok();
    assert_eq!(r.text(0), "impl Show for Pair<A, B> { fn show(self) { self.a.show() self.b.show() } }");
    let ast = &r.asts[0];
    let found = ast.root.iter().find_map(|i| if let dream_ast::ItemKind::Impl { generics, .. } = ast.items[*i].kind { Some(generics) } else { None }).unwrap();
    let bounds: Vec<usize> = ast.generic_params[found.params].iter().map(|p| p.bounds.len()).collect();
    assert_eq!(bounds, [1, 2]);
}

#[test]
fn a_derive_that_names_the_parameters_adds_no_bound() {
    let r = run(&[(
        "main",
        "trait Mark { fn mark(self) }
comptime fn derive_mark(t: Type) -> Code { quote { impl<$for g in t.generics { $(Code.ident(g)), }> Mark for $t { fn mark(self) {} } } }
@derive(Mark)
struct Pair<A, B: Copy> { a: A, b: B }
@derive(Mark)
struct Plain { a: u8 }
",
    )])
    .ok();
    let ast = &r.asts[0];
    let bounds: Vec<Vec<usize>> = ast.root.iter().filter_map(|i| if let dream_ast::ItemKind::Impl { generics, .. } = ast.items[*i].kind { Some(ast.generic_params[generics.params].iter().map(|p| p.bounds.len()).collect()) } else { None }).collect();
    assert_eq!(bounds, [vec![0, 1], vec![]]);
}

#[test]
fn reflection() {
    expands(
        r#"
comptime fn derive_about(t: Type) -> Code {
    let kinds = t.variants.iter().map(|v| "{v.name}:{v.fields.len}:{v.is_unit}").collect()
    let fields = t.fields.iter().map(|f| "{f.name} {f.ty} {f.ty.name} {f.ty.args.len} {f.default is Some(_)} {f.has("skip")}").collect()
    let head = "{t.name} {t.kind:?} {t.module} {t.generics:?}"
    quote { const $(Code.ident(t.name.to_upper())): [str; $(kinds.len + fields.len + 1)] = [$head, $for k in kinds { $k, } $for f in fields { $f, }] }
}
@derive(About)
struct Item<T> {
    @skip
    id: u64 = 1 + 2
    tags: Vec<Map<str, T>>
    next: Option<Item<T>>
}
@derive(About)
enum E { A, B(i32, str), C { x: u8 } }
"#,
        &[
            r#"const ITEM: [str; 4] = ["Item Struct main [\"T\"]", "id u64 u64 0 true true", "tags Vec<Map<str, T>> Vec 1 false false", "next Option<Item<T>> Option 1 false false",]"#,
            r#"const E: [str; 4] = ["E Enum main []", "A:0:true", "B:2:false", "C:1:false",]"#,
        ],
    );
}

#[test]
fn groups_appear_only_where_they_matter() {
    expands(
        r#"
macro m(input: Tokens) -> Code {
    let sum = quote { a + b }
    let product = quote { a * b }
    let call = quote { f(a + b) }
    let block = quote { { a } }
    let none: Vec<Code> = []
    let empty = none.iter().map(|x| quote { $x }).collect()
    quote {
        let x = $sum * 2
        let x = 2 + $product
        let x = $sum.abs()
        let x = -$call
        let x = -$product
        let x = $sum - $sum
        let x = f(a) || $block
        let x = g($sum, $product)
        let x = g($(none.join(",")))
        let x = g($(empty.join(",")))
    }
}
const a: i32 = 1
const b: i32 = 2
fn f(x: i32) -> bool { true }
fn g() {}
fn main() { m! {} }
"#,
        &["let x = (a + b) * 2 let x = 2 + a * b let x = (a + b).abs() let x = -f(a + b) let x = -(a * b) let x = (a + b) - (a + b) let x = f(a) || ({ a }) let x = g(a + b, a * b) let x = g() let x = g()"],
    );
}

#[test]
fn joined_code_has_no_brackets() {
    expands(
        r#"
macro cut(input: Tokens) -> Code { input[..2].code() + input[2..].code() }
macro listed(input: Tokens) -> Code { [input[..2].code(), input[2..].code()].join("") }
macro grown(input: Tokens) -> Code {
    var out = Code.empty()
    out += input[..2].code()
    out += input[2..].code()
    out
}
macro turned(input: Tokens) -> Code {
    let all = quote { a * } + input[2..].code() + quote { - 1 }
    quote { $all * 2 }
}
macro kept(input: Tokens) -> Code { let sum = input.code()
 quote { a * } + quote { $sum } }
macro operands(input: Tokens) -> Code { [input.code(), quote { c }].join("*") }
macro beside(input: Tokens) -> Code { let (one, two) = (input[..1].code(), input[1..].code())
 quote { $one $two } }
macro doubled(input: Tokens) -> Code { let (one, two) = (input[..1].code(), input[1..].code())
 let both = quote { $one $two }
 quote { $both * 2 } }
macro arms(input: Tokens) -> Code { let arm = input.code()
 quote { match a { $arm => 1, _ => 2 } } }
macro cast(input: Tokens) -> Code { let whole = input.code()
 quote { $whole < 1 } }
const a: i32 = 1
const b: i32 = 2
const c: i32 = 3
fn main() {
    let x = cut! { a * b + c }
    let x = listed! { a * b + c }
    let x = grown! { a * b + c }
    let x = turned! { a * b + c }
    let x = kept! { b + c }
    let x = operands! { a + b }
    let x = beside! { a - 1 }
    let x = doubled! { a - 1 }
    let x = arms! { n if n > 3 }
    let x = cast! { a as i32 }
}
"#,
        &[
            "a * b + c",
            "a * b + c",
            "a * b + c",
            "(a * b + c - 1) * 2",
            "a * (b + c)",
            "(a + b) * c",
            "a - 1",
            "(a - 1) * 2",
            "match a { n if n > 3 => 1, _ => 2 }",
            "a as i32 < 1",
        ],
    );
}

struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn expr(&mut self, depth: usize) -> String {
        if depth == 0 {
            return ["a", "b", "c", "1", "2.5", "true", "\"x{a + b}y\"", "[1, 2]"][self.roll(8)].into();
        }
        let e = |d: &mut Dice| d.expr(depth - 1);
        match self.roll(16) {
            0 => format!("{} + {}", e(self), e(self)),
            1 => format!("{} * {}", e(self), e(self)),
            2 => format!("{} - {}", e(self), e(self)),
            3 => format!("({})", e(self)),
            4 => format!("f({}, {})", e(self), e(self)),
            5 => format!("g<Vec<Vec<i64>>>({})", e(self)),
            6 => format!("h(|x| x < ({}))", e(self)),
            7 => format!("(({}) == -({}))", e(self), e(self)),
            8 => format!("a.b(\n{},\n{}\n).c?", e(self), e(self)),
            9 => format!("{{\n let y = {}\n y\n -{}\n}}", e(self), e(self)),
            10 => format!("if ({}) < ({}) {{ {} }} else {{ {} }}", e(self), e(self), e(self), e(self)),
            11 => format!("match a {{ Some(n) if n > ({}) => {}, 1..5 | 7 => {}\n _ => {} }}", e(self), e(self), e(self), e(self)),
            12 => format!("{} || {{ {} }}", e(self), e(self)),
            13 => format!("({} as Vec<i64>) && !({})", e(self), e(self)),
            14 => format!("P {{ x: {}, y: a[{}..] }}", e(self), e(self)),
            _ => format!("{{\n return\n {}\n}}", e(self)),
        }
    }
}

#[test]
fn code_cut_anywhere_and_joined_is_the_code() {
    const WAYS: usize = 9;
    let mut src = String::from(
        r#"
comptime fn pieces(input: Tokens) -> Vec<Code> {
    var ends: Vec<usize> = Vec.new()
    var i = 0
    loop {
        if input[i].text == ";" { break }
        ends.push((input[i].text.to_i64().unwrap() as usize))
        i += 1
    }
    let all = input[i + 1..]
    var out: Vec<Code> = Vec.new()
    var from = 0
    for end in ends {
        out.push(all[from..end].code())
        from = end
    }
    out.push(all[from..].code())
    out
}
macro way_0(input: Tokens) -> Code { var out = Code.empty()
 for p in pieces(input) { out = out + p }
 out }
macro way_1(input: Tokens) -> Code { var out = Code.empty()
 for p in pieces(input) { out += p }
 out }
macro way_2(input: Tokens) -> Code { pieces(input).join("") }
macro way_3(input: Tokens) -> Code { var out = Code.empty()
 for p in pieces(input).iter().rev() { out = p + out }
 out }
macro way_4(input: Tokens) -> Code { let all = pieces(input)
 let half = all.len / 2
 all[..half].join("") + all[half..].join("") }
macro way_5(input: Tokens) -> Code { var out = Code.empty()
 let all = pieces(input)
 for i in 0..all.len { out += if i % 3 == 0 && i + 1 < all.len { all[i] + all[i + 1] } else if i % 3 == 1 { Code.empty() } else { all[i] } }
 out }
macro way_6(input: Tokens) -> Code { let whole = pieces(input).join("")
 quote { $whole } }
macro way_7(input: Tokens) -> Code { let all = pieces(input)
 all.iter().fold(Code.empty(), |sum, one| (sum + Code.empty()) + (Code.empty() + one)) }
macro way_8(input: Tokens) -> Code { let at = input.iter().position(|t| t.text == ";").unwrap()
 var out = Code.empty()
 for t in input[at + 1..].iter().enumerate() { out += if t.1.text == "a" { t.1.code() } else { input[at + 1 + t.0..at + 2 + t.0].code() } }
 out }
fn main() {
"#,
    );
    let mut dice = Dice(std::env::var("DREAM_SEED").map_or(90, |s| s.parse().unwrap()));
    let mut wanted = vec![];
    for n in 0..WAYS * 60 {
        let depth = 1 + n % 3;
        let e = dice.expr(depth);
        let count = dream_parse::lexer::lex(&e, 0).tokens.len() - 1;
        if count < 5 {
            continue;
        }
        let mut cuts: Vec<usize> = (0..if n % 5 == 0 { 12 } else { 1 + dice.roll(4) }).map(|_| dice.roll(count + 1)).collect();
        cuts.sort();
        let cuts: String = cuts.iter().map(|c| format!("{c} ")).collect();
        src += &format!("way_{}! {{ {cuts};", n % WAYS);
        wanted.push(src.len());
        src += &format!("{e} }}\n");
        wanted.push(src.len() - 3);
    }
    src += "}\n";
    let r = run(&[("main", &src)]);
    assert!(r.out.diags.iter().all(|d| !d.code.starts_with("E031")), "{}", r.out.diags.iter().take(3).map(|d| d.render(&r.sm, false)).collect::<String>());
    let made: Vec<_> = r.out.expansions.iter().filter(|e| e.file == FileId(0)).collect();
    assert_eq!(made.len(), wanted.len() / 2);
    let mut seen = 0;
    let all = dream_parse::lexer::lex(&src, r.sm.file(FileId(0)).base).tokens;
    for (made, ends) in made.iter().zip(wanted.chunks(2)) {
        let start = r.sm.file(FileId(0)).base as usize;
        let want: Vec<_> = all.iter().filter(|t| t.lo as usize >= start + ends[0] && t.hi as usize <= start + ends[1]).collect();
        let text = &src[ends[0]..ends[1]];
        assert_eq!(made.tokens.len(), want.len(), "{text}\n{}", render(&made.tokens));
        for (i, (m, w)) in made.tokens.iter().zip(want).enumerate() {
            let before = if i == 0 { None } else { Some(made.tokens[i - 1].kind) };
            let is_free = before.is_none_or(|k| k.is_open() || dream_parse::binding_strength(k) > 0 || matches!(k, dream_ast::TokenKind::Comma));
            assert_eq!((m.kind, m.lo, m.hi), (w.kind, w.lo, w.hi), "{text}");
            assert!(m.kind.is_open() || m.kind.is_close() || m.val == w.val, "{text}");
            assert!(is_free || m.nl == w.nl && (m.ws || m.nl) == (w.ws || w.nl), "{text}\n{}", render(&made.tokens));
            seen += 1;
        }
    }
    assert!(seen > 5000, "{seen}");
}

#[test]
fn a_constant_tells_its_type() {
    expands(
        r#"
macro types(input: Tokens) -> Code {
    var all = ""
    for i in Module.here().items() { if i.kind == Const || i.kind == Other || i.kind == Impl {
        all = "{all}{i.name}: {if i.ty is Some(t) { t.text } else { "none" }}; "
        for m in i.items { all = "{all}{m.name}: {if m.ty is Some(t) { t.text } else { "none" }}; " }
    } }
    Code.str(all)
}
struct Room {}
const SIZES: [usize; 3] = [1, 2, 3]
pub const FIRST: Option<Vec<Room>> = None
foreign let count: u64 = 0
impl Room { const DOORS: (u8, bool) = (1, true)
 fn wide(self) -> u32 { 1 } }
const TOLD: str = types! {}
"#,
        &[r#""SIZES: [usize; 3]; FIRST: Option<Vec<Room>>; count: u64; : Room; DOORS: (u8, bool); wide: none; TOLD: str; ""#],
    );
}

#[test]
fn a_module_tells_what_use_brings() {
    let told = "pub macro told(input: Tokens) -> Code {\n    let m = if input.is_empty { Module.here() } else { Module.named(input[0].text).unwrap() }\n    Code.str(m.uses().iter().map(|u| \"{if u.is_pub { \"pub \" } else { \"\" }}{u.name}={u.module.name}/{u.item:?}\").collect().join(\", \"))\n}\n";
    let other = "pub fn is_long(n: u32) -> bool { n > 9 }\npub fn is_short(n: u32) -> bool { n < 9 }\npub enum Kind { Round, Flat }\nmacro own(input: Tokens) -> Code { Code.str(\"{Module.here().uses().len}\") }\npub const N: str = own! {}\n";
    let main = "use other.is_long as long\nuse asks.told\nuse other\nuse other.{is_short, Kind.Round as Ring}\npub use other.{Kind, N as number}\nuse nowhere\n\nconst HERE: str = told! {}\nconst THERE: str = told! { other }\n";
    let r = run(&[("main", main), ("asks", &told), ("other", other)]);
    let r = r.ok();
    let made = r.made_in("main");
    assert_eq!(made[0], r#""pub Kind=other/Some(\"Kind\"), Ring=other/Some(\"Kind.Round\"), is_short=other/Some(\"is_short\"), long=other/Some(\"is_long\"), pub number=other/Some(\"N\"), other=other/None, told=asks/Some(\"told\")""#);
    assert_eq!(made[1], "\"\"");
    assert_eq!(r.made_in("other"), ["\"0\""]);
}

#[test]
fn a_token_becomes_code_where_it_stands() {
    expands(
        "macro m(input: Tokens) -> Code { let t = input[0]\n quote { let $t = T.$(t.code()) } }\nfn main() { m! {\n    one\n} }",
        &["let one = T.one"],
    );
}

#[test]
fn the_same_input_makes_the_same_output() {
    let mut src = String::from(
        r#"
const LIMIT: u32 = 10
struct P { size: u32 }
fn risky(n: u32) -> u32 { n }
macro inner(input: Tokens) -> Code { quote { quote { let kept = 4
 P { size: kept + LIMIT }.size } } }
macro outer(input: Tokens) -> Code { inner! {} }
macro again(input: Tokens) -> Code { quote { let t = outer! {}
 let u = risky($input)
 t + u } }
"#,
    );
    for i in 0..300 {
        src += &format!("@derive(Eq, Hash, Debug)\nstruct S{i} {{ a: u32, b: str }}\nfn f{i}() -> u32 {{ again! {{ {i} }} }}\n");
    }
    src += "fn main() {}\n";
    let shape = |threads: usize| {
        dream_base::par::set_threads(threads);
        let r = run(&[("main", &src)]).ok();
        let made: Vec<String> = r.out.expansions.iter().map(|e| format!("{} {:?} {:?}", e.name, e.site, e.tokens)).collect();
        (made, format!("{:?}", r.asts))
    };
    let first = shape(1);
    for threads in [2, 7, 7, 7] {
        assert!(shape(threads) == first, "{threads} threads");
    }
}

#[test]
fn a_macro_made_by_a_macro_keeps_its_names() {
    expands(
        r#"
const LIMIT: u32 = 10
struct P { size: u32 }
macro inner(input: Tokens) -> Code { quote { quote { let kept = 4
 P { size: kept + LIMIT }.size } } }
macro outer(input: Tokens) -> Code { inner! {} }
fn main() { let n = outer! {} }
"#,
        &["quote { let kept = 4 P { size: kept + LIMIT }.size }", "let kept = 4 P { size: kept + LIMIT }.size"],
    );
}

#[test]
fn damaged_types_are_read_as_far_as_they_go() {
    let whole = "@derive(Eq, Json(a))\npub struct S<A, const N: usize> { a: [A; N] = [1, 2], @b(1) c: fn(u8) -> (u8, u8) }\n@derive(Eq)\nenum E { A { x: S<u8, 3> }, B(u8, { 1 }), C }\n";
    let pieces = ["", "(", ")", "{", "}", "{{(\"{}\")", "{{(\"{}\")}", "]", "<", "\n", "@i("];
    for at in (0..whole.len()).filter(|i| whole.is_char_boundary(*i)) {
        for (n, piece) in pieces.iter().chain(&pieces).enumerate() {
            let rest = if n < pieces.len() { "" } else { &whole[(at + n % 3).min(whole.len())..] };
            let text = format!("{}{piece}{rest}", &whole[..at]);
            let mut sm = SourceMap::default();
            let id = sm.add("main.dream", "main", text);
            let (ast, _) = dream_parse::parse_file(id, sm.file(id));
            for item in ast.root.iter() {
                let (tokens, read) = crate::reflect::read_item(&ast, *item);
                let fields = || read.fields.iter().chain(read.variants.iter().flat_map(|v| &v.fields));
                let attrs = read.attrs.iter().chain(fields().flat_map(|f| &f.attrs)).chain(read.variants.iter().flat_map(|v| &v.attrs));
                for range in attrs.map(|a| a.1).chain(fields().flat_map(|f| [f.ty, f.default])) {
                    assert!(tokens.get(range.range()).is_some(), "{}", &*sm.file(id).text);
                }
            }
        }
    }
}

fn lays_out(functions: &str, body: &str) -> Result<(String, Vec<String>), String> {
    let Run { sm, asts, .. } = run(&[("main", functions)]).ok();
    let of = |f: &crate::Functions| f.lay_out("main", dream_base::Symbol::intern("lines"), body, 60, &|text, width, indent| format!("<{text}|{width}|{indent}>"));
    let made = crate::with_functions(&asts, &sm, &Default::default(), 1, |f, _| of(f)).pop().unwrap();
    made.map(|(text, free)| (text, free.into_iter().map(|r| body[r].to_owned()).collect()))
}

#[test]
fn a_function_that_lays_out_sees_what_stands_between_the_tokens() {
    let shows = r#"
comptime fn lines(input: Tokens, width: usize) -> String {
    var out = String.new()
    for i in 0..=input.len() {
        out.push_str("{input.breaks(i)}")
        for c in input.comments(i) { out.push_str("({c.breaks}{c.text})") }
        if i < input.len() { out.push_str("[{input[i].raw}]") }
    }
    out
}
"#;
    let body = " a // é\n\n  b /* x /* y */ */ \"\\u{41}{ c :>3}\"\n// end\n";
    assert_eq!(lays_out(shows, body).unwrap().0, "0[a]2(0// é)[b]0(0/* x /* y */ */)[\"\\u{41}{]0[c]0[:>3]0[}\"]1(1// end)");
    assert_eq!(lays_out(shows, "").unwrap().0, "0");
    assert_eq!(lays_out(shows, "a://b //c").unwrap().0, "0[a]0[:]0[/]0[/]0[b]0(0//c)");
    assert_eq!(lays_out(shows, "a )").unwrap_err(), "its text cannot be read");
    let inner = shows.replace("fn lines(input: Tokens, width: usize) -> String {", "fn lines(whole: Tokens, width: usize) -> String {\n    let input = whole[1..2]");
    assert_eq!(lays_out(&inner, "a\nb // c\nd").unwrap().0, "1[b]1(0// c)");
}

#[test]
fn a_function_that_lays_out_gets_pieces_of_ordinary_code() {
    let asks = r#"
comptime fn lines(input: Tokens, width: usize) -> String
    fails MacroError
{
    var p = Parser.new(input)
    p.expect("a")
    let b = p.take(3)
    "{input.raw()} {b.laid_out(width - 1)} {b[1..].laid_out(7, indent: 2)} {b[0..1].spaced_freely().raw()}"
}
"#;
    let (text, free) = lays_out(asks, "a b +  c d").unwrap();
    assert_eq!(text, "a b +  c d <b +  c|59|0> <+  c|7|2> b");
    assert_eq!(free, ["b +  c", "+  c"]);
    assert_eq!(lays_out(asks, "x").unwrap_err(), "expected `a`, found `x`");
}

#[test]
fn a_function_that_lays_out_and_goes_wrong_is_no_failure() {
    let fails = |inside: &str| lays_out(&format!("comptime fn lines(input: Tokens, width: usize) -> String {{ {inside} }}"), "a").unwrap_err();
    assert_eq!(fails("panic(\"no\")"), "`lines` stopped: the macro panicked: no");
    assert!(fails("loop {}").contains("too many steps"), "{}", fails("loop {}"));
    assert!(fails("lines(input, width + 1)").starts_with("`lines` stopped: "));
    let grown = fails("var s = \"abcdefgh\".to_string()\n loop { s = \"{s}{s}\" }");
    assert!(grown.contains("too much memory"), "{grown}");
    assert!(fails("input.gap(3).to_string()").contains("no gap 3 beside 1 tokens"));
    assert!(fails("Tokens.of(\"b c\", input.span()).gap(0).to_string()").contains("stand in the body"));
    assert_eq!(lays_out("fn lines(a: u8) -> u8 { a }", "a").unwrap_err(), "`lines` is no `comptime fn lines(input: Tokens, width: usize) -> String`");
    assert_eq!(lays_out("", "a").unwrap_err(), "there is no function `lines` in `main`");
    let asks = |what: &str| format!("macro m(input: Tokens) -> Code {{ let x = input.{what}\n quote {{}} }}\nfn main() {{ m! {{ a }} }}");
    fails_with(run(&[("main", &asks("gap(0)"))]), "E0310", "only a function that `@format(..)` names", "m! { a }");
    fails_with(run(&[("main", &asks("comments(0)"))]), "E0310", "only a function that `@format(..)` names", "m! { a }");
}
