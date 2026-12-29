use crate::verify::verify;
use crate::{Options, check, print};
use dream_ast::Sheet;
use dream_base::par::par_for;
use dream_base::{Diag, SourceMap};
use dream_thir::Program;
use std::sync::LazyLock;

struct Checked {
    sm: SourceMap,
    program: Program,
    diags: Vec<Diag>,
}

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

static STD: LazyLock<Vec<(String, String)>> = LazyLock::new(|| {
    programs("std").into_iter().map(|(path, text)| (format!("std.{}", std::path::Path::new(&path).file_stem().unwrap().to_str().unwrap()), text)).collect()
});

fn programs(dir: &str) -> Vec<(String, String)> {
    let mut files: Vec<_> = std::fs::read_dir(format!("{ROOT}/{dir}")).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files.iter().map(|p| (p.display().to_string(), std::fs::read_to_string(p).unwrap())).collect()
}

fn run(modules: &[(&str, &str)], options: Options) -> Checked {
    let mut sm = SourceMap::default();
    let mut asts: Vec<Sheet> = vec![];
    let mut diags = vec![];
    for (name, text) in modules.iter().copied().chain(STD.iter().map(|(n, t)| (&n[..], &t[..]))) {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, d) = dream_parse::parse_file(id, sm.file(id));
        asts.push(ast.into());
        diags.extend(d);
    }
    diags.extend(dream_expand::expand(&mut asts, &mut sm));
    assert!(diags.is_empty(), "{}", render(&diags, &sm));
    let (program, diags) = check(&asts, &sm, options);
    Checked { sm, program, diags }
}

fn render(diags: &[Diag], sm: &SourceMap) -> String {
    diags.iter().map(|d| d.render(sm, false)).collect()
}

impl Checked {
    fn ok(self) -> Checked {
        assert!(self.diags.is_empty(), "{}", render(&self.diags, &self.sm));
        let wrong: Vec<Diag> = verify(&self.program).into_iter().map(|(span, msg)| Diag::error("THIR", span, msg)).collect();
        assert!(wrong.is_empty(), "{} problems\n{}", wrong.len(), render(&wrong[..wrong.len().min(60)], &self.sm));
        self
    }
    fn thir(&self) -> String {
        print::user_program(&self.program, &self.sm)
    }
}

#[test]
fn all_of_std() {
    run(&[("main", "fn main() {}")], Options { check_all: true, hashes: true, ..Default::default() }).ok();
}

#[test]
fn lengths_that_are_computed_have_hashes() {
    let of = |n: &str| {
        let text = format!("const N: u32 = 3\nstruct A {{ a: [usize; {n}] }}\nfn main() {{}}");
        let p = run(&[("main", &text)], Options { check_all: true, hashes: true, ..Default::default() }).ok().program;
        p.defs[p.lengths.iter().find(|l| p.path(l.0).starts_with("main.")).unwrap().0].hash
    };
    assert_eq!(of("N as usize"), of("N as usize"));
    assert_ne!(of("N as usize"), of("(N + 1) as usize"));
}

fn a_quarter_of_programs_and_examples(quarter: usize) {
    for dir in ["tests/run", "examples"] {
        let all: Vec<(String, String)> = programs(dir).into_iter().map(|(path, text)| (std::path::Path::new(&path).file_stem().unwrap().to_str().unwrap().to_owned(), text)).collect();
        let own: Vec<_> = all.iter().skip(quarter).step_by(4).collect();
        par_for(own.len(), 1, |i| {
            let (name, text) = own[i];
            println!("{dir}/{name}");
            let beside = all.iter().filter(|(other, _)| other != name && text.contains(&format!("use {other}.")));
            let modules: Vec<(&str, &str)> = std::iter::once((&**name, &**text)).chain(beside.map(|(n, t)| (&**n, &**t))).collect();
            run(&modules, Options::default()).ok();
        });
    }
}

#[test]
fn programs_and_examples_first_quarter() {
    a_quarter_of_programs_and_examples(0);
}

#[test]
fn programs_and_examples_second_quarter() {
    a_quarter_of_programs_and_examples(1);
}

#[test]
fn programs_and_examples_third_quarter() {
    a_quarter_of_programs_and_examples(2);
}

#[test]
fn programs_and_examples_last_quarter() {
    a_quarter_of_programs_and_examples(3);
}

fn accept(cases: &[&str]) {
    let modules: Vec<(String, &str)> = cases.iter().enumerate().map(|(i, c)| (format!("case{i}"), *c)).collect();
    let mut all = vec![("main", "fn main() {}")];
    all.extend(modules.iter().map(|(n, t)| (&n[..], *t)));
    run(&all, Options::default()).ok();
}

#[track_caller]
fn reject(cases: &[(&str, &[(&str, u32, &str)])]) {
    let modules: Vec<(String, &str)> = cases.iter().enumerate().map(|(i, c)| (format!("case{i}"), c.0)).collect();
    let mut all = vec![("main", "fn main() {}")];
    all.extend(modules.iter().map(|(n, t)| (&n[..], *t)));
    let c = run(&all, Options::default());
    let mut wrong = String::new();
    for (i, (text, want)) in cases.iter().enumerate() {
        let mine: Vec<&Diag> = c.diags.iter().filter(|d| c.sm.loc(d.span.lo).is_some_and(|l| l.file.module == format!("case{i}"))).collect();
        let same = mine.len() == want.len() && mine.iter().zip(*want).all(|(d, w)| d.code == w.0 && c.sm.loc(d.span.lo).unwrap().line == w.1 && d.render(&c.sm, false).contains(w.2));
        if !same {
            wrong += &format!("--- expected {want:?} for\n{}\n+++ found\n{}\n", text.trim(), mine.iter().map(|d| d.render(&c.sm, false)).collect::<String>());
        }
    }
    let lost: Vec<Diag> = c.diags.iter().filter(|d| !c.sm.loc(d.span.lo).is_some_and(|l| l.file.module.starts_with("case"))).cloned().collect();
    assert!(wrong.is_empty() && lost.is_empty(), "{wrong}{}", render(&lost, &c.sm));
}

#[test]
fn accepts_enums_and_patterns() {
    accept(&[
        "enum Shape { Circle { r: f64 }\n Square(f64)\n Empty }
fn area(s: Shape) -> f64 { match s { Circle { r } => r * r, Square(a) => a * a, Empty => 0 } }
fn pick(n: i32) -> Shape { if n == 0 { return Empty }\n if n < 0 { Shape.Square(1) } else { Circle { r: 2.0 } } }",
        "fn name(n: u8) -> str { match n { 0 => \"none\", 1 | 2 => \"few\", 3..=9 => \"some\", x if x % 2 == 0 => \"even\", _ => \"odd\" } }",
        "struct P { x: i32\n y: i32 }
fn f(p: P) -> i32 { match p { P { x: 0, y } => y, P { x, .. } => x } }
fn g(p: P) -> bool { p is P { x: 1, .. } && !(p is P { y: 2.., .. }) }",
        "fn head(xs: [i32]) -> i32 { match xs { [] => 0, [x] => x, [first, ..rest] => first + rest.len as i32 } }
fn ends(xs: [i32]) -> i32 { match xs { [a, .., b] => a + b, _ => 0 } }",
        "enum Tree { Leaf\n Node(Box2) }\nstruct Box2 { items: Vec<Tree> }
fn size(t: Tree) -> usize { match t { Leaf => 1, Node(b) => b.items.iter().map(|x| size(x)).sum() } }",
        "fn pair(a: Option<i32>, b: Option<i32>) -> i32 { match (a, b) { (Some(x), Some(y)) => x + y, (Some(x), None) | (None, Some(x)) => x, (None, None) => 0 } }",
        "fn b(x: bool, y: bool) -> i32 { match (x, y) { (true, _) => 1, (false, true) => 2, (false, false) => 3 } }",
        "fn whole(o: Option<i32>) -> i32 { match o { n @ Some(3) => if n is Some(k) { k } else { 0 }, Some(x) => x, None => 1 } }",
        "enum Color { Red\n Green }\nfn next(c: Color) -> Color { let n = match c { Red => Green\n Green => Red }\n n }",
    ]);
}

#[test]
fn accepts_generics_and_traits() {
    accept(&[
        "trait Key { fn key(self) -> u64 }\nfn low<T: Key>(x: T, mask: u64) -> u64 { x.key() & mask }\nfn first<T: Key>(xs: [T]) -> u64 { low(xs[0], 7) }\nstruct Held<T> { x: T }\nimpl<T> Held<T> { fn seen(self) -> view T { self.x } }\nfn second<T: Key>(h: Held<T>) -> u64 { low(h.seen(), 7) }",
        "fn five(stop: bool) -> i32 {\n let f = || { loop { if stop { return 4 } }\n 5 }\n f()\n}",
        "fn id<T>(x: T) -> T { x }\nfn two() -> (i32, str) { (id(1), id(\"a\")) }",
        "struct Pair<A, B> { a: A\n b: B }
impl<A, B> Pair<A, B> { fn swap(self) -> Pair<B, A> where A: Copy, B: Copy { Pair { a: self.b, b: self.a } } }
fn f() -> str { let p = Pair { a: 1, b: \"x\" }\n p.swap().a }",
        "trait Area { fn area(self) -> f64\n fn twice(self) -> f64 { self.area() * 2 } }
struct Sq { s: f64 }\nimpl Area for Sq { fn area(self) -> f64 { self.s * self.s } }
fn total<T: Area>(xs: [T]) -> f64 { var sum = 0.0\n for x in xs { sum += x.twice() }\n sum }
fn use_it() -> f64 { total([Sq { s: 1 }, Sq { s: 2 }]) }",
        "trait Shape: Named { fn sides(self) -> u32 }\ntrait Named { fn name(self) -> str }
struct T3 {}\nimpl Named for T3 { fn name(self) -> str { \"t\" } }\nimpl Shape for T3 { fn sides(self) -> u32 { 3 } }
fn describe<S: Shape>(s: S) -> usize { s.name().len + s.sides() as usize }\nfn f() -> usize { describe(T3 {}) }",
        "trait Source { type Item\n fn get(self) -> Self.Item }
struct One {}\nimpl Source for One { type Item = u16\n fn get(self) -> u16 { 1 } }
fn take<S: Source>(s: S) -> S.Item { s.get() }\nfn f() -> u16 { take(One {}) + 1 }",
        "fn sum<const N: usize>(xs: [i32; N]) -> i32 { var s = 0\n for i in 0..N { s += xs[i] }\n s }\nfn f() -> i32 { sum([1, 2, 3]) }",
        "struct Grid<const W: usize, const H: usize> { cells: [[u8; W]; H] }
impl<const W: usize, const H: usize> Grid<W, H> { fn new() -> Grid<W, H> { Grid { cells: [[0; W]; H] } }\n fn at(self, x: usize, y: usize) -> u8 { self.cells[y][x] } }
fn f() -> u8 { let g: Grid<4, 3> = Grid.new()\n g.at(1, 2) }",
        "trait Zero { fn zero() -> Self }\nimpl Zero for i32 { fn zero() -> i32 { 0 } }\nimpl Zero for f64 { fn zero() -> f64 { 0.0 } }
fn make<T: Zero>() -> T { T.zero() }\nfn f() -> i32 { make() }\nfn g() -> f64 { Zero.zero() }\nfn h() -> i32 { make<i32>() }",
        "trait Show { fn show(self) -> usize }\nimpl<T: Show> Show for [T] { fn show(self) -> usize { var n = 0\n for x in self { n += x.show() }\n n } }
impl Show for u8 { fn show(self) -> usize { self as usize } }\nfn f() -> usize { [1u8, 2][..].show() }",
        "fn largest<T: Ord>(xs: [T]) -> Option<view T> { if xs.len == 0 { return None }\n var at = 0\n for i in 1..xs.len { if xs[i] > xs[at] { at = i } }\n Some(xs[at]) }",
        "type Table<T> = Vec<(str, T)>\nfn n(t: Table<i32>) -> usize { t.len }",
        "struct Money { cents: i64 }\nimpl Add<Money> for Money { fn add(self, other: Money) -> Money { Money { cents: self.cents + other.cents } } }
use std.traits.Add\nfn f() -> i64 { (Money { cents: 1 } + Money { cents: 2 }).cents }",
    ]);
}

#[test]
fn accepts_errors_and_services() {
    accept(&[
        "enum E { Bad { at: usize }\n Empty }
fn f(s: str) -> u8 fails E { if s.len == 0 { fail Empty }\n if s[0] == b'x' { fail Bad { at: 0 } }\n s[0] }
fn g(s: str) -> u8 fails E { f(s)? + 1 }\nfn h(s: str) -> u8 { f(s) else { 0 } }
fn i(s: str) -> u8 { f(s) catch { Bad { at } => at as u8, Empty => 1 } }\nfn j(s: str) -> bool { try f(s) is Ok(_) }",
        "enum A { X }\nenum B { Y }\nfn a() fails A { fail X }\nfn b() fails B { fail Y }
fn both() fails A, B { a()?\n b()? }\nfn all() -> i32 { both() catch { X => { return 1 }, Y => { return 2 } }\n 0 }",
        "enum Low { L }\nenum High { Wrapped(Low) }\nimpl From<Low> for High { fn from(move e: Low) -> High { Wrapped(e) } }\nuse std.traits.From
fn low() -> i32 fails Low { fail L }\nfn high() -> i32 fails High { low()? }",
        "service Log { fn line(text: str) }\nstruct Count { n: usize }
impl Log for Count { fn line(mut self, text: str) { self.n += text.len } }
fn work() needs Log { Log.line(\"a\") }\nfn run() { provide Log = Count { n: 0 }\n work() }",
        "service Store<T> { fn put(x: T) }\nstruct Keep { into: mut Vec<i32> }
impl Store<i32> for Keep { fn put(mut self, x: i32) needs Alloc { self.into.push(x) } }
fn fill() needs Store<i32> { Store.put(1) }
fn f() -> usize needs Alloc { var v: Vec<i32> = []\n { provide Store<i32> = Keep { into: mut v }\n fill() }\n v.len }",
        "fn first(a: Option<Option<i32>>) -> Option<i32> { let x = a?\n let y = x?\n Some(y + 1) }",
        "enum E { X }\nfn each<T>(xs: [T], f: fn(T)) { for x in xs { f(x) } }\nfn check(x: i32) fails E { if x == 0 { fail X } }
fn all(xs: [i32]) fails E { each(xs, |x| check(x)?)? }",
        "test \"asks\" { let v = \"12\".to_i32()?\n expect v == 12 }",
    ]);
}

#[test]
fn accepts_closures_and_iterators() {
    accept(&[
        "fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }\nfn f() -> i32 { let k = 2\n apply(|x| x * k, 3) + apply(double, 4) }\nfn double(x: i32) -> i32 { x * 2 }",
        "fn times(n: i32, f: fn(i32)) { for i in 0..n { f(i) } }\nfn f() -> i32 { var s = 0\n times(3) |i| { s += i }\n s }",
        "struct Button { action: move fn(i32) -> i32 }\nfn make(k: i32) -> Button needs Alloc { Button { action: move |x| x + k } }\nfn press(b: Button) -> i32 { (b.action)(1) }",
        "fn upto(n: i32) -> Iter<i32> { var i = 0\n while i < n { yield i\n i += 1 } }\nfn f() -> i32 { upto(4).filter(|x| x % 2 == 0).map(|x| x * x).sum() }",
        "fn f() -> bool { \"a,b\".split(',') is [a, b] && a == \"a\" && b != a }",
        "fn f() -> i64 { var it = (0..3).iter()\n var s = 0\n while it.next() is Some(x) { s += x }\n s }",
        "fn cat(a: Iter<i32>, b: Iter<i32>) -> Iter<i32> { for x in a { yield x }\n for x in b { yield x } }\nfn f() -> usize { cat([1].iter().map(|x| x), [2, 3].iter().map(|x| x + 1)).count() }",
        "fn words(s: str) -> Vec<str> needs Alloc { s.split(' ').filter(|w| w.len > 0).collect() }",
        "fn fold<A, B>(xs: [A], start: B, f: fn(move B, A) -> B) -> B { var acc = move start\n for x in xs { acc = f(move acc, x) }\n acc }\nfn f() -> i64 { fold([1, 2], 0, |a, b| a + b) }",
        "fn go(f: once fn() -> i32) -> i32 { f() }\nfn f() -> i32 { go(|| 1) }",
        "fn grow(mut xs: Vec<i32>) needs Alloc { for mut x in mut xs { x += 1 }\n xs.push(1) }",
    ]);
}

#[test]
fn a_function_may_hold_any_number_of_loops() {
    let loops = "    for r in 0..n { total += r }\n".repeat(80);
    accept(&[&format!("fn f(n: i64) -> i64 {{\n    var total = 0\n{loops}    total\n}}")]);
}

#[test]
fn a_result_that_only_names_a_type_does_not_copy_it() {
    let table = "struct Id<T> { index: u32 }
struct Row<T> { id: Id<T>, next: Option<Id<T>> }
struct Kept<T> { value: T }
struct Chain<T> { value: Option<Vec<T>>, id: Id<T> }
struct Table<T> { rows: Vec<T> }
impl<T> Table<T> {
    fn last(self) -> Id<T> { Id { index: self.rows.len as u32 } }
    fn row(self) -> Row<T> { Row { id: self.last, next: None } }
    fn first(self) -> Kept<T> { Kept { value: self.rows[0] } }
    fn chain(self) -> Chain<T> needs Alloc { Chain { value: Some([self.rows[0]]), id: self.last } }
}
";
    accept(&[&format!("{table}fn f(t: Table<String>) -> u32 {{ t.last.index + t.row.id.index }}")]);
    reject(&[
        (&format!("{table}fn f(t: Table<String>) {{ let _ = t.first }}"), &[("E0240", 12, "`String` does not implement `Copy`")]),
        (&format!("{table}fn f(t: Table<String>) needs Alloc {{ let _ = t.chain }}"), &[("E0240", 12, "`String` does not implement `Copy`")]),
    ]);
}

#[test]
fn variants_of_another_module_come_from_the_expected_type() {
    let kinds = "@derive(Eq)\npub enum Color { Red, Green, Blue }\npub struct Pair<T> { a: T, b: Option<T> }\npub fn same<T>(a: T, b: T) -> T { a }";
    let main = "use kinds.{Color, Pair, same}
fn a(k: u8) -> Option<Color> { Some(match k { 0 => Red, _ => return None }) }
fn b(k: u8) -> Option<Color> { Some(if k == 0 { Red } else { Green }) }
fn c(k: u8) -> Pair<Color> { Pair { a: if k == 0 { Red } else { Blue }, b: Some(match k { 1 => Red, _ => Green }) } }
fn d(k: u8) -> Result<Option<Color>, u8> { if k > 3 { return Err(k) }\n Ok(Some(if k == 0 { Red } else { Green })) }
fn e(k: u8) -> Color { same(Red, if k == 0 { Red } else { Green }) }
fn f(k: u8) -> usize needs Alloc { var v: Vec<Color> = []\n v.push(if k == 0 { Red } else { Green })\n v.push(match k { 0 => Blue, _ => Red })\n v.len }
fn g(k: u8) -> bool { a(k) == Some(if k == 0 { Red } else { Green }) }
fn main() {}";
    run(&[("main", main), ("kinds", kinds)], Options::default()).ok();
}

#[test]
fn accepts_contracts_and_laws() {
    accept(&[
        "fn get(xs: [i32], i: usize) -> i32 requires i < xs.len { xs[i] }
fn inc(mut n: i32) requires n < 100 ensures n == old(n) + 1 { n += 1 }",
        "fn find(xs: [i32], x: i32) -> Option<usize> ensures result is Some(i) implies xs[i] == x { var i = 0\n while i < xs.len invariant i <= xs.len decreases xs.len - i { if xs[i] == x { return Some(i) }\n i += 1 }\n None }",
        "ghost fn sorted(xs: [i32]) -> bool { forall i in 1..xs.len: xs[i - 1] <= xs[i] }\nfn first(xs: [i32]) -> i32 requires xs.len > 0 && sorted(xs) { assert xs[0] <= xs[xs.len - 1]\n xs[0] }",
        "fn add(a: i32, b: i32) -> i32 { a +% b }\nlaw assoc { any a: i32, b: i32, c: i32\n add(add(a, b), c) == add(a, add(b, c)) }\nlaw comm { any a: i32, b: i32\n add(a, b) == add(b, a) }",
        "const N: usize = 4\nconst T: [u32; N] = comptime squares()\ncomptime fn squares() -> [u32; N] { var t = [0u32; N]\n for i in 0..N { t[i] = (i * i) as u32 }\n t }\nfn f(i: usize) -> u32 { T[i] + comptime N as u32 }",
    ]);
}

#[test]
fn accepts_text_and_literals() {
    accept(&[
        "fn f(x: f64, n: i32) -> String needs Alloc { \"{x:.2} {n:>5} {n:x} {n:?}\" }",
        "fn f() needs Out { let n = 3\n Out.println(\"{n} {n + 1} {\"in\"}\") }",
        "fn f() -> u8 { let x = 200\n let y: u8 = x\n y }\nfn g(x: u64) -> u64 { x << 3 | 1 }",
        "fn f(b: u8) -> char { b as char }\nfn g(x: f64) -> i32 { x as i32 + 'a' as i32 }",
        "fn f() -> f32 { let x = 1.5\n let y = 2\n x * y }",
        "fn f(s: str) -> str { s[1..s.len - 1] }\nfn g(s: str) -> str { s[..2] }",
    ]);
}

#[test]
fn rejects_names() {
    reject(&[
        ("fn f() {}\nfn f() {}", &[("E0100", 2, "`f` is defined twice")]),
        ("fn f(a: i32, a: i32) {}", &[("E0100", 1, "declared twice")]),
        ("use std.nothing.X", &[("E0101", 1, "nothing")]),
        ("use std.vec.Vek", &[("E0101", 1, "did you mean `Vec`")]),
        ("fn f(x: Strin) {}", &[("E0110", 1, "did you mean `String`")]),
        ("fn moved_far(x: i32) {}\nfn f() { MovedFar.with(1) }", &[("E0110", 2, "did you mean `moved_far`")]),
        ("fn f() -> i32 { let count = 1\n coutn }", &[("E0111", 2, "did you mean `count`")]),
        ("struct P { width: i32 }\nfn f(p: P) -> i32 { p.widht }", &[("E0112", 2, "did you mean `width`")]),
        ("struct P { x: i32 }\nfn f(p: P) { p.go() }", &[("E0112", 2, "`P` has no")]),
        ("enum E { A }\nfn f() -> E { E.B }", &[("E0112", 2, "`E`")]),
        ("enum A { X }\nenum B { X }\nfn f() { let a = X }", &[("E0111", 3, "write `A.X` or `B.X`")]),
    ]);
}

#[test]
fn a_name_twice_is_found_among_any_number_of_names() {
    let kinds = [
        ("struct S {\n", "N: u32", ",", "}"),
        ("struct S<T> {\n", "N: Option<T>", ",", "}"),
        ("foreign struct S {\n", "N: u32", ",", "}"),
        ("foreign union S {\n", "N: u32", ",", "}"),
        ("foreign enum E: u32 {\n", "N", ",", "}"),
        ("@flags\nforeign enum E: u32 {\n", "N = 1", ",", "}"),
        ("enum E { Other, One {\n", "N: u32", ",", "} }"),
        ("enum E {\n", "N", ",", "}"),
        ("enum E {\n", "N(u32)", ",", "}"),
        ("trait T {\n", "fn N(self)", "", "}"),
        ("trait T {\n", "fn N(self) {}", "", "}"),
        ("trait T {\n", "const N: u32", "", "}"),
        ("trait T {\n", "type N", "", "}"),
        ("service S {\n", "fn N(a: u32) -> u32", "", "}"),
        ("struct S {}\nimpl S {\n", "fn N(self) {}", "", "}"),
        ("struct S {}\nimpl S {\n", "const N: u32 = 1", "", "}"),
        ("fn f(\n", "N: u32", ",", ") {}"),
        ("fn f(\n", "N: u32 = 1", ",", ") {}"),
        ("struct S {}\nimpl S { fn f(self,\n", "N: u32", ",", ") {} }"),
        ("trait T { fn f(self,\n", "N: u32", ",", ") }"),
        ("service S { fn f(\n", "N: u32", ",", ") }"),
        ("struct S<\n", "const N: usize", ",", "> {}"),
        ("fn f<\n", "const N: usize", ",", ">() {}"),
        ("trait T<\n", "N", ",", "> {}"),
        ("", "fn N() {}", "", ""),
        ("fn f() { let _ = |\n", "aN: u32", ",", "| 1 }"),
    ];
    let mut cases = vec![];
    for (before, item, between, after) in kinds {
        for many in [2, 31, 32, 33, 200] {
            for (first, second) in [(0, 1), (0, many - 1), (many / 2 - 1, many / 2), (many - 2, many - 1)] {
                let names = (0..many).map(|i| if i == second { first } else { i }).map(|i| item.replace('N', &format!("N{i}")));
                let text = format!("{before}{}{after}", names.collect::<Vec<_>>().join(&format!("{between}\n")));
                let above = before.matches('\n').count();
                cases.push((text, above + first + 1, above + second + 1));
            }
        }
    }
    let modules: Vec<(String, &str)> = cases.iter().enumerate().map(|(i, c)| (format!("case{i}"), &c.0[..])).collect();
    let mut all = vec![("main", "fn main() {}")];
    all.extend(modules.iter().map(|(n, t)| (&n[..], *t)));
    let c = run(&all, Options::default());
    let mut found: std::collections::BTreeMap<String, Vec<&Diag>> = Default::default();
    c.diags.iter().for_each(|d| found.entry(c.sm.loc(d.span.lo).unwrap().file.module.to_string()).or_default().push(d));
    let mut wrong = vec![];
    for (i, (text, first, second)) in cases.iter().enumerate() {
        let mine = found.remove(&format!("case{i}")).unwrap_or_default();
        let shown = mine.iter().map(|d| d.render(&c.sm, false)).collect::<String>();
        let is_told = matches!(mine[..], [d] if d.code == "E0100" && c.sm.loc(d.span.lo).unwrap().line as usize == *second);
        let shows_the_first = shown.lines().any(|l| l.trim_start().starts_with(&format!("{first} |")));
        if !is_told || !shows_the_first || !shown.contains(" twice") || !shown.contains("- first ") {
            wrong.push(format!("--- line {first} and {second} of\n{}\n+++ found\n{shown}", &text[..text.len().min(200)]));
        }
    }
    assert!(wrong.is_empty() && found.is_empty(), "{} of {} wrong\n{}", wrong.len(), cases.len(), wrong[..wrong.len().min(12)].join("\n"));
}

#[test]
fn rejects_types() {
    reject(&[
        ("fn f() -> i32 { \"a\" }", &[("E0200", 1, "expected `i32`, found `str`")]),
        ("fn f(x: i32) -> i64 { x }", &[("E0200", 1, "expected `i64`, found `i32`")]),
        ("fn f() { let x: u8 = 300 }", &[("E0222", 1, "300")]),
        ("fn f() -> i32 { if true { 1 } else { \"a\" } }", &[("E0200", 1, "`str`")]),
        ("fn f() -> Iter<u64> { loop { let x = 1 } }\nfn g() -> usize { f().count() }", &[("E0239", 1, "neither returns an iterator nor yields")]),
        ("fn f(n: u32) -> Iter<u32> { f(n + 1) }", &[("E0901", 1, "`f` would contain itself")]),
        ("fn f(n: u32) -> Iter<u32> { g(n).filter(|x| x > 1) }\nfn g(n: u32) -> Iter<u32> { f(n).map(|x| x + 1) }", &[("E0901", 1, "through `g`"), ("E0901", 2, "through `f`")]),
        ("fn f() -> Iter<u64> { panic(\"no\") }", &[("E0239", 1, "neither returns an iterator nor yields")]),
        ("fn f() { let v = [] }", &[("E0201", 1, "")]),
        ("struct P { x: i32\n y: i32 }\nfn f() -> P { P { x: 1 } }", &[("E0202", 3, "`y`")]),
        ("struct P { x: i32 }\nfn f() -> P { P { x: 1, z: 2 } }", &[("E0112", 2, "`z`")]),
        ("fn g(a: i32) {}\nfn f() { g() }", &[("E0203", 2, "takes 1 argument (a), found 0")]),
        ("fn g(a: i32) {}\nfn f() { g(1, 2) }", &[("E0203", 2, "")]),
        ("fn f() { let x = 1\n x() }", &[("E0204", 2, "not a function")]),
        ("fn f(a: bool) -> bool { a + a }", &[("E0207", 1, "`bool`")]),
        ("fn f() { f() = 2 }", &[("E0208", 1, "cannot be assigned")]),
        ("fn f() { var a = [0; 4]\n a[1..3] = [7, 8] }", &[("E0208", 2, "a slice cannot be assigned to")]),
        ("fn f(var_: i64) { var a = [0; 4]\n var b = 0\n (a[..2], b) = ([7, 8], var_) }", &[("E0208", 3, "a slice cannot be assigned to")]),
        ("fn f() { var a = [1, 2, 3, 4]\n swap(mut a[..2], mut a[2..]) }", &[("E0208", 2, "changes none of its elements"), ("E0208", 2, "changes none of its elements")]),
        ("struct P {}\nfn f(p: P) -> i32 { p as i32 }", &[("E0209", 2, "`P`")]),
        ("fn f(x: Vec) {}", &[("E0216", 1, "`Vec`")]),
        ("fn f(x: Vec<i32, i32>) {}", &[("E0216", 1, "`Vec`")]),
        ("fn f() { for x in 3 {} }", &[("E0245", 1, "")]),
        ("fn f() { break }", &[("E0244", 1, "")]),
        ("fn f(o: Option<i32>) { let Some(x) = o else { 1 } }", &[("E0243", 1, "must leave")]),
        ("fn f(o: Option<i32>) { let Some(x) = o }", &[("E0252", 1, "None")]),
        ("fn f(x: i32) -> i32 { x as str }", &[("E0209", 1, "str")]),
        ("fn f() { let a: [i32; 2] = [1, 2, 3] }", &[("E0200", 1, "")]),
        ("fn f() -> i32 { let s = \"\"\n s.len }", &[("E0200", 2, "expected `i32`, found `usize`")]),
    ]);
}

#[test]
fn rejects_ownership_modes() {
    reject(&[
        ("struct V { x: Vec<i32> }\nfn eat(move v: V) {}\nfn f(move v: V) { eat(v) }", &[("E0205", 3, "write `move v`")]),
        ("fn inc(mut n: i32) { n += 1 }\nfn f() { var n = 1\n inc(n) }", &[("E0205", 3, "write `mut n`")]),
        ("fn read(n: i32) {}\nfn f() { var n = 1\n read(mut n) }", &[("E0205", 3, "read-only")]),
        ("struct V { x: Vec<i32> }\nfn f(v: V) { var w = v }", &[("E0205", 2, "only borrowed")]),
        ("struct V { x: Vec<i32> }\nfn take(move v: V) {}\nfn f(v: V) { let w = v\n take(w) }", &[("E0205", 4, "only borrowed")]),
    ]);
}

#[test]
fn rejects_traits_and_impls() {
    reject(&[
        ("trait T { fn a(self) }\nstruct S {}\nimpl T for S {}", &[("E0236", 3, "`a`")]),
        ("trait T { const N: u32\n fn a(self) }\nstruct S {}\nimpl T for S { const N: u32 = 1\n fn a(self) {} }", &[]),
        ("trait T { fn a(self) }\nstruct S {}\nimpl T for S { const N: u32 = 1\n fn a(self) {} }", &[("E0225", 3, "declares no constants")]),
        ("trait T { const N: u32\n const M: u32 }\nstruct S {}\nimpl T for S { const N: u8 = 1 }", &[("E0236", 4, "`const M`"), ("E0238", 4, "declared as `u32`")]),
        ("service C { const N: u32 }", &[("E0225", 1, "only functions")]),
        ("service C { fn now(mut self) -> u64 }\nstruct F {}\nimpl C for F { fn now(mut self) -> u64 { 1 } }", &[("E0229", 1, "take no `self`")]),
        ("struct S {}\nfn f(a: Vec<S>, b: Vec<S>) -> bool { a == b }", &[("E0240", 2, "does not implement `Eq`")]),
        ("trait T { fn a(self) }\nstruct S {}\nimpl T for S { fn a(self) {}\n fn b(self) {} }", &[("E0237", 4, "`b`")]),
        ("trait T { fn a(self) }\nstruct S {}\nimpl T for S { fn a(self) {} }\nimpl T for S { fn a(self) {} }", &[("E0232", 4, "")]),
        ("trait T { fn a(self) }\nstruct S {}\nfn g<X: T>(x: X) {}\nfn f() { g(S {}) }", &[("E0240", 4, "`S` does not implement `T`")]),
        ("struct S {}\nfn f(a: S, b: S) -> bool { a == b }", &[("E0240", 2, "`Eq`")]),
        ("struct S {}\nfn f(a: S) needs Out { Out.print(\"{a}\") }", &[("E0240", 2, "`Display`")]),
        ("trait A { fn go(self) }\ntrait B { fn go(self) }\nstruct S {}\nimpl A for S { fn go(self) {} }\nimpl B for S { fn go(self) {} }\nfn f(s: S) { s.go() }", &[("E0241", 6, "`A` and `B`")]),
        ("fn f(x: Vec<i32>) -> [Vec<i32>; 2] { [x; 2] }", &[("E0242", 1, "")]),
        ("fn make<T: Default>() -> T { T.default() }\nfn f() -> [String; 2] { let a = [make(); 2]\n a }", &[("E0242", 2, "")]),
    ]);
}

#[test]
fn rejects_specifications_that_change_things() {
    let bump = "struct V { x: Vec<i64> }\nfn eat(move v: V) -> bool { true }\nfn bump(mut n: usize) -> bool { n += 1\n true }\n";
    let texts = [
        ("fn f(n: usize) { var n = n\n assert bump(mut n) }", "changes its argument"),
        ("fn f(n: usize) { var n = n\n assert { n = 2\n true } }", "assignment"),
        ("fn f(n: usize) { var n = n\n assume { n += 2\n true } }", "assignment"),
        ("fn f(n: usize) { assert { var m = n\n m += 1\n m > 0 } }", "assignment"),
        ("fn f(mut n: usize) requires bump(mut n) {}", "changes its argument"),
        ("fn f(mut n: usize) ensures bump(mut n) {}", "changes its argument"),
        ("fn f(n: usize) { var n = n\n while n > 9 invariant bump(mut n) { n -= 1 } }", "changes its argument"),
        ("fn f(n: usize) { var n = n\n while n > 9 decreases ({ n += 1\n n }) { n -= 1 } }", "assignment"),
        ("law l { any n: usize\n let m = { var k = n\n k += 1\n k }\n m > n }", "assignment"),
        ("ghost fn g(n: usize) -> usize { var m = n\n m += 1\n m }", "assignment"),
        ("law l { any n: usize\n n == n }\nfn f(n: usize) { var n = n\n assert n == n by l({ n = 3\n n }) }", "assignment"),
        ("fn f(move v: V) { assert eat(move v) }", "a `move`"),
        ("fn f(move v: V) { assert { let w = move v\n w.x.len == 0 } }", "a `move`"),
        ("fn f(move v: V) needs Alloc { assert (move || v.x.is_empty())() }", "takes ownership"),
        ("fn f(n: usize) { var n = n\n let c = || { n += 1\n n }\n assert c() == 1 }", "closure that changes"),
        ("fn f(n: usize) { var n = n\n assert (|| { n += 1\n n })() == 1 }", "assignment"),
        ("fn f(xs: [i64]) needs Alloc { var v = xs.to_vec()\n assert v.pop() is None }", "changes its argument"),
        ("fn f(xs: [i64]) needs Alloc { var v = xs.to_vec()\n assert { for mut x in mut v {}\n true } }", "`mut` borrow"),
        ("fn f() -> i64 { assert { return 5 }\n 1 }", "`return`"),
        ("fn f(o: Option<i64>) -> Option<i64> { assert o? == 5\n o }", "`?`"),
        ("fn f() { loop { assert { break } } }", "`break`"),
        ("fn f() { assert { defer {}\n true } }", "`defer`"),
    ];
    for (text, words) in texts {
        let c = run(&[("main", &format!("{bump}{text}"))], Options::default());
        let found = render(&c.diags, &c.sm);
        assert!(c.diags.iter().filter(|d| d.is_error()).count() == 1 && found.contains("E0305") && found.contains(words), "{text}\n{found}");
    }
    accept(&[
        "ghost fn g(n: u32) -> u32 { if n == 0 { return 1 }\n n }\nfn f(n: u32) requires g(n) > 0 { assert g(n) > 0 }",
        "fn f(xs: [i64]) { assert xs.iter().map(|x| { if x > 3 { return 1 }\n 2 }).count() == xs.len }",
        "fn f(xs: [i64]) { assert { for x in xs { if x == 0 { break } }\n true } }",
    ]);
}

#[test]
fn rejects_what_only_fails_later() {
    reject(&[
        ("trait Conv<R> { fn conv(self) -> R }\nstruct A {}\nimpl Conv<u8> for A { fn conv(self) -> u8 { 1 } }\nimpl Conv<u16> for A { fn conv(self) -> u16 { 2 } }\nfn f(a: A) -> u32 { a.conv() }", &[("E0240", 5, "`Conv<u32>`")]),
        ("trait Named { fn name() -> str }\nfn show<T: Named>() -> T? { T.name()\n None }\nfn f() { show() }", &[("E0240", 4, "`Named`")]),
        ("struct A { x: i64 }\nfn less<T: Ord>(a: T, b: T) -> bool { a < b }\nfn f() { let g = less\n g(A { x: 1 }, A { x: 2 }) }", &[("E0240", 3, "`Ord`")]),
        ("ghost fn g(x: i64) -> bool { x > 1 }\nfn f() -> bool { let h = g\n h(3) }", &[("E0305", 2, "ghost")]),
        ("fn f() { let x: i64 = comptime { return 5 } }", &[("E0305", 1, "`return`")]),
        ("const X: i64 = { if true { return 5 }\n 6 }", &[("E0305", 1, "`return`")]),
        ("const Y: i64? = { let y: i64? = None\n Some(y? + 1) }", &[("E0304", 2, "")]),
        ("fn f() -> i64? { comptime { let y: i64? = None\n Some(y? + 1) } }", &[("E0304", 2, "")]),
        ("trait Bar { fn bar(self) -> i64 }\ntrait Baz { fn baz(self) -> i64 }\nstruct Foo {}\nimpl<T: Bar> Baz for T { fn baz(self) -> i64 { self.bar() } }\nfn need<T: Baz>(t: T) -> i64 { t.baz() }\nfn first(f: Foo) -> i64 where Foo: Bar { need(f) }\nfn second(f: Foo) -> i64 { need(f) }", &[("E0240", 7, "`Baz`")]),
    ]);
}

#[test]
fn rejects_impls_that_do_not_fit() {
    reject(&[
        ("trait T { fn at(self, xs: [i64], i: usize) -> i64 }\nstruct S {}\nimpl T for S { fn at(self, xs: [i64], i: usize) -> i64\n requires i < xs.len\n { xs[i] } }", &[("E0701", 4, "asks for more")]),
        ("service L { fn at(xs: [i64], i: usize) -> i64 }\nstruct S {}\nimpl L for S { fn at(self, xs: [i64], i: usize) -> i64\n requires i < xs.len\n { xs[i] } }", &[("E0701", 4, "asks for more")]),
        ("trait T { fn at(self, x: i64) -> bool }\nstruct S {}\nimpl T for S { ghost fn at(self, x: i64) -> bool { x > 1 } }", &[("E0238", 3, "ghost")]),
        ("trait T { fn run<A>(self, x: A) -> i64 }\nstruct S {}\nimpl T for S { fn run(self, x: fn() -> i64) -> i64 { x() } }", &[("E0238", 3, "generic parameters")]),
        ("trait T { fn run<A>(self) -> i64 }\nstruct S {}\nimpl T for S { fn run<const N: usize>(self) -> i64 { N as i64 } }", &[("E0238", 3, "generic parameters")]),
        ("trait C<R> { fn conv(self) -> R }\ntrait T { fn run<A: C<u8>>(self, x: A) -> i64 }\nstruct S {}\nimpl T for S { fn run<A: C<str>>(self, x: A) -> i64 { x.conv().len as i64 } }", &[("E0238", 4, "requires")]),
        ("trait T { fn put(self, a: i64, b: i64) }\nstruct S {}\nimpl T for S { fn put(self, b: i64, a: i64) {} }", &[("E0238", 3, "another parameter")]),
        ("trait T { fn put(self, a: i64, b: i64 = 7) }\nstruct S {}\nimpl T for S { fn put(self, a: i64, b: i64 = 8) {} }", &[("E0238", 3, "default")]),
        ("trait T { type X }\nstruct S {}\nimpl T for S { type X = u8\n type X = i64 }", &[("E0100", 4, "twice")]),
        ("trait K { fn kind(self) -> i64 }\nimpl<T> K for (view T, T) { fn kind(self) -> i64 { 1 } }\nimpl K for (u32, u32) { fn kind(self) -> i64 { 2 } }", &[("E0232", 3, "")]),
        ("trait H { type T }\ntrait C<R> { fn conv(self) -> i64 }\nimpl<Q: H> C<Q.T> for Q { fn conv(self) -> i64 { 1 } }\nimpl<Q: H> C<u8> for Q { fn conv(self) -> i64 { 2 } }", &[("E0232", 4, "")]),
        ("trait A { type Out }\ntrait B { type Out }\nstruct S {}\nimpl A for S { type Out = u8 }\nimpl B for S { type Out = u16 }\nimpl S { fn f(self) -> Self.Out { 1 } }", &[("E0241", 6, "`Out`")]),
    ]);
    accept(&[
        "trait T { fn at(self, xs: [i64], i: usize) -> i64\n requires i < xs.len }\nstruct S {}\nimpl T for S { fn at(self, xs: [i64], i: usize) -> i64\n requires i < xs.len\n { xs[i] } }",
        "trait C<R> { fn conv(self) -> i64 }\nstruct S {}\nimpl C<view String> for S { fn conv(self) -> i64 { 1 } }\nimpl C<u8> for S { fn conv(self) -> i64 { 2 } }",
    ]);
}

#[test]
fn rejects_wrong_ranges_and_ambiguous_cases() {
    reject(&[
        ("fn f(xs: [i64]) -> [i64] { let r: Range<i32> = 1..3\n xs[r] }", &[("E0200", 2, "`usize`")]),
        ("fn f(xs: [i64]) -> [i64] { let r = 'a'..'b'\n xs[r] }", &[("E0200", 2, "`usize`")]),
        ("fn f(xs: [i64]) -> [i64] { let r = 1..3\n let n: i64 = r.start\n xs[r] }", &[("E0200", 3, "`usize`")]),
        ("const N: u8 = 200\nfn f() -> usize { [0; N + 100].len }", &[("E0200", 2, "u8")]),
        ("enum A { No\n X }\nenum B { No\n Y }\nfn g() fails A, B {}\nfn f() { g() catch { No => {}, _ => {} } }", &[("E0248", 6, "`A.No` or `B.No`")]),
        ("enum A { No\n X }\nenum B { No\n Y }\nfn f() fails A, B { fail No }", &[("E0248", 5, "`A.No` or `B.No`")]),
    ]);
    accept(&["fn f(xs: [i64]) -> [i64] { let r = 1..3\n xs[r] }"]);
    accept(&["enum A { No\n X }\nenum B { Y }\nfn on(g: fn() fails A, B) fails A, B { g()? }\nfn f(b: bool) fails A, B { on(|| { if b { fail Y }\n fail No })? }"]);
}

#[test]
fn rejects_changes_that_reach_only_a_view() {
    reject(&[
        ("fn cut(mut s: str) { s = s[1..] }\nfn f(mut g: String) { cut(mut g) }", &[("E0208", 2, "only viewed as `str`")]),
        ("struct P { name: String }\nfn turn(mut p: view P) {}\nfn f(mut p: P) { turn(mut p) }", &[("E0208", 3, "only viewed as `view P`")]),
        ("fn f(mut g: String) { let cut = |mut s: str| { s = s[1..] }\n cut(mut g) }", &[("E0208", 2, "only viewed as `str`")]),
        ("struct P { name: String }\nfn f(mut a: P, b: P) { let turn = |mut p: view P| { p = b }\n turn(mut a) }", &[("E0208", 3, "only viewed as `view P`")]),
        ("trait Cut { fn cut(mut self) }\nimpl Cut for str { fn cut(mut self) { self = self[1..] } }\nfn f(mut g: String) { g.cut() }", &[("E0208", 3, "only viewed as `str`")]),
        ("trait Cut { fn cut(self, mut s: str) }\nfn f<C: Cut>(c: C, mut g: String) { c.cut(mut g) }", &[("E0208", 2, "only viewed as `str`")]),
        ("service Cut { fn cut() }\nstruct Short { s: mut str }\nimpl Cut for Short { fn cut(mut self) { self.s = self.s[1..] } }\nfn f(mut g: String) { provide Cut = Short { s: mut g }\n Cut.cut() }", &[("E0208", 4, "only viewed as `str`")]),
        ("fn on(mut s: view String) {}\nfn f(mut t: str) { on(mut t) }", &[("E0208", 2, "only viewed as `view String`")]),
    ]);
    accept(&["fn zero(mut xs: [i64]) { xs[0] = 0 }\nfn cut(mut s: str) { s = s[1..] }\nstruct P { name: String }\nstruct R { p: view P }\nstruct C { x: i64 }\nfn flip(mut c: view C) { c = C { x: 2 } }\nfn turn(mut p: view P) {}\nfn f(mut v: Vec<i64>, mut a: [i64; 3], mut s: str, mut r: R, mut c: C) { zero(mut v)\n flip(mut c)\n zero(mut a)\n zero(mut v[1..])\n cut(mut s)\n turn(mut r.p) }"]);
}

#[test]
fn rejects_hidden_members_however_they_are_named() {
    reject(&[
        ("pub struct Open { x: i64 }\nimpl Open { const SECRET: i64 = 5\n fn hush() -> i64 { 6 }\n fn quiet(self) -> i64 { self.x }\n fn iter(self) -> Iter<i64> { yield self.x } }", &[]),
        ("use case0.Open\nfn f(o: Open) { for x in o {} }", &[("E0103", 2, "private to module")]),
        ("use case0.Open\nfn f() -> i64 { Open.SECRET }", &[("E0103", 2, "private to module")]),
        ("use case0.Open\nfn f() -> i64 { Open.hush }", &[("E0103", 2, "private to module")]),
        ("use case0.Open\nfn f(o: Open) -> i64 { o.quiet }", &[("E0103", 2, "private to module")]),
        ("use case0.Open\nfn on(o: Open, g: fn(Open) -> i64) -> i64 { g(o) }\nfn f(o: Open) -> i64 { on(o, Open.quiet) }", &[("E0103", 3, "private to module")]),
        ("fn f(mut v: Vec<str>) -> usize { v.spare_slice.len }", &[("E0103", 1, "works on raw memory")]),
        ("fn on(mut v: Vec<str>, g: fn(mut Vec<str>, usize)) { g(mut v, 3) }\nfn f(mut v: Vec<str>) { on(mut v, Vec.set_len) }", &[("E0103", 2, "works on raw memory")]),
    ]);
}

#[test]
fn rejects_what_main_cannot_be() {
    for (text, words) in [("fn main(args: [str]) requires args.len > 5 {}", "keeps no `requires`"), ("ghost fn main() {}", "ghost"), ("comptime fn main() {}", "compile-time")] {
        let c = run(&[("main", text)], Options::default());
        let found = render(&c.diags, &c.sm);
        assert!(found.contains("E0260") && found.contains(words), "{text}\n{found}");
    }
}

#[test]
fn rejects_missing_cases() {
    reject(&[
        ("enum E { A\n B\n C }\nfn f(e: E) -> i32 { match e { A => 1 } }", &[("E0250", 4, "`B`")]),
        ("fn f(o: Option<bool>) -> i32 { match o { Some(true) => 1, None => 2 } }", &[("E0250", 1, "`Some(false)`")]),
        ("fn f(x: u8) -> i32 { match x { 0..=9 => 1, 11.. => 2 } }", &[("E0250", 1, "`10`")]),
        ("fn f(x: [i32]) -> i32 { match x { [] => 1, [a] => a } }", &[("E0250", 1, "[_, _, ..]")]),
        ("fn f(o: Option<i32>) -> i32 { match o { _ => 1, None => 2 } }", &[("W0250", 1, "")]),
        ("fn f(o: (bool, bool)) -> i32 { match o { (true, _) => 1, (_, true) => 2 } }", &[("E0250", 1, "`(false, false)`")]),
        ("fn f(o: Option<mut Option<i32>>) -> i32 { match o { Some(Some(_)) => 1, None => 2 } }", &[("E0250", 1, "`Some(None)`")]),
        ("fn f(o: Option<mut Option<i32>>) -> i32 { match o { Some(Some(1)) => 1, Some(None) => 3, None => 2 } }", &[("E0250", 1, "`Some(Some(")]),
        ("fn f(o: (mut Option<bool>, bool)) -> i32 { match o { (Some(true), _) => 1, (None, _) => 2 } }", &[("E0250", 1, "`(Some(false), _)`")]),
    ]);
}

#[test]
fn rejects_effects() {
    reject(&[
        ("fn f() { Out.print(\"a\") }", &[("E0300", 1, "`Out`")]),
        ("fn g(f: fn() needs Out) needs Out { f() }\nfn f() needs Out { g(|| Out.print(\"a\")) }", &[("E0300", 1, "does not list services")]),
        ("enum E { X }\nfn g() fails E { fail X }\nfn f() { g()? }", &[("E0301", 3, "`E`")]),
        ("enum E { X }\nfn g() fails E { fail X }\nfn f() { g() }", &[("E0303", 3, "`E`")]),
        ("enum E { X }\nfn g() -> i32 fails E { fail X }\nfn f() fails E { defer g()? }", &[("E0302", 3, "")]),
        ("fn f(o: Option<i32>) -> i32 { o? }", &[("E0304", 1, "")]),
        ("ghost fn g() -> bool { true }\nfn f() -> bool { g() }", &[("E0305", 2, "ghost")]),
        ("comptime fn g() -> i32 { 1 }\nfn f() -> i32 { g() }", &[("E0305", 2, "only runs at compile time")]),
        ("fn f(x: i32) -> i32 { comptime x + 1 }", &[("E0305", 1, "only known when the program runs")]),
        ("struct S {}\nfn f() { provide Out = S {} }", &[("E0306", 2, "")]),
    ]);
}

#[test]
fn prints_thir() {
    let c = run(
        &[(
            "main",
            "struct P { x: i32\n y: i32 = 2 }\nenum E { Bad }\nfn sum<T: Copy>(xs: [T], f: fn(T) -> i32) -> i32 { var s = 0\n for x in xs { s += f(x) }\n s }\nfn get(p: P) -> i32 fails E { if p.x == 0 { fail Bad }\n p.x }\nfn main() needs Out { let p = P { x: 1 }\n let n = get(p) else { 7 }\n let k = sum([1, 2, 3], |v| v * n)\n Out.println(\"{k:>4}\") }",
        )],
        Options::default(),
    )
    .ok();
    let want = std::fs::read_to_string(format!("{ROOT}/crates/sema/testdata/printed.thir")).unwrap_or_default();
    let have = c.thir();
    if std::env::var_os("DREAM_BLESS").is_some() {
        std::fs::create_dir_all(format!("{ROOT}/crates/sema/testdata")).unwrap();
        std::fs::write(format!("{ROOT}/crates/sema/testdata/printed.thir"), &have).unwrap();
        return;
    }
    assert!(have == want, "{have}");
}

mod matches {
    use super::*;

    #[derive(Clone)]
    enum Kind {
        Bool,
        Byte,
        Enum(&'static str, Vec<(&'static str, Vec<Kind>)>),
        Tuple(Vec<Kind>),
        List(Box<Kind>),
    }
    #[derive(Clone)]
    enum Value {
        Number(u32),
        Parts(usize, Vec<Value>),
    }
    enum Pattern {
        Any,
        Between(u32, u32),
        Parts(usize, Vec<Pattern>),
        Ends(Vec<Pattern>, bool, Vec<Pattern>),
        Or(Vec<Pattern>),
    }
    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) as usize % n
        }
        fn pattern(&mut self, k: &Kind, depth: u32) -> Pattern {
            if self.below(10) < 3 {
                return Pattern::Any;
            }
            if depth > 0 && self.below(8) == 0 {
                return Pattern::Or((0..2 + self.below(2)).map(|_| self.pattern(k, depth - 1)).collect());
            }
            let all = |r: &mut Random, ks: &[Kind]| ks.iter().map(|k| r.pattern(k, depth.saturating_sub(1))).collect::<Vec<_>>();
            match k {
                Kind::Bool => {
                    let b = self.below(2) as u32;
                    Pattern::Between(b, b)
                }
                Kind::Byte => {
                    let a = self.below(8) as u32;
                    match self.below(4) {
                        0 => Pattern::Between(a, 255),
                        1 => Pattern::Between(0, a),
                        2 => Pattern::Between(a, a + self.below(3) as u32),
                        _ => Pattern::Between(a, a),
                    }
                }
                Kind::Enum(_, variants) => {
                    let i = self.below(variants.len());
                    Pattern::Parts(i, all(self, &variants[i].1))
                }
                Kind::Tuple(ks) => Pattern::Parts(0, all(self, ks)),
                Kind::List(k) => {
                    let mut some = |n: usize| (0..self.below(n)).map(|_| self.pattern(k, 0)).collect::<Vec<_>>();
                    let (before, after) = (some(3), some(2));
                    if self.below(2) == 0 { Pattern::Ends(before, true, after) } else { Pattern::Ends(before, false, vec![]) }
                }
            }
        }
    }

    fn values(k: &Kind) -> Vec<Value> {
        fn product(ks: &[Kind]) -> Vec<Vec<Value>> {
            ks.iter().fold(vec![vec![]], |rows, k| {
                let vs = values(k);
                rows.iter().flat_map(|r| vs.iter().map(move |v| [&r[..], &[v.clone()]].concat())).collect()
            })
        }
        match k {
            Kind::Bool => (0..2).map(Value::Number).collect(),
            Kind::Byte => (0..=10).chain([255]).map(Value::Number).collect(),
            Kind::Enum(_, variants) => variants.iter().enumerate().flat_map(|(i, v)| product(&v.1).into_iter().map(move |f| Value::Parts(i, f))).collect(),
            Kind::Tuple(ks) => product(ks).into_iter().map(|f| Value::Parts(0, f)).collect(),
            Kind::List(k) => (0..=4).flat_map(|n| product(&vec![(**k).clone(); n]).into_iter().map(|f| Value::Parts(0, f))).collect(),
        }
    }
    fn fits(p: &Pattern, v: &Value) -> bool {
        match (p, v) {
            (Pattern::Any, _) => true,
            (Pattern::Or(ps), _) => ps.iter().any(|p| fits(p, v)),
            (Pattern::Between(a, b), Value::Number(n)) => a <= n && n <= b,
            (Pattern::Parts(i, ps), Value::Parts(j, vs)) => i == j && ps.iter().zip(vs).all(|(p, v)| fits(p, v)),
            (Pattern::Ends(before, open, after), Value::Parts(_, vs)) => {
                let n = before.len() + after.len();
                (vs.len() == n || *open && vs.len() > n) && before.iter().zip(vs).all(|(p, v)| fits(p, v)) && after.iter().rev().zip(vs.iter().rev()).all(|(p, v)| fits(p, v))
            }
            _ => false,
        }
    }
    fn kind_text(k: &Kind) -> String {
        match k {
            Kind::Bool => "bool".into(),
            Kind::Byte => "u8".into(),
            Kind::Enum(name, _) => name.to_string(),
            Kind::Tuple(ks) => format!("({})", ks.iter().map(kind_text).collect::<Vec<_>>().join(", ")),
            Kind::List(k) => format!("[{}]", kind_text(k)),
        }
    }
    fn text(p: &Pattern, k: &Kind) -> String {
        let all = |ps: &[Pattern], ks: &[Kind]| ps.iter().zip(ks).map(|(p, k)| text(p, k)).collect::<Vec<_>>().join(", ");
        match (p, k) {
            (Pattern::Any, _) => "_".into(),
            (Pattern::Or(ps), _) => format!("({})", ps.iter().map(|p| text(p, k)).collect::<Vec<_>>().join(" | ")),
            (Pattern::Between(a, _), Kind::Bool) => (*a == 1).to_string(),
            (Pattern::Between(a, b), _) if a == b => a.to_string(),
            (Pattern::Between(a, 255), _) => format!("{a}.."),
            (Pattern::Between(a, b), _) => format!("{a}..={b}"),
            (Pattern::Parts(i, ps), Kind::Enum(_, variants)) => match &variants[*i] {
                (name, ks) if ks.is_empty() => name.to_string(),
                (name, ks) => format!("{name}({})", all(ps, ks)),
            },
            (Pattern::Parts(_, ps), Kind::Tuple(ks)) => format!("({})", all(ps, ks)),
            (Pattern::Ends(before, open, after), Kind::List(k)) => {
                let one = |p: &Pattern| text(p, k);
                format!("[{}]", before.iter().map(one).chain(open.then(|| "..".into())).chain(after.iter().map(one)).collect::<Vec<_>>().join(", "))
            }
            _ => unreachable!(),
        }
    }

    #[test]
    fn agree_with_trying_every_value() {
        let leaf = Kind::Enum("Leaf", vec![("A", vec![]), ("B", vec![Kind::Bool]), ("C", vec![Kind::Bool, Kind::Bool])]);
        let node = Kind::Enum("Node", vec![("Empty", vec![]), ("One", vec![leaf.clone()]), ("Two", vec![Kind::Byte, Kind::Bool])]);
        let kinds = [Kind::Byte, node.clone(), Kind::Tuple(vec![Kind::Bool, leaf.clone(), Kind::Byte]), Kind::Tuple(vec![node.clone(), leaf.clone()]), Kind::List(Box::new(Kind::Bool)), Kind::Tuple(vec![Kind::List(Box::new(Kind::Bool)), Kind::Bool])];
        let mut r = Random(0x9e37_79b9_7f4a_7c15);
        let mut source = "enum Leaf { A, B(bool), C(bool, bool) }\nenum Node { Empty, One(Leaf), Two(u8, bool) }\nfn perhaps() -> bool { true }\nfn main() {}\n".to_string();
        let mut line = 5;
        let mut expected: Vec<(&str, u32)> = vec![];
        for i in 0..600 {
            let k = &kinds[i % kinds.len()];
            let all = values(k);
            let mut open = vec![true; all.len()];
            source += &format!("fn f{i}(x: {}) -> u32 {{ match x {{\n", kind_text(k));
            let head = line;
            let mut dead = vec![];
            for _ in 0..1 + r.below(7) {
                line += 1;
                let p = r.pattern(k, 2);
                let guarded = r.below(6) == 0;
                source += &format!("{}{} => 1\n", text(&p, k), if guarded { " if perhaps()" } else { "" });
                let mut reached = false;
                for (v, open) in all.iter().zip(&mut open) {
                    if *open && fits(&p, v) {
                        reached = true;
                        *open = guarded;
                    }
                }
                if !reached {
                    dead.push(("W0250", line));
                }
            }
            if open.contains(&true) {
                expected.push(("E0250", head));
            }
            expected.append(&mut dead);
            source += "} }\n";
            line += 2;
        }
        let c = run(&[("main", &source)], Options::default());
        let mut got: Vec<(&str, u32)> = c.diags.iter().map(|d| (d.code, c.sm.loc(d.span.lo).unwrap().line)).collect();
        got.sort_by_key(|g| g.1);
        expected.sort_by_key(|e| e.1);
        let lines: Vec<&str> = source.lines().collect();
        let differing: Vec<String> = got.iter().filter(|g| !expected.contains(g)).map(|g| format!("unexpected {g:?}: {}", lines[g.1 as usize - 1])).chain(expected.iter().filter(|e| !got.contains(e)).map(|e| format!("missing {e:?}: {}", lines[e.1 as usize - 1]))).collect();
        assert!(differing.is_empty(), "{}", differing.join("\n"));
        assert!(expected.len() > 200 && expected.iter().filter(|e| e.0 == "E0250").count() < 550);
    }
}

#[test]
fn large_matches_are_checked() {
    let n = 600;
    let list = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let source = format!(
        "enum E {{ {} }}\nfn pair(a: E, b: E) -> u32 {{ match (a, b) {{\n{}_ => 1 }} }}\nfn one(a: E) -> u32 {{ match a {{\n{} }} }}\nfn number(x: u32) -> u32 {{ match x {{\n{}_ => 1 }} }}\nfn main() {{}}",
        list(&|i| format!("V{i}, ")),
        list(&|i| format!("(V{i}, V{i}) => {i}\n")),
        list(&|i| if i == 77 { String::new() } else { format!("V{i} => {i}\n") }),
        list(&|i| format!("{i} => {i}\n")),
    );
    let c = run(&[("main", &source)], Options::default());
    assert_eq!(c.diags.iter().map(|d| (d.code, d.msg.contains("`V77`"))).collect::<Vec<_>>(), [("E0250", true)]);
}
