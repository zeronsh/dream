use crate::{Formatted, apply, format, format_range, format_with};
use dream_ast::{Token, TokenKind};
use dream_base::par::par_map;
use dream_base::{FileId, SourceMap};
use std::path::{Path, PathBuf};

const NARROW: usize = 60;

fn within(text: &str, limit: usize) -> Formatted {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    format_with(id, sources.file(id), limit, &[]).unwrap_or_else(|d| panic!("{} at {:?}\n{text}", d.msg, d.span))
}
fn formatted(text: &str) -> String {
    within(text, crate::LIMIT).text
}
fn tokens(text: &str) -> (Vec<Token>, bool) {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let (ast, problems) = dream_parse::parse_file(id, sources.file(id));
    (ast.tokens.to_vec(), problems.is_empty())
}
fn first_difference(a: &str, b: &str) -> String {
    let line = a.lines().zip(b.lines()).position(|(a, b)| a != b).unwrap_or(a.lines().count().min(b.lines().count()));
    let show = |s: &str| s.lines().nth(line).unwrap_or("nothing").to_owned();
    format!("line {}: `{}` and `{}`", line + 1, show(a), show(b))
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
fn dream_files() -> Vec<(PathBuf, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let mut found = vec![];
    let mut pending: Vec<PathBuf> = ["std", "examples", "tests", "bench", "crates"].iter().map(|d| root.join(d)).collect();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "dream") {
                found.push(path);
            }
        }
    }
    found.sort();
    assert!(found.len() > 500);
    found.into_iter().map(|p| (p.clone(), std::fs::read_to_string(p).unwrap())).collect()
}
fn check_files(check: impl Fn(usize, &str) -> Option<String> + Sync) {
    let files = dream_files();
    let wrong: Vec<String> = par_map(files.len(), 1, |i| check(i, &files[i].1).map(|w| format!("{}: {w}", files[i].0.display()))).into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{} files\n{}", wrong.len(), wrong[..wrong.len().min(12)].join("\n"));
}

#[test]
fn layouts() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("testdata");
    let bless = std::env::var_os("DREAM_BLESS").is_some();
    let mut wrong = vec![];
    let mut count = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        let text = std::fs::read_to_string(&path).unwrap();
        let (given, wanted) = text.split_once("----\n").unwrap();
        let got = within(given, NARROW).text;
        assert!(within(&got, NARROW).text == got, "{} changes again: {}", path.display(), first_difference(&got, &within(&got, NARROW).text));
        if bless {
            std::fs::write(&path, format!("{given}----\n{got}")).unwrap();
        } else if got != wanted {
            wrong.push(format!("{}\n--- got\n{got}--- wanted\n{wanted}", path.display()));
        }
        count += 1;
    }
    assert!(count > 15 && wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn spacing() {
    becomes("fn f( a:i32,b :[ u8 ],c:Vec< T >  )->i32{a+b*- 1}\n", "fn f(a: i32, b: [u8], c: Vec<T>) -> i32 { a + b * -1 }\n");
    becomes("fn f() { g(||1, | |  2, |\n| 3) }", "fn f() { g(|| 1, | | 2, | | 3) }\n");
    becomes("fn f() { g(1,limit:3 ,mut x) |a,b|{ a<b } }", "fn f() { g(1, limit: 3, mut x) |a, b| { a < b } }\n");
    becomes("fn f() { [1,2].map( |  x:i32 | x*2 ).each(||{ }) }", "fn f() { [1, 2].map(|x: i32| x * 2).each(|| {}) }\n");
    becomes("fn f(x : view  [u8],g:fn( i32 )->u8,h : u8 ?) { }", "fn f(x: view [u8], g: fn(i32) -> u8, h: u8?) {}\n");
    becomes("fn a() {}   \r\nfn b() {}\t\r\n", "fn a() {}\nfn b() {}\n");
    becomes("fn f() { g(1\n.5, 1 .0.1, x.1 .5) }\n", "fn f() { g(1 .5, 1 .0.1, x.1.5) }\n");
    becomes("fn f() {\n    let x = (a\n -b, 7.5\n -2.0)\n    a\n    -b\n}\n", "fn f() {\n    let x = (a - b, 7.5 - 2.0)\n    a\n    -b\n}\n");
    becomes("fn f() { g(|\n| 1, move | | 2) }\n", "fn f() { g(| | 1, move | | 2) }\n");
    stays("fn f() { type(1) + macro(2) }\n");
    becomes("type R=static  fn( i32,mut  A )->u8 fails E\nfn f() { become   a . g( 1,mut  x) }\n", "type R = static fn(i32, mut A) -> u8 fails E\nfn f() { become a.g(1, mut x) }\n");
    becomes("fn f() { [ one< A,0 >,two<A , B>] }\nfn g() { h(a<b,c> (d)) }\nfn i() {\nlet x=one<A >\nx }\n", "fn f() { [one<A, 0>, two<A, B>] }\nfn g() { h(a<b, c>(d)) }\n\nfn i() {\n    let x = one<A>\n    x\n}\n");
    becomes("fn f() { if become==1 { become( 2 ) } }\n", "fn f() { if become == 1 { become(2) } }\n");
    stays("fn f() { g(- |x| x, - || 1, !|x| x, -y) }\n");
    stays("");
    becomes("\n\n", "");
    stays("// only\n");
}

#[test]
fn a_value_stands_apart_from_the_brackets_that_end_its_type() {
    becomes("struct A {\n    a: Vec<u8>=[]\n    b: Vec<Vec<u8>>=-1\n    c: Vec<Vec<Vec<u8>>>= []\n}\n", "struct A {\n    a: Vec<u8>= []\n    b: Vec<Vec<u8>>= -1\n    c: Vec<Vec<Vec<u8>>>= []\n}\n");
    stays("fn f(a: Vec<u8>= [], b: Vec<Vec<u8>>= []) {\n    let xs = Vec<Vec<u8>>.new()\n    let y: Vec<Vec<u8>> = [[1]]\n}\n");
}

#[test]
fn a_signature_without_a_body_keeps_the_braces_of_its_patterns() {
    becomes("{{}}fn t(p:p)->u requires p is J{o,..}implies o", "{{}}\n\nfn t(p: p) -> u\n    requires p is J { o, .. } implies o\n");
    stays("trait T {\n    fn f(p: Op)\n        requires p is Jump { to } implies to > 0\n}\n");
}

#[test]
fn the_mark_of_a_trusted_module_stands_alone() {
    becomes("  @trusted\nuse a.b\nfn c() {}\n", "@trusted\n\nuse a.b\n\nfn c() {}\n");
    becomes("@trusted\n// c\nfn c() {}", "@trusted\n\n// c\nfn c() {}\n");
    becomes("\n  @trusted\n\n\n", "@trusted\n");
}

#[test]
fn text_is_never_touched() {
    stays("fn a() { f(r\"a  b\", b\"x\\n\", '\\'') }\n");
    becomes("fn a() {\nlet s = \"one\n  two {x}\n three\"\nb\n}\n", "fn a() {\n    let s = \"one\n  two {x}\n three\"\n    b\n}\n");
    becomes("fn a() { f(\"  {x  :>4}  {g( a,b )}  \") }\n", "fn a() { f(\"  {x:>4}  {g(a, b)}  \") }\n");
}

#[test]
fn what_is_broken_stays_as_it_is() {
    let text = "fn  a( ){ }\nfn  b( {\nfn  c( ){ }\n";
    let done = within(text, NARROW);
    assert_eq!(done.text, "fn a() {}\nfn  b( {\nfn  c( ){ }\n");
    assert_eq!(done.problems[0].code, "E0001");
    let unclosed = "fn  a( ){ }\nfn  b( ){ \"abc\n";
    assert!(within(unclosed, NARROW).text.ends_with("fn  b( ){ \"abc\n"));
    becomes("struct File sql!{{}fn main()}", "struct File sql!{{}\nfn main()\n}");
    let two_unclosed = "fn  a( ){ }\nimpl  L{fn  m(){match  a{(=)}}{";
    assert_eq!(within(two_unclosed, NARROW).text, "fn a() {}\nimpl  L{fn  m(){match  a{(=)}}{");
}

#[test]
fn a_chain_that_begins_with_a_type_and_its_arguments_is_broken_behind_them() {
    let text = "fn a(x: u32) {\n    let word = Simd<u32, 4>.splat(x).view_as<u8, 16>()\n}\n";
    let broken = "fn a(x: u32) {\n    let word = Simd<u32, 4>\n        .splat(x)\n        .view_as<u8, 16>()\n}\n";
    assert_eq!(within(text, 40).text, broken);
    assert_eq!(within(broken, 40).text, broken);
    assert_eq!(formatted(broken), text);
}

#[test]
fn the_length_of_an_element_does_not_depend_on_where_its_lines_end() {
    let text = "fn main() {\n    f([a[self.at].x, a[0].x, a[i %\n                                a.len].y])\n}\n";
    let once = within(text, 30).text;
    assert_eq!(within(&once, 30).text, once);
    assert_eq!(within(&once.split_whitespace().collect::<Vec<_>>().join(" "), 30).text, once);
}

#[test]
fn a_range_changes_only_what_it_touches() {
    let text = "fn  a( ){\n  let x=1\n  let y=2\n  let z=3\n}\n\nfn  b( ){ }\n";
    let ranged = |part: &str| {
        let mut sources = SourceMap::default();
        let id = sources.add("a.dream", "a", text);
        let at = text.find(part).unwrap();
        apply(text, &format_range(id, sources.file(id), at..at + part.len(), &[]).ok().unwrap())
    };
    assert_eq!(ranged("y=2"), "fn  a( ){\n  let x=1\n    let y = 2\n  let z=3\n}\n\nfn  b( ){ }\n");
    assert_eq!(ranged("fn  b( ){ }"), "fn  a( ){\n  let x=1\n  let y=2\n  let z=3\n}\n\nfn b() {}\n");
    assert_eq!(ranged("x=1\n  let y"), "fn  a( ){\n    let x = 1\n    let y = 2\n  let z=3\n}\n\nfn  b( ){ }\n");
    assert_eq!(ranged(text), formatted(text));
}

#[test]
fn large_files_are_formatted_in_pieces_like_whole_ones() {
    let files = dream_files();
    let std: String = files.iter().filter(|(p, _)| p.components().any(|c| c.as_os_str() == "std")).map(|(_, t)| ["@trusted\n", "@small\n"].iter().fold(&t[..], |t, mark| t.strip_prefix(mark).unwrap_or(t))).filter(|t| tokens(t).1).collect();
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", &std[..]);
    assert!(crate::pieces(sources.file(id)).len() > 3);
    let whole = crate::format_piece(id, sources.file(id), crate::LIMIT, &[]).ok().unwrap().text;
    let pieces = format(id, sources.file(id)).ok().unwrap().text;
    assert!(whole == pieces, "{}", first_difference(&whole, &pieces));
}

#[test]
fn every_file_keeps_its_tokens_and_formats_the_same_twice() {
    check_files(|_, text| {
        let before = tokens(text).0;
        [20, 40, crate::LIMIT, 140].into_iter().find_map(|limit| {
            let once = within(text, limit).text;
            let twice = within(&once, limit).text;
            let after = tokens(&once).0;
            let same = before.len() == after.len() && before.iter().zip(&after).all(|(a, b)| a.kind == b.kind && (a.val == b.val || a.kind.is_open()));
            if !same { Some(format!("{limit} columns: the tokens changed")) } else { (once != twice).then(|| format!("{limit} columns, again: {}", first_difference(&once, &twice))) }
        })
    });
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

fn mangled(text: &str, r: &mut Random) -> String {
    let toks = tokens(text).0;
    let mut out = String::new();
    let mut open: Vec<usize> = vec![];
    let (mut end, mut kept) = (0, 0);
    for (i, t) in toks.iter().enumerate() {
        let lo = (t.lo as usize - 1).min(text.len());
        let gap = &text[end.min(lo)..lo];
        let previous = if i > 0 { toks[i - 1].kind } else { TokenKind::Semi };
        let within = open.last().map(|o| toks[*o].kind);
        let loose = matches!(within, Some(TokenKind::LParen | TokenKind::LBracket)) && !open.iter().any(|o| toks[*o].kind == TokenKind::StrHead);
        if i < kept || gap.contains('/') || matches!(t.kind, TokenKind::Eof | TokenKind::FmtSpec) {
            out.push_str(gap);
        } else if loose && (gap == " " || gap.contains('\n') || gap.is_empty() && (matches!(previous, TokenKind::LParen | TokenKind::LBracket) || t.kind.is_close())) {
            let same = if gap.is_empty() { "" } else { " " };
            out.push_str(["\n", "\n\n\n   ", "\t", same, same][r.below(5)]);
        } else if t.nl {
            let lines = gap.matches('\n').count();
            out.push_str(if lines == 0 { gap } else { ["", "  ", "\t"][r.below(3)] });
            out.extend(std::iter::repeat_n('\n', if lines > 1 { lines + r.below(3) } else { lines }));
            out.extend(std::iter::repeat_n(' ', r.below(9)));
        } else if t.ws {
            out.push_str([" ", "  ", "\t ", "       "][r.below(4)]);
        } else {
            out.push_str(gap);
        }
        if t.kind.is_open() || t.kind == TokenKind::StrHead {
            if t.kind.is_open() {
                let verbatim = t.kind == TokenKind::LBrace && matches!(previous, TokenKind::Bang | TokenKind::KwQuote);
                let rows = t.kind == TokenKind::LBracket;
                if verbatim || rows && (toks[i + 1..=t.close_index()].iter().any(|t| t.nl) || t.close_index() - i > 6) {
                    kept = kept.max(t.close_index() + 1);
                }
            }
            open.push(i);
        } else if t.kind.is_close() || t.kind == TokenKind::StrTail {
            open.pop();
        }
        end = t.hi as usize - 1;
        if t.kind != TokenKind::Eof {
            out.push_str(&text[lo..end]);
        }
    }
    out
}

#[test]
fn whitespace_does_not_change_the_result() {
    check_files(|_, text| {
        if !tokens(text).1 {
            return None;
        }
        let wanted = formatted(text);
        let mut r = Random(dream_base::hash::hash_bytes(text.as_bytes()) | 1);
        (0..3).find_map(|_| {
            let mangled = mangled(text, &mut r);
            assert!(tokens(&mangled).1, "mangling broke a file:\n{mangled}");
            let got = formatted(&mangled);
            (got != wanted).then(|| first_difference(&got, &wanted))
        })
    });
}

#[test]
fn assembly_keeps_its_lines() {
    let good = "asm x64 fn sum(a: ptr<u32>, n: u64) -> (sum: u32, left: u64)\n    reads\n    changes rdx\n    stack 8\n{\n    xor sum.d, sum.d\nagain:\n    add sum.d, [a + n * 4 - 4]\n    dec n\n    jnz again\n}\n";
    becomes("asm x64 fn sum( a:ptr<u32>,n : u64 )->(sum:u32,left:u64) reads changes rdx stack 8 {\nxor sum . d,sum.d\n  again :\n add sum.d,[a+n*4-4]\n      dec n\n  jnz again }\n", good);
    becomes("asm x64 fn f(a: u64) -> u64\n    pure\n{\n    lea result, [\n a\n+ 8]\n}\n", "asm x64 fn f(a: u64) -> u64\n    pure\n{\n    lea result, [a + 8]\n}\n");
    stays("foreign let count: u64 = 0\nforeign let more: u64 = 0\n\n@thread\nforeign let mine: u64 = 0\n");
}

#[test]
fn a_range_without_an_end_stays_one_when_lines_are_joined() {
    becomes("fn f(xs: [u32]) {\n    assert forall i in 0..\n: xs[i] < 3\n}\n", "fn f(xs: [u32]) {\n    assert forall i in 0..: xs[i] < 3\n}\n");
}

#[test]
fn a_string_with_damaged_items_in_it_stays_whole() {
    formatted("fn a() -> D\"n {}\nimpl D {\n    pub const Z: D = D { n: 0 }\n    expect \"{m(1)}\" == \"1\"\n");
}

#[test]
fn what_belongs_to_no_item_is_left_as_it_is() {
    stays("fn eq(a: A) Simd<T>\npub fn lt(a: A) Simd<T,fn\npub const N>)\n");
}

#[test]
fn braces_of_a_pattern_in_a_contract_are_no_body() {
    stays("trait Next {\n    fn next(self, op: Op, size: usize) -> usize\n        requires op is Jump { to, .. } implies to < size\n        ensures result < size\n}\n");
}

#[test]
fn a_chain_may_break_behind_the_arguments_of_a_type() {
    let broken = "fn f(x: u32) {\n    let w = Simd<u32, 4>\n        .splat(x)\n        .view_as<u8, 16>()\n}\n";
    assert_eq!(within("fn f(x: u32) {\n    let w = Simd<u32, 4>.splat(x).view_as<u8, 16>()\n}\n", 45).text, broken);
    assert_eq!(within(broken, 45).text, broken);
}

#[test]
fn angles_that_are_apart_stay_two() {
    becomes("fn f(c: Vec<Vec<f64>\n>) {}\n", "fn f(c: Vec<Vec<f64> >) {}\n");
}

#[test]
fn a_type_in_a_quote_ends_its_line() {
    stays("macro m(input: Tokens) -> Code {\n    quote {\n        service S {\n            fn known(key: $input) -> Option<$input>\n            fn keep(key: $input)\n        }\n    }\n}\n");
}

#[test]
fn a_quote_that_is_never_closed_has_nothing_in_it() {
    stays("macro m(input: Tokens) -> Code { quote {\nfn  b() {\n    let x = 1\n}\n");
    stays("@name(\nfn  b() {}\n");
}

#[test]
fn damaged_files_are_formatted_or_left_alone() {
    const PIECES: [&str; 20] = ["(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "=>", "|", "<", "=", "if", "fn", "\"", "\n", "/*", "'"];
    check_files(|_, text| {
        let mut r = Random(dream_base::hash::hash_bytes(text.as_bytes()) | 1);
        (0..3).find_map(|_| {
            let boundary = |mut at: usize| {
                while !text.is_char_boundary(at) {
                    at -= 1;
                }
                at
            };
            let from = boundary(r.below(text.len()));
            let to = boundary((from + r.below(4)).min(text.len())).max(from);
            let damaged = format!("{}{}{}", &text[..from], PIECES[r.below(PIECES.len())], &text[to..]);
            let mut sources = SourceMap::default();
            let id: FileId = sources.add("a.dream", "a", &damaged[..]);
            let once = match format(id, sources.file(id)) {
                Ok(done) => done.text,
                Err(d) => return Some(format!("refused with {} after a change at {from}", d.code)),
            };
            let twice = formatted(&once);
            (once != twice).then(|| format!("after a change at {from}, again: {}", first_difference(&once, &twice)))
        })
    });
}

#[test]
fn members_stand_apart_as_declarations_do() {
    becomes(
        "impl A {\n    fn a(self) -> u32 { 1 }\n    fn b(self) -> u32 { 2 }\n    fn c(self) {\n        1\n        2\n    }\n    fn d(self) -> u32 { 3 }\n    // about e\n    @inline\n    fn e(self) -> u32 { 4 }\n    fn f(self) -> u32 { 5 } // f\n    fn g(self)\n        needs Alloc\n    {\n        6\n    }\n}\n",
        "impl A {\n    fn a(self) -> u32 { 1 }\n    fn b(self) -> u32 { 2 }\n\n    fn c(self) {\n        1\n        2\n    }\n\n    fn d(self) -> u32 { 3 }\n\n    // about e\n    @inline\n    fn e(self) -> u32 { 4 }\n\n    fn f(self) -> u32 { 5 } // f\n\n    fn g(self)\n        needs Alloc\n    {\n        6\n    }\n}\n",
    );
    for (head, member) in [("trait T", "fn X(self)\n        needs Alloc"), ("service S", "fn X(self)\n        needs Alloc"), ("foreign \"C\"", "fn X(a: i32) -> i32\n        ensures result > 0"), ("impl T for A", "const X: [i32; 2] = [\n        1, 2,\n    ]")] {
        let [a, b, c] = ["a", "b", "c"].map(|name| member.replace('X', name));
        becomes(&format!("{head} {{\n\n    {a}\n    {b}\n    // of c\n    {c}\n\n}}\n"), &format!("{head} {{\n    {a}\n\n    {b}\n\n    // of c\n    {c}\n}}\n"));
    }
    stays("trait T {\n    fn a(self) -> u32\n    fn b(self) -> u32\n\n    fn c(self) -> u32\n}\n");
    becomes("impl A { fn a() { 1 } fn b() { 2 } }\nimpl B { fn a() { 1 } }\n", "impl A {\n    fn a() { 1 }\n    fn b() { 2 }\n}\n\nimpl B { fn a() { 1 } }\n");
    becomes("impl A { // first\n    fn a() {\n        1\n    }\n}\n", "impl A { // first\n    fn a() {\n        1\n    }\n}\n");
}

#[test]
fn a_member_that_only_just_fits_beside_its_indentation_is_one_line() {
    let of = |n: usize, parted: &str, last: &str| format!("impl A {{\n    fn a() {{}}\n{parted}    fn {}() {last}\n}}\n", "b".repeat(n));
    let fits = crate::LIMIT - 4 - "fn () { 1 }".len();
    stays(&of(fits, "", "{ 1 }"));
    becomes(&of(fits + 1, "", "{ 1 }"), &of(fits + 1, "\n", "{\n        1\n    }"));
}

#[test]
fn a_range_parts_only_the_members_on_its_lines() {
    let text = "impl A {\n    fn a() {\n        1\n    }\n    fn b() {\n        2\n    }\n    fn c() {\n        3\n    }\n}\n";
    let at = text.find("2").unwrap();
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let done = apply(text, &format_range(id, sources.file(id), at..at + 1, &[]).unwrap());
    let member = text.find("fn b").unwrap();
    let whole = apply(text, &format_range(id, sources.file(id), member..text.find("    fn c").unwrap() - 1, &[]).unwrap());
    assert_eq!(done, text);
    assert_eq!(whole, text.replace("    fn b", "\n    fn b"));
}

#[test]
fn the_body_of_a_macro_of_ordinary_code_is_laid_out() {
    const MACROS: &str = "@format\npub macro page(input: Tokens) -> Code { quote { $input } }\n\n";
    let page = |text: &str| format!("{MACROS}{text}");
    becomes(&page("fn main() {\n  page! {\n let  a=1\n      if a>0 {b( )} else {\n c() }\n\n\n  // last\n   a+ 1\n  }\n}\n"), &page("fn main() {\n    page! {\n        let a = 1\n        if a > 0 {\n            b()\n        } else {\n            c()\n        }\n\n        // last\n        a + 1\n    }\n}\n"));
    becomes(&page("fn main() { let x = page! { f(1,2) } }\n"), &page("fn main() { let x = page! { f(1, 2) } }\n"));
    becomes(&page("page! {\n  fn a() {\n f()\n }\n  fn b(x:i32)->i32 { x }\n  fn c() { }\n}\n"), &page("page! {\n    fn a() {\n        f()\n    }\n\n    fn b(x: i32) -> i32 { x }\n    fn c() {}\n}\n"));
    becomes(&page("fn main() {\n    page! {\n        page! {  a( 1 ) }\n        other! {  a( 1 ) }\n    }\n}\n"), &page("fn main() {\n    page! {\n        page! { a(1) }\n        other! {  a( 1 ) }\n    }\n}\n"));
}

#[test]
fn a_body_that_is_not_ordinary_code_stays() {
    let macros = "@format\nmacro page(input: Tokens) -> Code { input }\n\n";
    for body in ["<b> a  </b>", "a,  b", "fn  ( {}", "a  =>  b"] {
        stays(&format!("{macros}fn main() {{\n    page! {{\n        {body}\n    }}\n    f(1)\n}}\n"));
    }
    stays("macro page(input: Tokens) -> Code { input }\n\nfn main() {\n    page! {\n        a( 1 )\n    }\n}\n");
}

#[test]
fn macros_of_other_modules_are_named_as_they_are_called() {
    let text = "pages.page! {  a( 1 ) }\npage! {  a( 1 ) }\n";
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let given = |name: &str| format_with(id, sources.file(id), crate::LIMIT, &[dream_base::Symbol::intern(name)]).ok().unwrap().text;
    assert_eq!(given("pages.page"), text.replace("pages.page! {  a( 1 ) }", "pages.page! { a(1) }"));
    assert_eq!(given("page"), text.replace("\npage! {  a( 1 ) }", "\npage! { a(1) }"));
}

#[test]
fn a_body_reads_the_same_in_every_width() {
    let every = |text: &str, limit: usize| {
        let mut sources = SourceMap::default();
        let id = sources.add("a.dream", "a", text);
        let calls = all_calls(&dream_parse::parse_file(id, sources.file(id)).0);
        format_with(id, sources.file(id), limit, &calls).ok().map(|f| f.text)
    };
    check_files(|_, text| {
        [crate::LIMIT, NARROW].iter().find_map(|limit| {
            let once = every(text, *limit)?;
            let twice = every(&once, *limit)?;
            (once != twice).then(|| format!("changes again within {limit}, {}", first_difference(&once, &twice)))
        })
    });
}
fn all_calls(ast: &dream_ast::Ast) -> Vec<dream_base::Symbol> {
    crate::called(ast).iter().map(|c| dream_base::Symbol::intern(&c.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("."))).collect()
}

fn given(text: &str, lays: &mut crate::Lays) -> (String, Vec<String>) {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let marks = crate::Marks { plain: vec![], given: vec![dream_base::Symbol::intern("page")] };
    let (done, left) = crate::format_given(id, sources.file(id), crate::LIMIT, &marks, lays).unwrap_or_else(|d| panic!("{}", d.msg));
    (done.text, left.into_iter().map(|l| format!("{}: {}", &text[l.at..][..l.name.as_str().len()], l.why)).collect())
}
fn plainly(text: impl Into<String>) -> Result<crate::LaidOut, String> {
    Ok(crate::LaidOut { text: text.into(), free: vec![] })
}
fn body_of(text: &str) -> String {
    format!("fn f() {{\n    page! {{{text}}}\n}}\n")
}

#[test]
fn a_function_lays_out_the_body_of_its_macro() {
    let widths = std::cell::RefCell::new(vec![]);
    let mut in_lines = |_, body: &str, width| {
        widths.borrow_mut().push(width);
        plainly(body.split_whitespace().collect::<Vec<_>>().join("\n  "))
    };
    assert_eq!(given(&body_of(" a  b c "), &mut in_lines), (body_of("\n        a\n          b\n          c\n    "), vec![]));
    assert_eq!(given(&body_of("\na\nb\n\n"), &mut in_lines), (body_of("\n        a\n          b\n    "), vec![]));
    assert!(widths.borrow().iter().all(|w| *w == 92));
    let mut on_one = |_, body: &str, _| plainly(body.split_whitespace().collect::<Vec<_>>().join(" "));
    assert_eq!(given(&body_of("a\n  b"), &mut on_one).0, body_of("\n        a b\n    "));
    assert_eq!(given(&body_of("a   b"), &mut on_one).0, body_of(" a b "));
    let long = "abcdefghij ".repeat(9);
    assert_eq!(given(&body_of(&long), &mut on_one).0, body_of(&format!("\n        {}\n    ", long.trim())));
    let text = "a \"\n x\n\" b";
    assert_eq!(given(&body_of(text), &mut |_, _, _| plainly("a \"\n x\n\"\n  b")).0, body_of("\n        a \"\n x\n\"\n          b\n    "));
    assert_eq!(given(&body_of("\n   a (\n     b\n   )\n"), &mut |_, body, _| plainly(body)), (body_of("\n        a (\n          b\n        )\n    "), vec![]));
    assert_eq!(given(&body_of("\n        a (\n          b\n        )\n    "), &mut |_, body, _| plainly(body)), (body_of("\n        a (\n          b\n        )\n    "), vec![]));
    let link = body_of("\n        http://a.b/*c*/ d // e\n    ");
    assert_eq!(given(&link, &mut |_, body, _| plainly(body)), (link.clone(), vec![]));
    assert_eq!(given(&link, &mut |_, body: &str, _| plainly(body.replace("a.b", "c.b"))).1, ["page: it has other tokens, or the same in another order"]);
    assert_eq!(given(&link, &mut |_, body: &str, _| plainly(body.replace("//a", " //a"))).1, ["page: it has other tokens, or the same in another order"]);
    let twice = "fn f() {\n    page! { a }\n    g(page! { b c })\n}\n\npage! { d }\n";
    assert_eq!(given(twice, &mut in_lines).0, "fn f() {\n    page! { a }\n    g(\n        page! {\n            b\n              c\n        }\n    )\n}\n\npage! { d }\n");
}

#[test]
fn a_body_stays_when_its_function_goes_wrong() {
    let text = body_of("\n        a // 1\n        <b> c::d /* 2 */ \"{e}\"\n    ");
    let body = "a // 1\n<b> c::d /* 2 */ \"{e}\"";
    let stays = |wrong: &dyn Fn() -> Result<crate::LaidOut, String>, why: &str| {
        let two = format!("{text}\nfn g() {{\n    page! {{ x  y }}\n}}\n");
        let (got, left) = given(&two, &mut |_, inside: &str, _| if inside.contains('x') { plainly("x y") } else { wrong() });
        assert_eq!(got, two.replace("x  y", "x y"), "{why}");
        assert_eq!(left, [format!("page: {why}")]);
    };
    stays(&|| Err("no".into()), "no");
    let makes = |made: &str, why: &str| stays(&|| plainly(made), why);
    makes("a }", "its text cannot be read");
    makes("a } b {", "its text cannot be read");
    makes("a /* b", "its text cannot be read");
    makes("a \"", "its text cannot be read");
    makes("", "it has other tokens, or the same in another order");
    makes(&body.replace("c::d", "d::c"), "it has other tokens, or the same in another order");
    makes(&body.replace("{e}", "{e} "), "it has other tokens, or the same in another order");
    makes(&body.replace("c::d", "c::d;"), "it has other tokens, or the same in another order");
    makes(&body.replace("// 1", ""), "a comment is lost, changed or moved");
    makes(&body.replace("// 1", "// 2"), "a comment is lost, changed or moved");
    makes(&body.replace("// 1", "/* 2 */").replacen("c::d /* 2 */", "c::d // 1\n", 1), "a comment is lost, changed or moved");
    makes(&body.replace("\n<b> c::d /* 2 */", " \n<b> /* 2 */ c::d"), "a comment is lost, changed or moved");
    makes(&body.replace("<b>", "< b>"), "`<` and `b` touched, and stand apart now");
    makes(&body.replace("<b> c", "<b>c"), "`>` and `c` stood apart, and touch now");
    makes("a // 1 <b> c::d /* 2 */ \"{e}\"", "it has other tokens, or the same in another order");
    let turns = std::cell::Cell::new(0);
    stays(
        &|| {
            turns.set(turns.get() + 1);
            plainly(format!("a // 1\n{}<b> c::d /* 2 */ \"{{e}}\"", " ".repeat(turns.get())))
        },
        "it lays out what it has laid out differently",
    );
}

#[test]
fn blanks_are_free_where_the_function_says_so() {
    let free = |from, to| move |_: dream_base::Symbol, _: &str, _: usize| Ok(crate::LaidOut { text: "a: b(c)".into(), free: vec![from..to] });
    let text = body_of(" a :b( c ) ");
    assert_eq!(given(&text, &mut free(1, 10)), (body_of(" a: b(c) "), vec![]));
    assert_eq!(given(&text, &mut free(1, 6)).1, ["page: `(` and `c` stood apart, and touch now"]);
    assert_eq!(given(&text, &mut free(3, 10)).1, ["page: `a` and `:` stood apart, and touch now"]);
}

#[test]
fn pieces_of_ordinary_code() {
    let marks = crate::Marks::default();
    let piece = |text: &str, width, indent| crate::laid_out_piece(text, width, indent, &marks, &mut |_, _, _| unreachable!());
    assert_eq!(piece("f(a,b)+ 1", 60, 0), "f(a, b) + 1");
    assert_eq!(piece("if a&&b", 60, 0), "if a && b");
    assert_eq!(piece("else if a&&b", 60, 0), "else if a && b");
    assert_eq!(piece("for x in f( a )", 60, 0), "for x in f(a)");
    assert_eq!(piece("let x=1\n      let y =2", 60, 0), "let x = 1\nlet y = 2");
    assert_eq!(piece("f(a, bcdefgh)", 10, 2), "f(\n      a,\n      bcdefgh\n  )");
    assert_eq!(piece("<b>\n          <c>  d\n        </b>", 60, 2), "<b>\n    <c>  d\n  </b>");
    assert_eq!(piece("\"\n  a\"+ b", 60, 2), "\"\n  a\" + b");
}

#[test]
fn every_call_can_be_laid_out_by_a_function() {
    let ways: [fn(&str, usize) -> String; 3] = [|body, _| body.to_owned(), |body, _| body.split_inclusive('\n').map(|l| if l.contains(['"', '`']) { l.to_owned() } else { l.trim_start().to_owned() }).collect(), |body, width| crate::laid_out_piece(body, width, 0, &Default::default(), &mut |_, _, _| unreachable!())];
    let count = std::sync::atomic::AtomicUsize::new(0);
    check_files(|_, text| {
        let mut sources = SourceMap::default();
        let id = sources.add("a.dream", "a", text);
        let (ast, problems) = dream_parse::parse_as_written(id, sources.file(id));
        let own: Vec<_> = crate::laid_out(&ast).map(|m| m.0).collect();
        let marks = crate::Marks { plain: vec![], given: all_calls(&ast).into_iter().filter(|c| !own.contains(c)).collect() };
        if !problems.is_empty() || marks.given.is_empty() {
            return None;
        }
        ways.iter().enumerate().find_map(|(way, lays)| {
            let once = |id, sources: &SourceMap| {
                let free = |body: &str| vec![0..body.len()];
                crate::format_given(id, sources.file(id), crate::LIMIT, &marks, &mut |_, body, width| Ok(crate::LaidOut { text: lays(body, width), free: free(body) }))
            };
            let Ok((first, left)) = once(id, &sources) else { return Some(format!("way {way}: refused")) };
            if let Some(l) = left.first() {
                return Some(format!("way {way}: {} {}", l.name, l.why));
            }
            count.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let (before, after) = (tokens(text).0, tokens(&first.text).0);
            let same = before.len() == after.len() && before.iter().zip(&after).all(|(a, b)| a.kind == b.kind && (a.val == b.val || a.kind.is_open()));
            let mut again = SourceMap::default();
            let id = again.add("a.dream", "a", &first.text[..]);
            let second = once(id, &again).map(|s| s.0.text).unwrap_or_default();
            (!same || second != first.text).then(|| format!("way {way}: {}", if same { first_difference(&first.text, &second) } else { "other tokens".to_owned() }))
        })
    });
    assert!(count.into_inner() > 300);
}
