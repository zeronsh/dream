use crate::{Class, Modifiers, Piece, ansi, html, json, tokens};
use dream_ast::TokenKind;
use dream_base::par::par_map;
use dream_base::{SourceMap, json::Json};
use std::path::{Path, PathBuf};

fn pieces(text: &str) -> Vec<Piece> {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", text);
    let (ast, _) = dream_parse::parse_file(id, sources.file(id));
    crate::highlight(sources.file(id), &ast, None)
}
fn shown(text: &str) -> String {
    let name = |p: &Piece| std::iter::once(p.class.name()).chain(p.modifiers.names()).collect::<Vec<_>>().join("+");
    pieces(text).iter().filter(|p| !matches!(p.class, Class::Punctuation | Class::Operator)).map(|p| format!("{} {}\n", text[p.range.clone()].escape_debug(), name(p))).collect()
}
#[track_caller]
fn check(text: &str, wanted: &str) {
    let trimmed: String = wanted.lines().map(str::trim).filter(|l| !l.is_empty()).map(|l| format!("{l}\n")).collect();
    assert_eq!(shown(text), trimmed);
}

fn dream_files() -> Vec<(PathBuf, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let mut found = vec![];
    let mut pending: Vec<PathBuf> = ["std", "examples", "tests", "bench", "crates"].iter().map(|d| root.join(d)).collect();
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
    found.into_iter().filter_map(|p| Some((p.clone(), std::fs::read_to_string(p).ok()?))).collect()
}

fn problem(text: &str) -> Option<String> {
    let mut at = 0;
    for p in pieces(text) {
        if p.range.start < at || p.range.is_empty() {
            return Some(format!("pieces overlap at {at}"));
        }
        if !text[at..p.range.start].trim().is_empty() {
            return Some(format!("nothing covers `{}` at {at}", &text[at..p.range.start]));
        }
        at = p.range.end;
    }
    if text[at..].trim().is_empty() { None } else { Some(format!("nothing covers the end at {at}")) }
}

#[test]
fn every_character_of_every_file_has_one_class() {
    let files = dream_files();
    let wrong: Vec<String> = par_map(files.len(), 1, |i| {
        let (path, text) = &files[i];
        let cut = (0..=text.len() / 2).rev().find(|n| text.is_char_boundary(*n)).unwrap();
        let without_brackets = text.replace('}', "").replace('(', "[");
        [&text[..], &text[..cut], &text[cut..], &without_brackets].into_iter().find_map(problem).map(|w| format!("{}: {w}", path.display()))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn keywords_are_keywords_and_strings_are_strings() {
    for k in (0..=TokenKind::Eof as u8).map(TokenKind::from_code).filter(|k| k.is_keyword()) {
        assert!(matches!(tokens::keyword(k), Class::Keyword | Class::Contract | Class::Literal));
        let text = format!("fn f() {{ x.{} }}", k.text());
        assert_eq!(pieces(&text).iter().rev().nth(1).unwrap().class, Class::Field, "{text}");
    }
}

#[test]
fn attributes_from_other_modules_are_attributes() {
    check("@web.route(\"/\")\nfn f() {}\n", "@ attribute\nweb attribute\nroute attribute\n\\\"/\\\" string\nfn keyword\nf function+declaration");
}

#[test]
fn strings_are_taken_apart() {
    check(
        "fn f() { \"a\\n{x:>4}\\u{e9}{\"b{y}\"}\\}\" }",
        r#"
        fn keyword
        f function+declaration
        \"a string
        \\n escape
        { interpolation
        x variable
        :>4 format
        } interpolation
        \\u{e9} escape
        { interpolation
        \"b string
        { interpolation
        y variable
        } interpolation
        \" string
        } interpolation
        \\} escape
        \" string
        "#,
    );
    check(
        "const A: u8 = r#\"{x}\\n\"# b\"\\x00z\" '\\'' b'a' 0x1f_u8 1.5e3",
        r##"
        const keyword
        A constant+declaration
        u8 primitive
        r#\"{x}\\n\"# string
        b\" string
        \\x00 escape
        z\" string
        \' char
        \\\' escape
        \' char
        b\'a\' char
        0x1f_u8 number
        1.5e3 number
        "##,
    );
}

#[test]
fn an_associated_type_is_a_type_beside_an_effect_or_an_error_of_its_name() {
    let text = "trait Gives { type Out  fn give(move self) -> Self.Out }\nimpl<T> Gives for Hold<T> { type Out = T }\nfn a<T, G: Gives<Out = T>>(move g: G) -> G.Out { g.give() }\nstruct Kept { all: Vec<Hold<u8>.Out> }\nfn b(s: Shown) needs Out, io.Out fails Out { Out.println(\"\") }\nfn c(out: Out) {}\n";
    let of = |text: &str, w: &str| pieces(text).iter().filter(|p| &text[p.range.clone()] == w).map(|p| p.class.name()).collect::<Vec<_>>().join(" ");
    assert_eq!(of(text, "Out"), "type type type type type type effect effect error effect effect");
    let failing = text.replace("needs Out, io.Out ", "");
    assert_eq!(of(&failing, "Out"), "type type type type type type error error error");
}

#[test]
fn words_of_foreign_blocks_are_keywords_only_there() {
    let text = "foreign \"c\" {\n    union V { a: i32 }\n    fn f(out n: i32, run: fn(user), user) -> i32 fails i32 when result == -1\n}\nforeign fn g(when: foreign fn(i32)) {\n    let union = out(when, foreign)\n}\n";
    let all: Vec<(String, String)> = pieces(text).iter().map(|p| (text[p.range.clone()].to_owned(), p.class.name().to_owned())).collect();
    let of = |w: &str| all.iter().filter(|x| x.0 == w).map(|x| x.1.as_str()).collect::<Vec<_>>().join(" ");
    assert_eq!(of("foreign"), "keyword keyword keyword variable");
    assert_eq!(of("union"), "keyword variable");
    assert_eq!(of("out"), "keyword function");
    assert_eq!(of("when"), "keyword parameter parameter");
    assert_eq!(of("V"), "type");
    assert_eq!(of("n"), "parameter");
}

#[test]
fn where_views_come_from() {
    check(
        "fn f(self, a: str, mut o: S from (self, a)) -> str from a { let g = |l: str, mut o: S from l| from }",
        "
        fn keyword
        f function+declaration
        self self
        a parameter+declaration
        str primitive
        mut keyword
        o parameter+declaration+mutable
        S type
        from keyword
        self self
        a parameter
        str primitive
        from keyword
        a parameter
        let keyword
        g variable+declaration
        l parameter+declaration
        str primitive
        mut keyword
        o parameter+declaration+mutable
        S type
        from keyword
        l parameter
        from variable
        ",
    );
}

#[test]
fn where_the_error_of_a_callback_comes_from() {
    check(
        "fn f(a: fn(P) -> u32 fails Bad from (), g: fn(q: P) -> str from q fails Bad from q) { }",
        "
        fn keyword
        f function+declaration
        a parameter+declaration
        fn keyword
        P type
        u32 primitive
        fails keyword
        Bad error
        from keyword
        g parameter+declaration
        fn keyword
        q variable
        P type
        str primitive
        from keyword
        q parameter
        fails keyword
        Bad error
        from keyword
        q parameter
        ",
    );
}

#[test]
fn a_parameter_named_from_is_a_parameter_where_views_come_from() {
    check(
        "fn f(from: str, x: str) -> str from from { from }\nfn g(from: str, x: str) -> str from (from, x) { x }",
        "
        fn keyword
        f function+declaration
        from parameter+declaration
        str primitive
        x parameter+declaration
        str primitive
        str primitive
        from keyword
        from parameter
        from parameter
        fn keyword
        g function+declaration
        from parameter+declaration
        str primitive
        x parameter+declaration
        str primitive
        str primitive
        from keyword
        from parameter
        x parameter
        x parameter
        ",
    );
}

#[test]
fn where_views_of_quoted_code_come_from() {
    check(
        "comptime fn f() -> Code { quote { fn g(a: str) -> str from (a) { from(a) } } }",
        "
        comptime keyword
        fn keyword
        f function+declaration
        Code type
        quote keyword
        fn keyword
        g function+declaration
        a variable
        str primitive
        str primitive
        from keyword
        a variable
        from function
        a variable
        ",
    );
}

#[test]
fn printing() {
    let text = "fn f(mut a: i32) { \"<{a}>\" /* 1\n2 */ }\n";
    let found = pieces(text);
    let plain = |s: &str| s.split("\x1b[").enumerate().map(|(i, p)| if i == 0 { p } else { p.split_once('m').unwrap().1 }).collect::<String>();
    let colored = ansi(text, &found);
    assert_eq!(plain(&colored), text);
    assert!(colored.contains("\x1b[4ma\x1b[0m") && colored.lines().all(|l| l.matches("\x1b[").count() % 2 == 0), "{colored:?}");
    let page = html("a<b", text, &found);
    assert!(page.contains("<title>a&lt;b</title>") && page.contains("&lt;</span>") && page.contains("class=\"parameter declaration mutable\">a<"), "{page}");
    let spans = Json::parse(&json("a \"b\"", false, text, &found)).unwrap();
    assert_eq!(spans.get("spans").list().len(), found.len());
    let last = spans.get("spans").list().last().unwrap();
    assert_eq!((last.get("line").index(), last.get("column").index()), (Some(2), Some(6)));
    assert_eq!(found.iter().filter(|p| p.modifiers.has(Modifiers::MUTABLE)).count(), 2);
}
