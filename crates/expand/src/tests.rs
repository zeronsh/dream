use crate::quote::render;
use crate::{Expanded, Options, expand_with};
use dream_ast::TokenKind;
use dream_base::{FileId, SourceMap};

pub struct Run {
    pub sm: SourceMap,
        pub out: Expanded,
}

fn std_modules() -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std");
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files.iter().map(|p| (format!("std.{}", p.file_stem().unwrap().to_str().unwrap()), std::fs::read_to_string(p).unwrap())).collect()
}

pub fn run(modules: &[(&str, &str)]) -> Run {
    let mut sm = SourceMap::default();
    let mut asts = vec![];
    let mut all: Vec<(String, String)> = modules.iter().map(|(n, t)| (n.to_string(), t.to_string())).collect();
    all.extend(std_modules());
    for (name, text) in all {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, diags) = dream_parse::parse_file(id, sm.file(id));
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
        asts.push(ast);
    }
    let out = expand_with(&mut asts, &sm, Options { record: true, ..Default::default() });
    Run { sm, out }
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
        let toks: Vec<_> = self.out.expansions.iter().filter(|e| e.file == FileId(0)).nth(i).expect("an expansion").tokens.iter().filter(|t| !matches!(t.kind, TokenKind::GroupOpen | TokenKind::GroupClose)).copied().collect();
        squeeze(&render(&toks))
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
    let r = run(&[("main", src)]);
    let d = r.out.diags.first().unwrap_or_else(|| panic!("expected {code}"));
    assert_eq!(d.code, code, "{}", d.render(&r.sm, false));
    assert!(d.msg.contains(msg), "{}", d.render(&r.sm, false));
    assert_eq!(r.sm.text(d.span), at, "{}", d.render(&r.sm, false));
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
