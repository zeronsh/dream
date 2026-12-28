use crate::words::{any_of, contextual, keywords, keywords_of, operators, primitives};
use dream_ast::TokenKind;
use dream_base::json::Json;
use dream_highlight::Class;

const NAME: &str = "[A-Za-z_]\\w*";
const LOWER: &str = "[a-z_]\\w*";
const UPPER: &str = "_*[A-Z]\\w*";
const CONSTANT: &str = "_*[A-Z][A-Z0-9_]+\\b";
const ESCAPE: &str = "\\\\(?:x[0-9a-fA-F]?[0-9a-fA-F]?|u\\{[^}\"]*\\}|.)";

pub fn scope(class: Class) -> String {
    format!("{}.dream", class.scope())
}

fn object(fields: Vec<(&str, Json)>) -> Json {
    Json::Object(fields.into_iter().map(|(n, x)| (n.to_owned(), x)).collect())
}
fn captures(classes: &[Class]) -> Json {
    Json::Object(classes.iter().enumerate().map(|(i, c)| ((i + 1).to_string(), object(vec![("name", scope(*c).into())]))).collect())
}
fn one(pattern: &str, class: Class) -> Json {
    object(vec![("match", pattern.into()), ("name", scope(class).into())])
}
fn parts(pattern: &str, classes: &[Class]) -> Json {
    object(vec![("match", pattern.into()), ("captures", captures(classes))])
}
fn include(names: &[&str]) -> Json {
    names.iter().map(|n| object(vec![("include", format!("#{n}").into())])).collect::<Vec<_>>().into()
}
fn around(begin: &str, end: &str, class: Class, inside: &[&str]) -> Json {
    let edge = |n: &str| Json::Object(vec![(n.into(), object(vec![("name", scope(class).into())]))]);
    object(vec![("begin", begin.into()), ("end", end.into()), ("beginCaptures", edge("0")), ("endCaptures", edge("0")), ("patterns", include(inside))])
}
fn region(begin: &str, end: &str, class: Class, inside: &[&str]) -> Json {
    object(vec![("begin", begin.into()), ("end", end.into()), ("name", scope(class).into()), ("patterns", include(inside))])
}
fn list(patterns: Vec<Json>) -> Json {
    object(vec![("patterns", patterns.into())])
}

pub fn grammar() -> Json {
    use Class::*;
    let all: Vec<&str> = keywords().into_iter().map(TokenKind::text).collect();
    let names: Vec<&str> = all.iter().copied().filter(|k| !matches!(*k, "true" | "false")).collect();
    let word = |words: &[&str]| format!("\\b(?:{})\\b", any_of(words));
    let clause = |keyword: &str, class: Class| {
        object(vec![
            ("begin", format!("\\b{keyword}\\b").into()),
            ("beginCaptures", object(vec![("0", object(vec![("name", scope(Keyword).into())]))])),
            ("end", format!("(?=[^\\s\\w,./]|\\b(?:{})\\b)", any_of(&all)).into()),
            ("patterns", vec![include(&["comments"]).list()[0].clone(), one(&format!("\\b{UPPER}"), class), one("\\bwhen\\b(?=\\s+result\\b)", Keyword), one("\\bshared\\b(?=\\s+[A-Z])", Keyword), one("\\bfrom\\b(?=\\s+[\\w(])", Keyword), parts(&format!("\\b(like) +({LOWER})"), &[Keyword, Function]), one(",|\\.", Punctuation), one(&format!("\\b{LOWER}"), Module)].into()),
        ])
    };
    let declares = |words: &str, name: &str, class: Class| parts(&format!("\\b({words})\\s+({name})"), &[Keyword, class]);

    let mut inside = vec![one("\\b(?:result|old)\\b", Contract)];
    inside.extend(include(&["code", "colon"]).list().to_vec());
    let promise = object(vec![("begin", "\\bensures\\b".into()), ("beginCaptures", object(vec![("0", object(vec![("name", scope(Contract).into())]))])), ("end", "(?=\\{)|$".into()), ("patterns", inside.into())]);

    let comments = list(vec![one("//.*$", Comment), region("/\\*", "\\*/", Comment, &["nested-comment"])]);
    let nested = region("/\\*", "\\*/", Comment, &["nested-comment"]);
    let strings = list(vec![
        region("\\br(#*)\"", "\"\\1", String, &[]),
        region("\\bb\"", "\"", String, &["escape"]),
        region("\"", "\"", String, &["escape", "interpolation"]),
        parts(&format!("(\\bb'|')({ESCAPE})(')"), &[Char, Escape, Char]),
        one("\\bb'[^\\\\']'|'[^\\\\']'", Char),
        one(&format!("'{NAME}"), Label),
    ]);
    let interpolation = around("\\{", "\\}", Interpolation, &["format", "groups", "code"]);
    let groups = list(vec![
        around("\\{", "\\}", Punctuation, &["groups", "colon", "code"]),
        around("\\(", "\\)|(?=\\})", Punctuation, &["groups", "colon", "code"]),
        around("\\[", "\\]|(?=\\})", Punctuation, &["groups", "colon", "code"]),
    ]);
    let numbers = list(vec![
        one("\\b0[xbo]\\w*", Number),
        one("\\b\\d[\\d_]*(?:\\.\\d[\\d_]*)?(?:[eE][+-]?\\d[\\d_]*)?\\w*", Number),
    ]);
    let contracts = keywords_of(Contract);
    let code = [
        "comments", "slashes", "strings", "attributes", "macros", "members", "declarations", "clauses", "words", "keywords", "numbers", "names", "operators",
    ];
    let declarations = list(vec![
        declares("fn", NAME, Function),
        parts(&format!("\\b(foreign)\\s+(let)\\s+({LOWER})"), &[Keyword, Keyword, Function]),
        declares("struct|enum|type", NAME, Type),
        declares("trait", NAME, Trait),
        declares("service", NAME, Effect),
        declares("const", NAME, Constant),
        declares("macro", NAME, Macro),
    ]);
    let words = list(vec![
        parts(&format!("\\b(law)\\s+({LOWER})(?=\\s*\\{{)"), &[Contract, Function]),
        one("\\btest\\b(?=\\s+\")", Keyword),
        one("\\blinear\\b(?=\\s+struct\\b)", Keyword),
        one("\\b(?:once|static)\\b(?=\\s+fn\\b)", Keyword),
        one("\\bbecome\\b(?= +[A-Za-z_])(?! +(?:as|else|implies|in|is)\\b)", Keyword),
        one("\\blike\\b(?= +[a-z_])(?! +(?:as|else|implies|in|is)\\b)", Keyword),
        one("\\bview\\b(?=\\s+[\\w(\\[])(?!\\s+(?:as|else|implies|in|is)\\b)", Keyword),
        one("\\bany\\b(?=\\s+[A-Z])", Keyword),
        one("\\bany\\b(?=\\s+[a-z_])(?!\\s+(?:as|in)\\b)", Contract),
        one("\\bforeign\\b(?=\\s+(?:\"|(?:fn|struct|enum|type|let)\\b|union\\s+\\w+\\s*\\{))", Keyword),
        parts(&format!("(?<!\\.)\\b(union)\\s+({NAME})(?=\\s*\\{{)"), &[Keyword, Type]),
        one("\\bout\\b(?=\\s+[a-z_]\\w*\\s*:)", Keyword),
        one("\\basm\\s+(?:x64|arm64|riscv64)\\b(?=\\s+fn\\b)", Keyword),
        one("\\bwhen\\b(?=\\s+result\\b)", Keyword),
        one("(?<![-+*/%<>=&|^,:;({\\[] |[-.=(\\[!&*|])(?<![^\\w]as |[^\\w]assert |[^\\w]assume |[^\\w]break |[^\\w]comptime |[^\\w]decreases |[^\\w]defer |[^\\w]else |[^\\w]ensures |[^\\w]fail |[^\\w]if |[^\\w]implies |[^\\w]in |[^\\w]invariant |[^\\w]is |[^\\w]match |[^\\w]move |[^\\w]mut |[^\\w]requires |[^\\w]return |[^\\w]try |[^\\w]while |[^\\w]yield )\\bby\\b(?=\\s+[\\w{(])(?!\\s+(?:as|in|is)\\b)", Contract),
        one("\\bshared\\b(?=\\s+[A-Z])", Keyword),
        one("\\bfrom\\b(?=\\s+(?:[a-z_(]|Alloc\\b))(?!\\s+(?:as|else|ensures|fails|implies|in|is|needs|requires|where)\\b)", Keyword),
        one("\\bexpect\\b(?=\\s+[^\\s.=})+*/%<>|&^])", Keyword),
        one(&format!("\\b(?:{})\\b(?=\\s*:(?!:))", any_of(&names)), Field),
    ]);
    for w in contextual() {
        assert!(words.to_string().contains(w), "the grammar does not say where `{w}` is a word of the language");
    }
    let names = list(vec![
        one("\\bself\\b", Receiver),
        one(&word(&primitives()), Primitive),
        one("\\b(?:Some|None|Ok|Err)\\b(?!\\.)", Variant),
        one(&format!("\\b{CONSTANT}"), Constant),
        one(&format!("\\b{UPPER}(?=\\()"), Variant),
        one(&format!("\\b{UPPER}"), Type),
        one(&format!("\\b{LOWER}(?=\\()"), Function),
        one(&format!("\\b{NAME}"), Variable),
    ]);
    let members = list(vec![
        parts("(\\.)(\\d\\w*)", &[Punctuation, Field]),
        parts(&format!("(\\.)({CONSTANT})"), &[Punctuation, Constant]),
        parts(&format!("(\\.)({UPPER})"), &[Punctuation, Variant]),
        parts(&format!("(\\.)({NAME})(?=\\()"), &[Punctuation, Method]),
        parts(&format!("(\\.)({NAME})"), &[Punctuation, Field]),
    ]);
    let repository = object(vec![
        ("comments", comments),
        ("nested-comment", nested),
        ("slashes", parts("(:)(//)", &[Punctuation, Operator])),
        ("strings", strings),
        ("escape", one(ESCAPE, Escape)),
        ("interpolation", interpolation),
        ("format", one(":[^}\"]*", Format)),
        ("groups", groups),
        ("attributes", parts(&format!("(@)({NAME}(?:\\.{NAME})*)"), &[Attribute, Attribute])),
        ("macros", list(vec![parts(&format!("\\b({NAME})(!)(?=\\s*\\{{)"), &[Macro, Macro]), one("\\$", Interpolation)])),
        ("members", members),
        ("declarations", declarations),
        ("clauses", list(vec![clause("needs", Effect), clause("fails", Error), promise])),
        ("words", words),
        ("keywords", list(vec![
            one(&word(&contracts), Contract),
            one(&word(&keywords_of(Literal)), Literal),
            one(&word(&keywords_of(Keyword)), Keyword),
        ])),
        ("numbers", numbers),
        ("names", names),
        ("operators", list(vec![one(&any_of(&operators()), Operator), one("[(){}\\[\\],;.]", Punctuation)])),
        ("colon", one(":", Punctuation)),
        ("code", object(vec![("patterns", include(&code))])),
    ]);
    object(vec![
        ("$schema", "https://raw.githubusercontent.com/martinring/tmlanguage/master/tmlanguage.json".into()),
        ("name", "Dream".into()),
        ("scopeName", "source.dream".into()),
        ("fileTypes", vec!["dream"].into()),
        ("patterns", include(&["code", "colon"])),
        ("repository", repository),
    ])
}
