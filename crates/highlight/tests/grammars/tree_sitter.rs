use crate::words::{keywords, operators};
use dream_ast::TokenKind;
use dream_base::json::Json;

fn node(kind: &str, fields: Vec<(&str, Json)>) -> Json {
    Json::Object([("type", kind.into())].into_iter().chain(fields).map(|(n, x)| (n.to_owned(), x)).collect())
}
fn sym(name: &str) -> Json {
    node("SYMBOL", vec![("name", name.into())])
}
fn text(value: &str) -> Json {
    node("STRING", vec![("value", value.into())])
}
fn pattern(value: &str) -> Json {
    node("PATTERN", vec![("value", value.into())])
}
fn seq(members: Vec<Json>) -> Json {
    node("SEQ", vec![("members", members.into())])
}
fn choice(members: Vec<Json>) -> Json {
    node("CHOICE", vec![("members", members.into())])
}
fn optional(x: Json) -> Json {
    choice(vec![x, node("BLANK", vec![])])
}
fn repeat(x: Json) -> Json {
    node("REPEAT", vec![("content", x)])
}
fn token(x: Json) -> Json {
    node("TOKEN", vec![("content", x)])
}
fn immediate(x: Json) -> Json {
    node("IMMEDIATE_TOKEN", vec![("content", x)])
}
fn prec(value: i32, x: Json) -> Json {
    node("PREC", vec![("value", (value as f64).into()), ("content", x)])
}
fn right(value: i32, x: Json) -> Json {
    node("PREC_RIGHT", vec![("value", (value as f64).into()), ("content", x)])
}
fn alias(x: Json, name: &str) -> Json {
    node("ALIAS", vec![("content", x), ("named", true.into()), ("value", name.into())])
}
fn as_text(x: Json, value: &str) -> Json {
    node("ALIAS", vec![("content", x), ("named", false.into()), ("value", value.into())])
}
fn field(name: &str, x: Json) -> Json {
    node("FIELD", vec![("name", name.into()), ("content", x)])
}
fn symbols(names: &[&str]) -> Vec<Json> {
    names.iter().map(|n| sym(n)).collect()
}

const DECLARATIONS: [&str; 14] = [
    "function_declaration", "struct_declaration", "enum_declaration", "type_declaration", "trait_declaration", "service_declaration", "macro_declaration", "const_declaration", "impl_block", "use_declaration", "law_declaration", "union_declaration", "foreign_block", "variable_declaration",
];
const START_ITEMS: [&str; 11] = ["fn", "struct", "enum", "type", "trait", "service", "macro", "const", "impl", "use", "pub"];
const WORDS: [&str; 10] = ["law", "test", "linear", "once", "static", "any", "view", "foreign", "union", "out"];
const BETWEEN: [&str; 5] = ["as", "is", "in", "implies", "else"];
const SEPARATE: [&str; 5] = ["->", "<", ",", ":", "://"];

pub fn grammar() -> Json {
    let words: Vec<&str> = keywords().into_iter().map(TokenKind::text).collect();
    let word_names = || choice(words.iter().filter(|k| !matches!(**k, "true" | "false")).map(|k| text(k)).collect());
    let name = || sym("_name");
    let block = || field("body", sym("block"));
    let headed = |start: Vec<Json>| right(-3, seq(start.into_iter().chain([repeat(sym("_head")), optional(block())]).collect()));
    let named = |keyword: &str| headed(vec![text(keyword), field("name", name())]);
    let list = |open: &str, close: &str| seq(vec![text(open), repeat(sym("_element")), text(close)]);
    let listed = |keyword: &str, items: Vec<Json>| right(1, seq(vec![text(keyword), repeat(choice(items))]));

    let shared = [
        "string", "raw_string", "byte_string", "character", "number", "label", "parenthesized", "bracketed", "call", "constructed", "method_call", "member", "macro_name", "needs_clause", "fails_clause", "ensures_clause", "from_clause", "view_type", "any_type", "shared_type", "once_type", "static_type", "foreign_type", "jump", "like_clause", "_failure", "_name", "operator",
    ];
    let one_of = |all: &[&str]| all.iter().map(|w| text(w)).collect::<Vec<_>>();
    let other = symbols(&shared);
    let mut code = other.clone();
    code.extend(symbols(&DECLARATIONS));
    code.extend(symbols(&["test_declaration", "quantified", "by_clause", "expect_clause", "attribute", "block", "unknown", "foreign_item", "out_parameter", "assembly"]));
    code.extend(words.iter().filter(|k| !["needs", "fails", "ensures"].contains(k)).map(|k| prec(-4, text(k))));
    code.push(as_text(sym("_last_dot"), "."));
    code.push(prec(-4, alias(sym("_quote"), "unknown")));
    code.extend(one_of(&["->", "<", ",", ";", ".", "@", "$"]).into_iter().map(|k| prec(-4, k)));
    let mut head = other;
    head.extend(words.iter().filter(|k| !["needs", "fails", "ensures", "match", "if", "else", "is"].contains(k) && !START_ITEMS.contains(k)).map(|k| text(k)));
    head.extend(["->", "<", ","].map(|o| right(1, seq(vec![text(o), optional(choice(vec![text("fn"), text("const")]))]))));
    head.push(prec(1, seq(vec![text("move"), text("fn")])));
    head.extend(symbols(&["_decided", "_otherwise", "_tested", "_repeated"]));
    head.push(right(0, seq(vec![text(":"), optional(text("fn"))])));
    head.extend(one_of(&[".", ";"]));

    let mut expected = symbols(&["string", "raw_string", "byte_string", "character", "number", "parenthesized", "bracketed", "block", "call", "constructed", "macro_name", "_name"]);
    expected.extend(words.iter().filter(|k| !BETWEEN.contains(k) && !START_ITEMS.contains(k)).map(|k| text(k)));
    expected.extend(["!", "-", "|", "||"].map(|o| alias(text(o), "operator")));
    let arguments = || alias(sym("_arguments"), "parenthesized");

    let mut rules: Vec<(&str, Json)> = vec![
        ("source_file", repeat(sym("_element"))),
        ("_element", choice(vec![sym("_code"), sym("labeled"), prec(-4, text(":")), text("://")])),
        ("_code", choice(code)),
        ("_head", choice(head)),
        ("_name", choice(vec![sym("identifier"), sym("type_identifier"), alias(choice(one_of(&WORDS).into_iter().chain(symbols(&["_by", "_from", "_out", "_expect", "_become", "_like", "_when", "_view", "_shared"])).collect()), "identifier"), sym("splice")])),
        ("labeled", prec(1, seq(vec![field("name", choice(vec![name(), alias(word_names(), "identifier")])), text(":")]))),
        ("function_declaration", right(-3, seq(vec![text("fn"), field("name", choice(vec![name(), alias(word_names(), "identifier")])), repeat(sym("_head")), optional(block())]))),
        ("struct_declaration", right(-3, seq(vec![choice(vec![text("struct"), prec(2, seq(vec![text("linear"), text("struct")]))]), field("name", name()), repeat(sym("_generic")), optional(choice(vec![block(), field("body", sym("parenthesized"))]))]))),
        ("_generic", choice(vec![sym("type_identifier"), sym("identifier"), sym("number"), sym("operator"), sym("bracketed"), text("<"), text(","), text(":"), text("."), text("const"), text("where"), text("view")])),
        ("union_declaration", prec(2, seq(vec![text("union"), field("name", sym("type_identifier")), block()]))),
        ("foreign_block", prec(2, seq(vec![text("foreign"), field("library", sym("string")), optional(sym("needs_clause")), optional(sym("parenthesized")), block()]))),
        ("foreign_item", prec(2, seq(vec![text("foreign"), choice([vec![alias(sym("_foreign_function"), "function_declaration")], symbols(&["struct_declaration", "enum_declaration", "type_declaration", "union_declaration"])].concat())]))),
        ("variable_declaration", prec(3, seq(vec![text("foreign"), text("let"), field("name", sym("identifier"))]))),
        ("_failure", prec(2, seq(vec![as_text(sym("_when"), "when"), sym("identifier")]))),
        ("_foreign_function", right(-3, seq(vec![prec(3, seq(vec![text("fn"), field("name", name())])), repeat(sym("_head")), optional(block())]))),
        ("assembly", token(prec(1, pattern("asm[ \\t]+(x64|arm64|riscv64)")))),
        ("foreign_type", prec(1, seq(vec![text("foreign"), text("fn")]))),
        ("out_parameter", prec(2, seq(vec![as_text(sym("_out"), "out"), field("name", sym("identifier")), text(":")]))),
        ("enum_declaration", named("enum")),
        ("type_declaration", right(2, seq(vec![text("type"), field("name", name())]))),
        ("trait_declaration", named("trait")),
        ("service_declaration", named("service")),
        ("macro_declaration", named("macro")),
        ("const_declaration", right(2, seq(vec![text("const"), field("name", name())]))),
        ("impl_block", headed(vec![text("impl"), optional(sym("type_parameters"))])),
        ("type_parameters", prec(3, seq(vec![text("<"), repeat(sym("_bound")), text(">")]))),
        ("_bound", choice([symbols(&["_name", "number", "parenthesized", "bracketed", "view_type", "any_type", "_repeated"]), vec![alias(sym("type_parameters"), "type_arguments")], vec![prec(1, seq(vec![text("move"), text("fn")]))], one_of(&["const", "fn", ":", ",", ".", "->"]), ["+", "="].map(|o| alias(text(o), "operator")).to_vec()].concat())),
        ("_repeated", seq(vec![text("$"), choice(one_of(&["for", "if"])), repeat(sym("_head")), sym("block")])),
        ("law_declaration", right(2, seq(vec![text("law"), field("name", sym("identifier")), block()]))),
        ("test_declaration", right(-3, seq(vec![prec(3, seq(vec![text("test"), field("name", sym("string"))])), optional(seq(vec![sym("parenthesized"), repeat(sym("_head"))])), optional(block())]))),
        ("use_declaration", right(2, seq(vec![text("use"), field("path", sym("path")), optional(seq(vec![text("as"), field("name", name())]))]))),
        ("path", right(2, seq(vec![name(), repeat(seq(vec![text("."), name()])), optional(seq(vec![text("."), sym("block")]))]))),
        ("quantified", prec(2, seq(vec![text("any"), field("name", sym("identifier"))]))),
        ("by_clause", prec(2, seq(vec![as_text(sym("_by"), "by"), choice(vec![sym("call"), prec(-1, sym("identifier"))])]))),
        ("jump", prec(2, seq(vec![as_text(sym("_become"), "become"), choice(vec![sym("call"), prec(-1, choice(symbols(&["identifier", "type_identifier"])))])]))),
        ("like_clause", prec(2, seq(vec![as_text(sym("_like"), "like"), sym("identifier")]))),
        ("_when", token(prec(1, pattern("when[ \\t]+")))),
        ("_like", token(prec(1, pattern("like[ \\t]+")))),
        ("_become", token(prec(1, pattern("become[ \\t]+")))),
        ("_by", token(prec(1, pattern("by[ \\t]+")))),
        ("_out", token(prec(1, pattern("out[ \\t]+")))),
        ("from_clause", prec(2, seq(vec![as_text(sym("_from"), "from"), choice(symbols(&["identifier", "type_identifier", "parenthesized"]).into_iter().chain([alias(choice(one_of(&WORDS).into_iter().chain(symbols(&["_view", "_from"])).collect()), "identifier")]).collect())]))),
        ("_from", token(prec(1, pattern("from[ \\t]+")))),
        ("expect_clause", prec(2, seq(vec![as_text(sym("_expect"), "expect"), choice(expected)]))),
        ("_expect", token(prec(1, pattern("expect[ \\t]+")))),
        ("_last_dot", token(prec(1, pattern("\\.[ \\t]*\\n")))),
        ("once_type", prec(2, seq(vec![text("once"), text("fn")]))),
        ("static_type", prec(2, seq(vec![text("static"), text("fn")]))),
        ("view_type", prec(2, choice(vec![seq(vec![as_text(sym("_view"), "view"), choice(symbols(&["type_identifier", "identifier", "bracketed", "parenthesized", "any_type"]))]), seq(vec![text("view"), choice(symbols(&["type_identifier", "identifier", "any_type"]))])]))),
        ("_view", token(prec(1, pattern("view[ \\t]+")))),
        ("any_type", prec(2, seq(vec![text("any"), sym("type_identifier")]))),
        ("needs_clause", listed("needs", vec![sym("type_identifier"), text(","), sym("shared_type")])),
        ("shared_type", prec(2, seq(vec![as_text(sym("_shared"), "shared"), sym("type_identifier")]))),
        ("_shared", token(prec(1, pattern("shared[ \\t]+")))),
        ("fails_clause", listed("fails", vec![sym("type_identifier"), text(",")])),
        ("_decided", seq(vec![choice(one_of(&["match", "if"])), repeat(sym("_head")), sym("block")])),
        ("_otherwise", seq(vec![text("else"), choice(symbols(&["block", "_decided"]))])),
        ("_tested", right(1, seq(vec![text("is"), optional(choice(vec![sym("constructed"), seq(vec![sym("type_identifier"), optional(alias(sym("_fields"), "block"))])]))]))),
        ("_fields", seq(vec![as_text(immediate(prec(1, pattern("[ \\t]+\\{"))), "{"), repeat(sym("_element")), text("}")])),
        ("ensures_clause", right(-2, seq(vec![text("ensures"), repeat(sym("_head"))]))),
        ("attribute", right(2, seq(vec![text("@"), field("name", name()), optional(sym("parenthesized"))]))),
        ("macro_name", prec(2, seq(vec![field("name", sym("identifier")), immediate(prec(1, text("!")))]))),
        ("splice", prec(2, seq(vec![text("$"), choice(vec![name(), sym("parenthesized")])]))),
        ("call", prec(2, seq(vec![field("function", sym("identifier")), arguments()]))),
        ("constructed", prec(2, seq(vec![field("name", sym("type_identifier")), arguments()]))),
        ("member", prec(1, seq(vec![text("."), field("name", choice(vec![name(), alias(word_names(), "identifier"), sym("tuple_index")]))]))),
        ("method_call", prec(2, seq(vec![text("."), field("name", choice(vec![name(), alias(word_names(), "identifier")])), arguments()]))),
        ("block", list("{", "}")),
        ("parenthesized", list("(", ")")),
        ("_arguments", seq(vec![immediate(prec(1, text("("))), repeat(sym("_element")), text(")")])),
        ("bracketed", list("[", "]")),
        ("string", seq(vec![text("\""), repeat(choice(symbols(&["string_content", "escape_sequence", "interpolation", "_stray_brace"]))), immediate(text("\""))])),
        ("string_content", immediate(prec(1, pattern("[^\"\\\\{}]+")))),
        ("_stray_brace", immediate(text("}"))),
        ("interpolation", seq(vec![immediate(text("{")), repeat(sym("_code")), optional(sym("format")), text("}")])),
        ("format", token(prec(1, pattern(":[^}\"\\n]*")))),
        ("escape_sequence", immediate(prec(1, pattern("\\\\(x[0-9a-fA-F]?[0-9a-fA-F]?|u\\{[^}\"]*\\}|[^xu]|u|\\n)")))),
        ("byte_string", seq(vec![text("b\""), repeat(choice(vec![alias(sym("_byte_content"), "string_content"), sym("escape_sequence")])), immediate(text("\""))])),
        ("_byte_content", immediate(prec(1, pattern("[^\"\\\\]+")))),
        ("raw_string", token(choice(vec![
            pattern("r\"[^\"]*\""),
            pattern("r#\"([^\"]|\"+[^\"#])*\"+#"),
            pattern("r##\"([^\"]|\"+(#\"+)*([^\"#]|#[^\"#]))*\"+(#\"+)*##"),
        ]))),
        ("character", choice(vec![token(pattern("b?'[^'\\\\\\n]'")), seq(vec![sym("_quote"), sym("escape_sequence"), immediate(text("'"))])])),
        ("_quote", token(pattern("b?'"))),
        ("label", token(pattern("'[A-Za-z_][A-Za-z0-9_]*"))),
        ("number", token(choice(vec![pattern("0[xbo][A-Za-z0-9_]*"), pattern("[0-9][0-9_]*(\\.[0-9][0-9_]*)?([eE][+-]?[0-9][0-9_]*)?[A-Za-z0-9_]*")]))),
        ("tuple_index", immediate(prec(1, pattern("[0-9][A-Za-z0-9_]*")))),
        ("identifier", pattern("[a-z_][A-Za-z0-9_]*")),
        ("type_identifier", pattern("[A-Z][A-Za-z0-9_]*")),
        ("operator", choice(operators().into_iter().filter(|o| !SEPARATE.contains(o)).map(text).collect())),
        ("unknown", token(prec(-2, pattern("[^\\s\\w\"(){}\\[\\]]")))),
        ("line_comment", token(pattern("//[^\\n]*"))),
        ("block_comment", token(pattern("/\\*([^*]|\\*+[^*/])*\\*+/"))),
    ];
    for (name, _) in &rules {
        assert!(rules.iter().filter(|r| r.0 == *name).count() == 1, "`{name}` is written twice");
    }
    let rules = rules.drain(..).map(|(n, x)| (n.to_owned(), x)).collect();
    Json::object([
        ("$schema", "https://tree-sitter.github.io/tree-sitter/assets/schemas/grammar.schema.json".into()),
        ("name", "dream".into()),
        ("word", "identifier".into()),
        ("rules", Json::Object(rules)),
        ("extras", vec![pattern("\\s"), sym("line_comment"), sym("block_comment")].into()),
        ("conflicts", Json::List(vec![])),
        ("precedences", Json::List(vec![])),
        ("externals", Json::List(vec![])),
        ("inline", Json::List(vec![])),
        ("supertypes", Json::List(vec![])),
    ])
}
