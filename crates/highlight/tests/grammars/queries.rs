use crate::words::{keywords_of, primitives};
use dream_base::json::Json;
use dream_highlight::Class::{self, *};

pub struct Row {
    pub parent: &'static str,
    pub field: &'static str,
    pub node: &'static str,
    pub words: Words,
    pub class: Class,
}
pub enum Words {
    Any,
    These(Vec<&'static str>),
    Constants,
}

const DECLARED: [(&str, Class); 11] = [
    ("function_declaration", Function),
    ("variable_declaration", Function),
    ("struct_declaration", Type),
    ("enum_declaration", Type),
    ("union_declaration", Type),
    ("type_declaration", Type),
    ("trait_declaration", Trait),
    ("service_declaration", Effect),
    ("macro_declaration", Macro),
    ("const_declaration", Constant),
    ("law_declaration", Function),
];
const INSIDE: [(&str, Class); 4] = [
    ("(enum_declaration body: (block (type_identifier) @CAPTURE))", Variant),
    ("(function_declaration (parenthesized (labeled name: (identifier) @CAPTURE)))", Parameter),
    ("(source_file [\"let\" \"var\"] . (labeled name: (identifier) @CAPTURE))", Variable),
    ("(block [\"let\" \"var\"] . (labeled name: (identifier) @CAPTURE))", Variable),
];
const NAMES: [&str; 2] = ["identifier", "type_identifier"];

pub fn rows() -> Vec<Row> {
    let row = |node, class| Row { parent: "", field: "", node, words: Words::Any, class };
    let within = |parent, field, node, class| Row { parent, field, node, words: Words::Any, class };
    let these = |node, words: Vec<&'static str>, class| Row { parent: "", field: "", node, words: Words::These(words), class };
    let mut out = vec![
        row("identifier", Variable),
        row("type_identifier", Type),
        Row { parent: "", field: "", node: "type_identifier", words: Words::Constants, class: Constant },
        these("type_identifier", primitives().into_iter().filter(|p| p.starts_with(char::is_uppercase)).collect(), Primitive),
        these("identifier", primitives().into_iter().filter(|p| p.starts_with(char::is_lowercase)).collect(), Primitive),
        these("type_identifier", vec!["Some", "None", "Ok", "Err"], Variant),
        these("identifier", vec!["self"], Receiver),
        within("constructed", "name", "type_identifier", Variant),
        within("call", "function", "identifier", Function),
        Row { parent: "ensures_clause", field: "", node: "identifier", words: Words::These(vec!["result"]), class: Contract },
        within("character", "", "'", Char),
        within("needs_clause", "", "type_identifier", Effect),
        within("fails_clause", "", "type_identifier", Error),
        within("path", "", "identifier", Module),
        within("labeled", "name", "identifier", Field),
        within("quantified", "name", "identifier", Variable),
        within("attribute", "name", "identifier", Attribute),
        within("macro_name", "name", "identifier", Macro),
        within("macro_name", "", "!", Macro),
        within("splice", "", "$", Interpolation),
        within("member", "name", "identifier", Field),
        within("member", "name", "type_identifier", Type),
        within("member", "name", "tuple_index", Field),
        within("method_call", "name", "identifier", Method),
        within("method_call", "name", "type_identifier", Variant),
    ];
    let grammar = crate::tree_sitter::grammar();
    let rules = grammar.get("rules");
    for (parent, class) in DECLARED {
        out.extend(NAMES.iter().filter(|n| can_hold(rules, parent, "name", n)).map(|n| within(parent, "name", n, class)));
    }
    for class in [Keyword, Contract, Literal] {
        out.extend(keywords_of(class).into_iter().map(|k| row(k, class)));
    }
    out.extend([
        row("law", Contract),
        row("any", Contract),
        within("any_type", "", "any", Keyword),
        row("by", Contract),
        row("from", Keyword),
        row("shared", Keyword),
        row("expect", Keyword),
        row("test", Keyword),
        row("linear", Keyword),
        row("once", Keyword),
        row("static", Keyword),
        row("become", Keyword),
        row("like", Keyword),
        row("view", Keyword),
        row("foreign", Keyword),
        row("union", Keyword),
        row("out", Keyword),
        row("when", Keyword),
        row("assembly", Keyword),
        within("out_parameter", "name", "identifier", Parameter),
        row("string", String),
        row("string_content", String),
        within("string", "", "\"", String),
        within("byte_string", "", "\"", String),
        within("byte_string", "", "b\"", String),
        row("raw_string", String),
        row("character", Char),
        row("escape_sequence", Escape),
        within("interpolation", "", "{", Interpolation),
        within("interpolation", "", "}", Interpolation),
        row("format", Format),
        row("number", Number),
        row("label", Label),
        row("@", Attribute),
        row("$", Interpolation),
        row("line_comment", Comment),
        row("block_comment", Comment),
    ]);
    out.extend(crate::words::operators().into_iter().filter(|o| !matches!(*o, ",")).map(|o| row(o, Operator)));
    out.push(row("://", Punctuation));
    out.extend([",", ";", ":", ".", "(", ")", "[", "]", "{", "}"].map(|p| row(p, Punctuation)));
    out
}

fn can_hold(rules: &Json, parent: &str, field: &str, node: &str) -> bool {
    fn holds(rules: &Json, rule: &Json, field: &str, node: &str) -> bool {
        let inner = |field| holds(rules, rule.get("content"), field, node);
        let name = rule.get("name").text().unwrap_or("");
        match rule.get("type").text().unwrap_or("") {
            "SYMBOL" if name.starts_with('_') => holds(rules, rules.get(name), field, node),
            "SYMBOL" => field.is_empty() && name == node,
            "STRING" | "ALIAS" => field.is_empty() && rule.get("value").text() == Some(node),
            "FIELD" => inner(if name == field { "" } else { field }),
            _ => rule.get("members").list().iter().any(|m| holds(rules, m, field, node)) || !rule.get("content").is_null() && inner(field),
        }
    }
    holds(rules, rules.get(parent), field, node)
}

#[test]
fn every_row_can_match() {
    let grammar = crate::tree_sitter::grammar();
    let rules = grammar.get("rules");
    let never: Vec<_> = rows().iter().filter(|r| !r.parent.is_empty() && !can_hold(rules, r.parent, r.field, r.node)).map(|r| format!("({} {}: {})", r.parent, r.field, r.node)).collect();
    assert!(never.is_empty(), "an editor refuses the whole file for {}", never.join(", "));
}

fn is_named(rules: &Json, node: &str) -> bool {
    fn aliased(rule: &Json, node: &str) -> bool {
        match rule {
            Json::Object(fields) => {
                let here = rule.get("type").text() == Some("ALIAS") && *rule.get("named") == Json::Bool(true) && rule.get("value").text() == Some(node);
                here || fields.iter().any(|f| aliased(&f.1, node))
            }
            Json::List(items) => items.iter().any(|x| aliased(x, node)),
            _ => false,
        }
    }
    !rules.get(node).is_null() || aliased(rules, node)
}

#[test]
fn every_node_that_is_asked_for_has_a_name_in_the_grammar() {
    let grammar = crate::tree_sitter::grammar();
    for editor in [Editor::Standard, Editor::Zed, Editor::Helix] {
        for line in highlights(editor).lines() {
            let plain: std::string::String = line.split('"').step_by(2).collect::<Vec<_>>().join(" ");
            for part in plain.split('(').skip(1) {
                let node: std::string::String = part.chars().take_while(|c| c.is_ascii_lowercase() || *c == '_').collect();
                assert!(node.is_empty() || is_named(grammar.get("rules"), &node), "an editor refuses the whole file for ({node}) in {line}");
            }
        }
    }
}

pub fn is_constant(text: &str) -> bool {
    text.len() > 1 && text.starts_with(|c: char| c.is_ascii_uppercase()) && !text.contains(|c: char| c.is_ascii_lowercase())
}

pub fn class_of(rows: &[Row], node: &str, parent: &str, field: &str, text: &str) -> Option<Class> {
    let fits = |r: &&Row| {
        r.node == node && (r.parent.is_empty() || r.parent == parent) && (r.field.is_empty() || r.field == field) && match &r.words {
            Words::Any => true,
            Words::These(list) => list.contains(&text),
            Words::Constants => is_constant(text),
        }
    };
    rows.iter().filter(fits).max_by_key(|r| !r.parent.is_empty()).map(|r| r.class)
}

#[derive(Clone, Copy, PartialEq)]
pub enum Editor {
    Standard,
    Zed,
    Helix,
}

impl Editor {
    fn capture(self, row: &Row) -> &'static str {
        if row.class == Punctuation && matches!(row.node, "(" | ")" | "[" | "]" | "{" | "}") {
            return "punctuation.bracket";
        }
        let standard = row.class.capture();
        let other = match self {
            Editor::Standard => return standard,
            Editor::Zed => [
                ("variable.member", "property"),
                ("character", "string"),
                ("module", "variable @namespace"),
                ("variable.builtin", "variable.special"),
                ("constructor", "constructor @variant"),
            ]
            .as_slice(),
            Editor::Helix => [
                ("variable.member", "variable.other.member"),
                ("character", "constant.character"),
                ("module", "namespace"),
                ("string.escape", "constant.character.escape"),
                ("number", "constant.numeric"),
                ("boolean", "constant.builtin.boolean"),
            ]
            .as_slice(),
        };
        other.iter().find(|o| o.0 == standard).map_or(standard, |o| o.1)
    }
}

fn quoted(text: &str) -> std::string::String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

pub fn highlights(editor: Editor) -> std::string::String {
    let mut rows = rows();
    rows.sort_by_key(|r| (!r.parent.is_empty(), !matches!(r.words, Words::Any)));
    let mut groups: Vec<(&Row, Vec<std::string::String>)> = vec![];
    for r in &rows {
        let node = if r.node.chars().all(|c| c.is_ascii_lowercase() || c == '_') && !is_word(r) { format!("({})", r.node) } else { quoted(r.node) };
        match groups.last_mut().filter(|(g, _)| matches!((&g.words, &r.words), (Words::Any, Words::Any)) && (g.parent, g.field, editor.capture(g)) == (r.parent, r.field, editor.capture(r))) {
            Some(g) => g.1.push(node),
            None => groups.push((r, vec![node])),
        }
    }
    let shown = |(r, nodes): &(&Row, Vec<std::string::String>)| {
        let nodes = if nodes.len() == 1 { nodes[0].clone() } else { format!("[{}]", nodes.join(" ")) };
        let capture = editor.capture(r);
        let field = if r.field.is_empty() { std::string::String::new() } else { format!("{}: ", r.field) };
        let main = if r.parent.is_empty() { format!("{nodes} @{capture}") } else { format!("({} {field}{nodes} @{capture})", r.parent) };
        let capture = capture.split(' ').next().unwrap();
        match &r.words {
            Words::Any => main + "\n",
            Words::These(list) if list.len() == 1 => format!("({main} (#eq? @{capture} {}))\n", quoted(list[0])),
            Words::These(list) => format!("({main} (#any-of? @{capture} {}))\n", list.iter().map(|w| quoted(w)).collect::<Vec<_>>().join(" ")),
            Words::Constants => format!("({main} (#match? @{capture} \"^[A-Z][A-Z0-9_]+$\"))\n"),
        }
    };
    groups.iter().map(shown).chain(INSIDE.iter().map(|(l, class)| format!("{}\n", l.replace("CAPTURE", editor.capture(&Row { parent: "", field: "", node: "", words: Words::Any, class: *class }))))).collect()
}

fn is_word(r: &Row) -> bool {
    !is_named(crate::tree_sitter::grammar().get("rules"), r.node) ||     r.parent.is_empty() && (crate::words::keywords().iter().any(|k| k.text() == r.node) || crate::words::contextual().contains(&r.node))
}
