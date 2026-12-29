use dream_base::{FxHashMap, Symbol};
use dream_base::similar::Closest;

pub const LONGEST: usize = 40;
const TAKEN: &[&str] = &["std", "main", "test", "tests", "self", "package", "dream"];
const KEYWORDS: &[&str] = &[
    "as", "assert", "assume", "become", "break", "by", "catch", "comptime", "const", "continue", "defer", "else", "ensures", "enum", "expect", "fail", "fails", "false", "fn", "for", "foreign", "from", "ghost", "if", "impl", "implies", "in", "invariant", "is",
    "law", "let", "linear", "loop", "macro", "match", "move", "mut", "needs", "old", "once", "provide", "pub", "quote", "requires", "return", "service", "struct", "trait", "true", "type", "use", "var", "view", "where", "while", "yield",
];

pub fn check(name: &str) -> Result<(), String> {
    let shape = name.starts_with(|c: char| c.is_ascii_lowercase()) && name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_') && !name.ends_with('_') && !name.contains("__");
    if !shape || name.len() > LONGEST {
        return Err(format!("`{}` is no name for a package: use small letters, digits and single `_`, beginning with a letter, at most {LONGEST}", name.escape_debug()));
    }
    if TAKEN.contains(&name) || KEYWORDS.contains(&name) {
        return Err(format!("a package cannot be called `{name}`: the name has a meaning in every program"));
    }
    Ok(())
}

pub fn check_module(module: &str) -> bool {
    let is_part = |p: &str| p.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && p.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    module.split('.').all(is_part)
}

fn at_a_glance(name: &str) -> String {
    let same = |c: char| match c {
        '0' => 'o',
        '1' | 'i' => 'l',
        '5' => 's',
        '2' => 'z',
        '8' => 'b',
        c => c,
    };
    let plain: String = name.chars().filter(|c| *c != '_').map(same).collect();
    plain.replace("rn", "m").replace("vv", "w").replace("cl", "d")
}

pub fn look_alike(a: &str, b: &str) -> bool {
    a != b && at_a_glance(a) == at_a_glance(b)
}

#[derive(Default)]
pub struct Seen<'a> {
    by_look: FxHashMap<String, Vec<&'a str>>,
}

impl<'a> Seen<'a> {
    pub fn one_like(&mut self, name: &'a str) -> Option<&'a str> {
        let alike = self.by_look.entry(at_a_glance(name)).or_default();
        let found = alike.iter().copied().find(|other| *other != name);
        alike.push(name);
        found
    }
}

pub fn two_alike<'a>(names: &[&'a str]) -> Option<(&'a str, &'a str)> {
    let mut seen = Seen::default();
    let mut found = None;
    for name in names.iter().rev() {
        if seen.one_like(name).is_some() {
            found = Some(*name);
        }
    }
    let first = found?;
    let mut after = names.iter().skip_while(|n| **n != first);
    after.find(|n| look_alike(first, n)).map(|second| (first, *second))
}

pub fn near<'a>(name: &str, known: impl IntoIterator<Item = &'a str>) -> Option<String> {
    let mut closest = Closest::new(name);
    let mut alike = None;
    for other in known.into_iter().filter(|o| *o != name) {
        if look_alike(name, other) {
            alike = Some(other.to_owned());
        }
        closest.offer(Symbol::intern(other));
    }
    alike.or_else(|| closest.get().map(|s| s.as_str().to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_plain() {
        for right in ["json", "json5", "a", "http_client", "x25519"] {
            assert_eq!(check(right), Ok(()));
        }
        let long = "a".repeat(LONGEST + 1);
        for wrong in ["", "std", "main", "Json", "json-parser", "jsоn", "5json", "_json", "json_", "a__b", "json.lexer", "json@1", "json#std", "../json", "fn", "a b", "a\n", &long] {
            assert!(check(wrong).is_err(), "{wrong}");
        }
        assert!(check_module("json.lexer") && !check_module("json..lexer") && !check_module("json.lexer@2") && !check_module(".json") && !check_module("json/lexer"));
    }

    #[test]
    fn names_that_look_alike_are_seen() {
        for (a, b) in [("json", "js0n"), ("html", "htm1"), ("modern", "modem"), ("http_client", "httpclient"), ("clock", "dock"), ("wide", "vvide")] {
            assert!(look_alike(a, b), "{a} {b}");
        }
        assert!(!look_alike("json", "json") && !look_alike("json", "yaml"));
        assert_eq!(two_alike(&["b", "json", "yaml", "json", "corn", "js_on", "com", "j50n"]), Some(("json", "js_on")));
        assert_eq!(two_alike(&["json", "yaml", "json"]), None);
        let mut seen = Seen::default();
        assert_eq!(["json", "json", "corn", "js0n", "j_son", "com"].map(|n| seen.one_like(n)), [None, None, None, Some("json"), Some("json"), Some("corn")]);
        assert_eq!(near("actr", ["actor", "html"]), Some("actor".into()));
        assert_eq!(near("zebra", ["actor", "html"]), None);
    }
}
