use std::collections::{BTreeMap, BTreeSet};

const KEYWORDS: &str = "arguments as async await break case catch class const constructor continue default delete do else export extends false finally for from function get if import in instanceof let new null of return set static super switch this throw true try typeof undefined var void while with yield";
const OF_THE_PAGE: &str = "AbortController Array ArrayBuffer AudioContext BigInt BigInt64Array BigUint64Array DataView Date Error Float32Array Float64Array GPUBuffer GPUTexture ImageData Infinity Int16Array Int32Array Int8Array JSON Map Math Number Object Promise RTCPeerConnection RangeError ResizeObserver Response Set String TextDecoder TextEncoder URL Uint16Array Uint32Array Uint8Array Uint8ClampedArray WebAssembly WebSocket WebTransport addEventListener clearTimeout console crypto document fetch globalThis localStorage location name navigator performance queueMicrotask requestAnimationFrame screen setTimeout";
const LONG_SIGNS: [&str; 33] = [
    ">>>=", "...", "===", "!==", ">>>", "<<=", ">>=", "**=", "??=", "||=", "&&=", "**", "=>", "?.", "??", "||", "&&", "==", "!=", "<=", ">=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<", ">>", "++", "--",
];

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Word,
    Number,
    Text,
    Sign,
}

#[derive(Clone, Copy, PartialEq)]
enum Brace {
    Block,
    Object,
    Class,
    Other,
}

#[derive(Clone, Copy, PartialEq)]
enum Role {
    Variable,
    Property,
    Both,
}

struct Token<'a> {
    kind: Kind,
    text: &'a str,
    begins_line: bool,
}

struct Code<'a> {
    all: Vec<Token<'a>>,
    partner: Vec<usize>,
    around: Vec<usize>,
    braces: Vec<Brace>,
}

fn is_of_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$'
}

fn end_of_template(rest: &str, from: usize) -> usize {
    let bytes = rest.as_bytes();
    let mut i = from;
    loop {
        match bytes[i] {
            b'\\' => i += 2,
            b'`' => return i + 1,
            b'$' if bytes[i + 1] == b'{' => return i + 2,
            _ => i += 1,
        }
    }
}

fn end_of_expression(rest: &str) -> usize {
    let bytes = rest.as_bytes();
    let (mut i, mut is_in_set) = (1, false);
    while is_in_set || bytes[i] != b'/' {
        is_in_set = bytes[i] == b'[' || is_in_set && bytes[i] != b']';
        i += 1 + (bytes[i] == b'\\') as usize;
    }
    i + 1 + rest[i + 1..].find(|c| !is_of_word(c)).unwrap_or(0)
}

fn tokens(code: &str) -> Vec<Token<'_>> {
    let (mut all, mut at, mut begins_line): (Vec<Token>, usize, bool) = (vec![], 0, true);
    let (mut deep, mut holes) = (0usize, vec![]);
    while let Some(c) = code[at..].chars().next() {
        let rest = &code[at..];
        if c.is_whitespace() {
            begins_line |= c == '\n';
            at += c.len_utf8();
            continue;
        }
        let (kind, len) = if c.is_ascii_digit() {
            let count = rest.char_indices().take_while(|(i, c)| is_of_word(*c) || *c == '.' && rest[i + 1..].starts_with(|n: char| n.is_ascii_digit())).count();
            (Kind::Number, count)
        } else if is_of_word(c) {
            (Kind::Word, rest.find(|c| !is_of_word(c)).unwrap_or(rest.len()))
        } else if c == '"' {
            let mut end = 1;
            while !rest[end..].starts_with('"') {
                end += if rest[end..].starts_with('\\') { 2 } else { rest[end..].chars().next().map_or(1, char::len_utf8) };
            }
            (Kind::Text, end + 1)
        } else if c == '/' && all.last().is_none_or(|t| t.kind == Kind::Sign && !matches!(t.text, ")" | "]" | "}") || t.text == "return") {
            (Kind::Text, end_of_expression(rest))
        } else if c == '`' || c == '}' && holes.last() == Some(&deep) {
            if c == '}' {
                holes.pop();
            }
            let end = end_of_template(rest, 1);
            if rest[..end].ends_with("${") {
                holes.push(deep);
            }
            (Kind::Text, end)
        } else {
            deep = if c == '{' { deep + 1 } else { deep - (c == '}') as usize };
            (Kind::Sign, LONG_SIGNS.iter().find(|s| rest.starts_with(**s)).map_or(c.len_utf8(), |s| s.len()))
        };
        all.push(Token { kind, text: &rest[..len], begins_line });
        begins_line = false;
        at += len;
    }
    all
}

impl<'a> Code<'a> {
    fn of(text: &'a str) -> Code<'a> {
        let all = tokens(text);
        let count = all.len();
        let mut code = Code { all, partner: vec![usize::MAX; count], around: vec![usize::MAX; count], braces: vec![Brace::Other; count] };
        let mut open: Vec<usize> = vec![];
        for i in 0..count {
            let (kind, text) = (code.all[i].kind, code.all[i].text);
            let is_hole = kind == Kind::Text && text.ends_with("${");
            let closes = kind == Kind::Sign && matches!(text, ")" | "]" | "}") || kind == Kind::Text && text.starts_with('}');
            if closes && let Some(from) = open.pop() {
                code.partner[from] = i;
                code.partner[i] = from;
            }
            code.around[i] = open.last().copied().unwrap_or(usize::MAX);
            if kind == Kind::Sign && matches!(text, "(" | "[" | "{") || is_hole {
                if text == "{" {
                    code.braces[i] = code.brace(i);
                }
                open.push(i);
            }
        }
        code
    }
    fn is(&self, i: usize, text: &str) -> bool {
        self.all.get(i).is_some_and(|t| t.text == text)
    }
    fn is_word(&self, i: usize) -> bool {
        self.all.get(i).is_some_and(|t| t.kind == Kind::Word)
    }
    fn brace(&self, i: usize) -> Brace {
        if i == 0 {
            return Brace::Block;
        }
        if self.is_word(i - 1) && i > 1 && (self.is(i - 2, "class") || self.is(i - 2, "extends")) {
            return Brace::Class;
        }
        let begins_with_case = || {
            let first = (0..i).rev().find(|k| self.all[*k].begins_line).unwrap_or(0);
            self.is(first, "case") || self.is(first, "default")
        };
        match self.all[i - 1].text {
            ")" | "=>" | "else" | "try" | "finally" | "do" | "catch" | ";" | "{" | "}" => Brace::Block,
            ":" if begins_with_case() => Brace::Block,
            _ => Brace::Object,
        }
    }
    fn role(&self, i: usize) -> Role {
        let holder = self.around[i];
        let brace = if holder == usize::MAX { Brace::Block } else { self.braces[holder] };
        if i > 0 && (self.is(i - 1, ".") || self.is(i - 1, "?.")) {
            return Role::Property;
        }
        let begins = |k: usize| match brace {
            Brace::Object => self.is(k - 1, "{") || self.is(k - 1, ","),
            Brace::Class => self.all[k].begins_line || self.is(k - 1, "{") || self.is(k - 1, "}"),
            _ => false,
        };
        let is_second = i > 1 && ["async", "get", "set", "static", "*"].contains(&self.all[i - 1].text) && begins(i - 1);
        if i == 0 || !begins(i) && !is_second {
            return Role::Variable;
        }
        match self.all.get(i + 1).map_or("", |t| t.text) {
            "," | "}" | "=" if brace == Brace::Object => Role::Both,
            _ => Role::Property,
        }
    }
    fn after_expression(&self, from: usize) -> usize {
        let mut i = from;
        while i < self.all.len() && !matches!(self.all[i].text, "," | ")" | "]" | "}" | ";") && !(i > from && self.all[i].begins_line) {
            i = if self.partner[i] != usize::MAX && self.partner[i] > i { self.partner[i] + 1 } else { i + 1 };
        }
        i
    }
    fn pattern(&self, at: usize, out: &mut BTreeSet<&'a str>) -> usize {
        if self.is(at, "...") {
            return self.pattern(at + 1, out);
        }
        if self.is(at, "[") || self.is(at, "{") {
            self.patterns(at, out);
            return self.partner[at] + 1;
        }
        if self.is_word(at) {
            out.insert(self.all[at].text);
        }
        at + 1
    }
    fn patterns(&self, open: usize, out: &mut BTreeSet<&'a str>) {
        let end = self.partner[open];
        let mut i = open + 1;
        while i < end {
            if self.is(i, ",") {
                i += 1;
                continue;
            }
            let is_renamed = self.is(open, "{") && self.is(i + 1, ":");
            i = self.pattern(if is_renamed { i + 2 } else { i }, out);
            while i < end && !self.is(i, ",") {
                i = if self.partner[i] != usize::MAX && self.partner[i] > i { self.partner[i] + 1 } else { i + 1 };
            }
        }
    }
    fn declared(&self) -> BTreeSet<&'a str> {
        let (mut all, mut fixed) = (BTreeSet::new(), BTreeSet::new());
        for i in 0..self.all.len() {
            let (kind, text) = (self.all[i].kind, self.all[i].text);
            let is_exported = || i > 0 && (self.is(i - 1, "export") || i > 1 && self.is(i - 1, "async") && self.is(i - 2, "export"));
            if kind == Kind::Word && matches!(text, "const" | "let") {
                let mut at = i + 1;
                loop {
                    at = self.pattern(at, if is_exported() { &mut fixed } else { &mut all });
                    if self.is(at, "=") {
                        at = self.after_expression(at + 1);
                    }
                    if !self.is(at, ",") {
                        break;
                    }
                    at += 1;
                }
            } else if kind == Kind::Word && matches!(text, "class" | "function") && self.is_word(i + 1) && self.role(i) == Role::Variable {
                (if is_exported() { &mut fixed } else { &mut all }).insert(self.all[i + 1].text);
            } else if kind == Kind::Sign && text == "=>" {
                if self.is(i - 1, ")") { self.patterns(self.partner[i - 1], &mut all) } else { _ = self.pattern(i - 1, &mut all) }
            } else if kind == Kind::Sign && text == ")" && self.is(i + 1, "{") {
                let open = self.partner[i];
                if open > 0 && !["if", "while", "switch", "for"].contains(&self.all[open - 1].text) {
                    self.patterns(open, &mut all);
                }
            }
        }
        let known: BTreeSet<&str> = KEYWORDS.split(' ').chain(OF_THE_PAGE.split(' ')).collect();
        all.into_iter().filter(|name| !fixed.contains(name) && !known.contains(name)).collect()
    }
    fn uses(&self) -> impl Iterator<Item = (usize, Role)> {
        (0..self.all.len()).filter(|i| self.is_word(*i)).map(|i| (i, self.role(i))).filter(|(_, role)| *role != Role::Property)
    }
    fn numbers(&self) -> (BTreeMap<&'a str, &'a str>, BTreeSet<usize>) {
        let (mut lists, mut times): (Vec<(usize, Vec<(usize, usize)>)>, BTreeMap<&str, usize>) = (vec![], BTreeMap::new());
        for i in (0..self.all.len()).filter(|i| self.is_word(*i) && self.is(*i, "const") && (*i == 0 || !self.is(i - 1, "export"))) {
            let (mut list, mut at) = (vec![], i + 1);
            while self.is_word(at) && self.is(at + 1, "=") {
                let end = self.after_expression(at + 2);
                *times.entry(self.all[at].text).or_default() += 1;
                list.push((at, end));
                at = end + 1;
                if !self.is(end, ",") {
                    lists.push((i, std::mem::take(&mut list)));
                    break;
                }
            }
        }
        let is_constant = |name: &str| name.starts_with(|c: char| c.is_ascii_uppercase()) && !name.contains(|c: char| c.is_ascii_lowercase());
        let is_number = |(at, end): (usize, usize)| end == at + 3 && self.all[at + 2].kind == Kind::Number && is_constant(self.all[at].text) && times[self.all[at].text] == 1;
        let (mut values, mut gone) = (BTreeMap::new(), BTreeSet::new());
        for (from, list) in lists {
            let count = list.iter().filter(|d| is_number(**d)).count();
            for (at, end) in list.iter().copied().filter(|d| is_number(*d)) {
                values.insert(self.all[at].text, self.all[at + 2].text);
                gone.extend(at..end);
                gone.insert(if gone.contains(&(at - 1)) || at == from + 1 { end } else { at - 1 });
            }
            if count == list.len() {
                gone.insert(from);
            }
            let after = list[list.len() - 1].1;
            if !self.is(after, ",") {
                gone.remove(&after);
            }
        }
        (values, gone)
    }
    fn short_names(&self, numbers: &BTreeMap<&str, &str>) -> BTreeMap<&'a str, String> {
        const FIRST: &str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$";
        let declared = self.declared();
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        self.uses().for_each(|(i, _)| *counts.entry(self.all[i].text).or_default() += 1);
        let is_renamed = |name: &str| declared.contains(name) && name.len() > 2;
        let taken: BTreeSet<&str> = counts.keys().copied().filter(|name| !is_renamed(name)).chain(KEYWORDS.split(' ')).collect();
        let mut long: Vec<(&str, usize)> = counts.iter().map(|(name, count)| (*name, *count)).filter(|(name, _)| is_renamed(name) && !numbers.contains_key(name)).collect();
        long.sort_by_key(|(name, count)| (std::cmp::Reverse(*count), *name));
        let ones = FIRST.chars().map(String::from);
        let twos = FIRST.chars().flat_map(|a| FIRST.chars().map(move |b| format!("{a}{b}")));
        let threes = FIRST.chars().flat_map(|a| FIRST.chars().flat_map(move |b| FIRST.chars().map(move |c| format!("{a}{b}{c}"))));
        let fresh = ones.chain(twos).chain(threes).filter(|name| !taken.contains(&name[..]));
        long.into_iter().map(|(name, _)| name).zip(fresh).collect()
    }
}

fn needs_space(before: &str, after: &str) -> bool {
    let (Some(a), Some(b)) = (before.chars().last(), after.chars().next()) else { return false };
    is_of_word(a) && is_of_word(b) || a == b && (a == '+' || a == '-')
}

pub fn write(text: &str) -> String {
    let code = Code::of(text);
    let (numbers, gone) = code.numbers();
    let names = code.short_names(&numbers);
    let mut out = String::with_capacity(text.len());
    let (mut before, mut begins_line) = (None, false);
    for (i, token) in code.all.iter().enumerate() {
        begins_line |= token.begins_line;
        if gone.contains(&i) {
            continue;
        }
        if let Some(before) = before.replace(token) {
            let goes_on = before.kind == Kind::Sign && !matches!(before.text, ")" | "]" | "}" | "++" | "--");
            let ends = token.kind == Kind::Sign && matches!(token.text, "}" | ")" | "]" | "," | "." | "?." | "?" | ":");
            if begins_line && !goes_on && !ends {
                out.push('\n');
            } else if needs_space(before.text, token.text) {
                out.push(' ');
            }
        }
        begins_line = false;
        let short = numbers.get(token.text).copied().or_else(|| names.get(token.text).map(|n| &n[..]));
        match short.filter(|_| token.kind == Kind::Word) {
            Some(name) => match code.role(i) {
                Role::Variable => out.push_str(name),
                Role::Property => out.push_str(token.text),
                Role::Both => out.extend([token.text, ":", name]),
            },
            None => out.push_str(token.text),
        }
    }
    out.push('\n');
    out
}

#[cfg(test)]
pub fn free_names(text: &str, given: &[&str]) -> BTreeSet<String> {
    let code = Code::of(text);
    let declared = code.declared();
    let known: BTreeSet<&str> = OF_THE_PAGE.split(' ').chain(KEYWORDS.split(' ')).chain(given.iter().copied()).collect();
    code.uses().map(|(i, _)| code.all[i].text).filter(|n| !declared.contains(n) && !known.contains(n)).map(str::to_owned).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_name_that_the_loader_takes_from_the_page_is_known() {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/src/web/loader");
        let all: String = std::fs::read_dir(folder).unwrap().map(|f| std::fs::read_to_string(f.unwrap().path()).unwrap()).collect();
        let free = free_names(&all, &["ASKED", "Failure", "MOST_QUIET", "PIECES", "Panic", "exported", "pages", "start"]);
        assert!(free.is_empty(), "{free:?}");
        assert!(Code::of(&all).declared().len() > 400);
    }

    #[test]
    fn names_grow_short_and_what_a_page_offers_keeps_its_name() {
        let is = |from: &str, to: &str| assert_eq!(write(from), format!("{to}\n"));
        is("const first = 1, second = first + +first\nconsole.log(first - -second, second)", "const a=1,b=a+ +a\nconsole.log(a- -b,b)");
        is("const made = { size: 4, count, text }, { count: other, size = made } = made", "const a={size:4,count,text},{count:b,size:c=a}=a");
        is("const shown = value => `${value + `${shown}`} value`\nexport class Panic extends Error {}", "const a=b=>`${b+`${a}`} value`\nexport class Panic extends Error{}");
        is("class Held {\n  value = 1\n  look(value) {\n    return this.value + value\n  }\n}\nconst a = new Held()", "class b{value=1\nlook(c){return this.value+c}}\nconst a=new b()");
        is("const f = async ({ size, ...rest }, [one, , two = size]) => {\n  switch (one) {\n    case two: {\n      return { rest, one: two }\n    }\n  }\n}", "const f=async({size:d,...c},[b,,a=d])=>{switch(b){case a:{return{rest:c,one:a}}}}");
        is("const text = given.filter(x => !/^([/a]\\/b|text)$/g.test(x)).length / 2 / 3", "const a=given.filter(x=>!/^([/a]\\/b|text)$/g.test(x)).length/2/3");
        is("const FIRST = 1, SECOND = 0x20, OTHERS = [FIRST, SECOND], LAST = 4\nconst ONE = 1, TWO = 2\nconst made = { ONE, TWO: OTHERS[TWO] - LAST }.TWO", "const a=[1,0x20]\nconst b={ONE:1,TWO:a[2]-4}.TWO");
        is("const f = () => {\n  const MOST = 1\n  return MOST\n}, g = () => {\n  const MOST = 2, a = 3, LEAST = 4\n  return MOST + a - -LEAST\n}\nexport const COUNT = 3", "const f=()=>{const b=1\nreturn b},g=()=>{const b=2,a=3\nreturn b+a- -4}\nexport const COUNT=3");
        is("const screened = 1\nfor (const name of names) screened.name = name", "const a=1\nfor(const name of names)a.name=name");
    }
}
