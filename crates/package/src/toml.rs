use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Text(String),
    List(Vec<(usize, Value)>),
    Table(Vec<Entry>),
    Flag(bool),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub key: String,
    pub value: Value,
    pub line: usize,
    pub last_line: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    pub name: String,
    pub repeats: bool,
    pub entries: Vec<Entry>,
    pub line: usize,
    pub last_line: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mistake {
    pub line: usize,
    pub text: String,
}
impl Mistake {
    pub fn at(line: usize, text: impl Into<String>) -> Mistake {
        Mistake { line, text: text.into() }
    }
    pub fn within(self, file: &std::path::Path) -> String {
        format!("{}:{}: {}", file.display(), self.line, self.text)
    }
}
impl fmt::Display for Mistake {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.text)
    }
}

const DEEPEST: usize = 8;

struct Reader<'t> {
    text: &'t str,
    at: usize,
    line: usize,
}

pub fn parse(text: &str) -> Result<Vec<Section>, Mistake> {
    let mut r = Reader { text: text.strip_prefix('\u{feff}').unwrap_or(text), at: 0, line: 1 };
    let mut sections = vec![Section { name: String::new(), repeats: false, entries: vec![], line: 1, last_line: 1 }];
    loop {
        r.skip(true);
        let line = r.line;
        let Some(c) = r.peek() else { return Ok(sections) };
        if c == '[' {
            r.next();
            let repeats = r.eat('[');
            let name = r.key()?;
            if !r.eat(']') || repeats && !r.eat(']') {
                return Err(Mistake::at(line, format!("`[{name}` is not closed: write `{}`", if repeats { format!("[[{name}]]") } else { format!("[{name}]") })));
            }
            r.end_of_line()?;
            if let Some(before) = sections.iter().find(|s| s.name == name && !(repeats && s.repeats)) {
                return Err(Mistake::at(line, format!("`[{name}]` was already opened on line {}", before.line)));
            }
            sections.push(Section { name, repeats, entries: vec![], line, last_line: line });
            continue;
        }
        let entry = r.entry(0)?;
        r.end_of_line()?;
        let section = sections.last_mut().unwrap();
        if let Some(before) = section.entries.iter().find(|e| e.key == entry.key) {
            return Err(Mistake::at(entry.line, format!("`{}` was already given on line {}", entry.key, before.line)));
        }
        section.last_line = entry.last_line;
        section.entries.push(entry);
    }
}

impl Reader<'_> {
    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }
    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        self.line += (c == '\n') as usize;
        Some(c)
    }
    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        if found {
            self.next();
        }
        found
    }
    fn skip(&mut self, lines: bool) {
        while let Some(c) = self.peek() {
            match c {
                ' ' | '\t' | '\r' => _ = self.next(),
                '\n' if lines => _ = self.next(),
                '#' => while self.peek().is_some_and(|c| c != '\n') {
                    self.next();
                },
                _ => return,
            }
        }
    }
    fn end_of_line(&mut self) -> Result<(), Mistake> {
        self.skip(false);
        match self.peek() {
            None | Some('\n') => Ok(()),
            Some(c) => Err(Mistake::at(self.line, format!("`{}` was not expected here: one entry stands on a line", c.escape_debug()))),
        }
    }
    fn key(&mut self) -> Result<String, Mistake> {
        self.skip(false);
        if self.peek() == Some('"') {
            return self.string();
        }
        let from = self.at;
        while self.peek().is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.')) {
            self.next();
        }
        let key = self.text[from..self.at].to_owned();
        if key.is_empty() {
            let found = self.peek().map_or("the end of the file".into(), |c| format!("`{}`", c.escape_debug()));
            return Err(Mistake::at(self.line, format!("expected a name, found {found}")));
        }
        self.skip(false);
        Ok(key)
    }
    fn entry(&mut self, depth: usize) -> Result<Entry, Mistake> {
        let line = self.line;
        let key = self.key()?;
        if !self.eat('=') {
            return Err(Mistake::at(line, format!("`{key}` has no value: write `{key} = ..`")));
        }
        self.skip(false);
        let value = self.value(depth)?;
        Ok(Entry { key, value, line, last_line: self.line })
    }
    fn string(&mut self) -> Result<String, Mistake> {
        let line = self.line;
        let quote = self.next().unwrap();
        let mut out = String::new();
        loop {
            match self.next() {
                None | Some('\n') => return Err(Mistake::at(line, "the text has no closing quote on this line")),
                Some(c) if c == quote => return Ok(out),
                Some('\\') if quote == '"' => match self.next() {
                    Some(c @ ('"' | '\\')) => out.push(c),
                    Some('n') => out.push('\n'),
                    Some('t') => out.push('\t'),
                    _ => return Err(Mistake::at(line, "after `\\` in a text only `\"`, `\\`, `n` and `t` have a meaning")),
                },
                Some(c) => out.push(c),
            }
        }
    }
    fn value(&mut self, depth: usize) -> Result<Value, Mistake> {
        let line = self.line;
        if depth > DEEPEST {
            return Err(Mistake::at(line, "the values are nested too deeply"));
        }
        match self.peek() {
            Some('"' | '\'') => {
                if self.text[self.at..].starts_with("\"\"\"") || self.text[self.at..].starts_with("'''") {
                    return Err(Mistake::at(line, "texts over several lines are not known here"));
                }
                self.string().map(Value::Text)
            }
            Some('[') => {
                self.next();
                let mut all = vec![];
                loop {
                    self.skip(true);
                    if self.eat(']') {
                        return Ok(Value::List(all));
                    }
                    let at = self.line;
                    all.push((at, self.value(depth + 1)?));
                    self.skip(true);
                    if !self.eat(',') && self.peek() != Some(']') {
                        return Err(Mistake::at(self.line, "expected `,` or `]` in the list"));
                    }
                }
            }
            Some('{') => {
                self.next();
                let mut all: Vec<Entry> = vec![];
                loop {
                    self.skip(true);
                    if self.eat('}') {
                        return Ok(Value::Table(all));
                    }
                    let entry = self.entry(depth + 1)?;
                    if all.iter().any(|e| e.key == entry.key) {
                        return Err(Mistake::at(entry.line, format!("`{}` is given twice", entry.key)));
                    }
                    all.push(entry);
                    self.skip(true);
                    if !self.eat(',') && self.peek() != Some('}') {
                        return Err(Mistake::at(self.line, "expected `,` or `}`"));
                    }
                }
            }
            _ => {
                let from = self.at;
                while self.peek().is_some_and(|c| !c.is_whitespace() && !matches!(c, ',' | ']' | '}' | '#')) {
                    self.next();
                }
                match &self.text[from..self.at] {
                    "true" => Ok(Value::Flag(true)),
                    "false" => Ok(Value::Flag(false)),
                    "" => Err(Mistake::at(line, "expected a value: a text in quotes, a list or a table")),
                    word => Err(Mistake::at(line, format!("`{word}` must stand in quotes: `\"{word}\"`"))),
                }
            }
        }
    }
}

pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            c => out.push(c),
        }
    }
    out + "\""
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_a_description_needs() {
        let text = "[package]\nname = \"web\"\npublic = [\n    \"web\",\n    'web.routes',\n]\n\n[dependencies]\njson = { path = \"../json\" }\nhtml = \"1.0.0\"\n";
        let all = parse(text).unwrap();
        assert_eq!(all.iter().map(|s| (&s.name[..], s.line, s.last_line)).collect::<Vec<_>>(), [("", 1, 1), ("package", 1, 6), ("dependencies", 8, 10)]);
        assert_eq!(all[1].entries[1].value, Value::List(vec![(4, Value::Text("web".into())), (5, Value::Text("web.routes".into()))]));
        assert!(matches!(&all[2].entries[0].value, Value::Table(t) if t[0].key == "path" && t[0].value == Value::Text("../json".into())));
        assert_eq!(parse(&format!("a = {}", quoted("x\"\\\n\ty"))).unwrap()[0].entries[0].value, Value::Text("x\"\\\n\ty".into()));
    }

    #[test]
    fn mistakes_name_the_line_and_the_repair() {
        for (text, line, says) in [
            ("a = 1.0.0", 1, "`\"1.0.0\"`"),
            ("\na\n", 2, "`a = ..`"),
            ("a = \"x\nb = \"y\"", 1, "closing quote"),
            ("a = \"x\" b = \"y\"", 1, "one entry"),
            ("[a\nb = \"x\"", 1, "`[a]`"),
            ("a = \"1\"\na = \"2\"", 2, "line 1"),
            ("[a]\n[a]", 2, "line 1"),
            ("a = [\"x\" \"y\"]", 1, "`,` or `]`"),
            ("a = { b = \"x\"", 1, "`,` or `}`"),
            ("a =", 1, "expected a value"),
            ("= \"x\"", 1, "expected a name"),
            ("a = \"\\x\"", 1, "after `\\`"),
        ] {
            let e = parse(text).unwrap_err();
            assert!(e.line == line && e.text.contains(says), "{text:?}: {e}");
        }
        assert!(parse(&format!("a = {}", "[".repeat(100_000))).unwrap_err().text.contains("deeply"));
    }
}
