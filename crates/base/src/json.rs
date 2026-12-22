use std::fmt::{self, Display, Write};

#[derive(Clone, Debug, PartialEq, Default)]
pub enum Json {
    #[default]
    Null,
    Bool(bool),
    Number(f64),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

const NULL: &Json = &Json::Null;
const MAX_DEPTH: u32 = 200;

pub struct Quoted<'a>(pub &'a str);
impl Display for Quoted<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_char('"')?;
        let mut plain = 0;
        for (i, c) in self.0.bytes().enumerate().filter(|(_, c)| *c < 0x20 || matches!(c, b'"' | b'\\')) {
            f.write_str(&self.0[plain..i])?;
            plain = i + 1;
            match c {
                b'\n' => f.write_str("\\n")?,
                b'\r' => f.write_str("\\r")?,
                b'\t' => f.write_str("\\t")?,
                b'"' | b'\\' => write!(f, "\\{}", c as char)?,
                _ => write!(f, "\\u{c:04x}")?,
            }
        }
        f.write_str(&self.0[plain..])?;
        f.write_char('"')
    }
}

impl Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Number(n) if n.is_finite() => write!(f, "{n}"),
            Json::Number(_) => f.write_str("null"),
            Json::Text(s) => Quoted(s).fmt(f),
            Json::List(items) => {
                f.write_char('[')?;
                for (i, x) in items.iter().enumerate() {
                    f.write_str(if i > 0 { "," } else { "" })?;
                    x.fmt(f)?;
                }
                f.write_char(']')
            }
            Json::Object(fields) => {
                f.write_char('{')?;
                for (i, (name, x)) in fields.iter().enumerate() {
                    write!(f, "{}{}:{x}", if i > 0 { "," } else { "" }, Quoted(name))?;
                }
                f.write_char('}')
            }
        }
    }
}

impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Text(s.into())
    }
}
impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Text(s)
    }
}
impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}
impl From<f64> for Json {
    fn from(n: f64) -> Json {
        Json::Number(n)
    }
}
impl From<u32> for Json {
    fn from(n: u32) -> Json {
        Json::Number(n as f64)
    }
}
impl From<usize> for Json {
    fn from(n: usize) -> Json {
        Json::Number(n as f64)
    }
}
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(items: Vec<T>) -> Json {
        Json::List(items.into_iter().map(Into::into).collect())
    }
}

impl Json {
    pub fn object<const N: usize>(fields: [(&str, Json); N]) -> Json {
        Json::Object(fields.into_iter().map(|(name, x)| (name.to_owned(), x)).collect())
    }
    pub fn get(&self, name: &str) -> &Json {
        match self {
            Json::Object(fields) => fields.iter().rev().find(|f| f.0 == name).map_or(NULL, |f| &f.1),
            _ => NULL,
        }
    }
    pub fn at(&self, path: &str) -> &Json {
        path.split('.').fold(self, |x, name| x.get(name))
    }
    pub fn is_null(&self) -> bool {
        *self == Json::Null
    }
    pub fn text(&self) -> Option<&str> {
        if let Json::Text(s) = self { Some(s) } else { None }
    }
    pub fn number(&self) -> Option<f64> {
        if let Json::Number(n) = self { Some(*n) } else { None }
    }
    pub fn index(&self) -> Option<u32> {
        self.number().filter(|n| *n >= 0.0 && *n <= u32::MAX as f64 && n.fract() == 0.0).map(|n| n as u32)
    }
    pub fn list(&self) -> &[Json] {
        if let Json::List(items) = self { items } else { &[] }
    }

    pub fn parse(text: &str) -> Result<Json, String> {
        let mut r = Reader { text, at: 0, depth: 0 };
        let value = r.value()?;
        r.space();
        if r.at < text.len() { r.fail("the end") } else { Ok(value) }
    }
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
    depth: u32,
}

impl Reader<'_> {
    fn peek(&self) -> u8 {
        self.text.as_bytes().get(self.at).copied().unwrap_or(0)
    }
    fn space(&mut self) {
        while matches!(self.peek(), b' ' | b'\t' | b'\n' | b'\r') {
            self.at += 1;
        }
    }
    fn fail<T>(&self, wanted: &str) -> Result<T, String> {
        Err(format!("expected {wanted} at byte {}", self.at))
    }
    fn eat(&mut self, c: u8) -> bool {
        self.space();
        let found = self.peek() == c;
        self.at += found as usize;
        found
    }
    fn value(&mut self) -> Result<Json, String> {
        self.space();
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return self.fail("fewer levels");
        }
        let value = match self.peek() {
            b'{' => self.object()?,
            b'[' => self.list()?,
            b'"' => Json::Text(self.string()?),
            b'-' | b'0'..=b'9' => self.number()?,
            _ => {
                let words = [("null", Json::Null), ("true", Json::Bool(true)), ("false", Json::Bool(false))];
                let Some((word, value)) = words.into_iter().find(|w| self.text.as_bytes()[self.at..].starts_with(w.0.as_bytes())) else { return self.fail("a value") };
                self.at += word.len();
                value
            }
        };
        self.depth -= 1;
        Ok(value)
    }
    fn object(&mut self) -> Result<Json, String> {
        let mut fields = vec![];
        self.at += 1;
        if self.eat(b'}') {
            return Ok(Json::Object(fields));
        }
        loop {
            self.space();
            if self.peek() != b'"' {
                return self.fail("a name");
            }
            let name = self.string()?;
            if !self.eat(b':') {
                return self.fail("`:`");
            }
            fields.push((name, self.value()?));
            if self.eat(b'}') {
                return Ok(Json::Object(fields));
            }
            if !self.eat(b',') {
                return self.fail("`,` or `}`");
            }
        }
    }
    fn list(&mut self) -> Result<Json, String> {
        let mut items = vec![];
        self.at += 1;
        if self.eat(b']') {
            return Ok(Json::List(items));
        }
        loop {
            items.push(self.value()?);
            if self.eat(b']') {
                return Ok(Json::List(items));
            }
            if !self.eat(b',') {
                return self.fail("`,` or `]`");
            }
        }
    }
    fn digits(&mut self) -> Result<(), String> {
        let from = self.at;
        while self.peek().is_ascii_digit() {
            self.at += 1;
        }
        if self.at == from { self.fail("a digit") } else { Ok(()) }
    }
    fn number(&mut self) -> Result<Json, String> {
        let from = self.at;
        self.at += (self.peek() == b'-') as usize;
        if self.peek() == b'0' { self.at += 1 } else { self.digits()? }
        if self.peek() == b'.' {
            self.at += 1;
            self.digits()?;
        }
        if matches!(self.peek(), b'e' | b'E') {
            self.at += 1;
            self.at += matches!(self.peek(), b'+' | b'-') as usize;
            self.digits()?;
        }
        self.text[from..self.at].parse().map(Json::Number).or_else(|_| self.fail("a number"))
    }
    fn unit(&mut self) -> Result<u32, String> {
        let digits = self.text.get(self.at..self.at + 4).filter(|d| d.bytes().all(|b| b.is_ascii_hexdigit()));
        let Some(unit) = digits.and_then(|d| u32::from_str_radix(d, 16).ok()) else { return self.fail("four hexadecimal digits") };
        self.at += 4;
        Ok(unit)
    }
    fn escaped(&mut self) -> Result<char, String> {
        self.at += 1;
        let c = self.peek();
        let plain = match c {
            b'"' | b'\\' | b'/' => c as char,
            b'n' => '\n',
            b't' => '\t',
            b'r' => '\r',
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'u' => {
                self.at += 1;
                let first = self.unit()?;
                let after = self.at;
                if (0xD800..0xDC00).contains(&first) && self.text[self.at..].starts_with("\\u") {
                    self.at += 2;
                    let second = self.unit()?;
                    if (0xDC00..0xE000).contains(&second) {
                        return Ok(char::from_u32(0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00)).unwrap_or(char::REPLACEMENT_CHARACTER));
                    }
                    self.at = after;
                }
                return Ok(char::from_u32(first).unwrap_or(char::REPLACEMENT_CHARACTER));
            }
            _ => return self.fail("an escape"),
        };
        self.at += 1;
        Ok(plain)
    }
    fn string(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut out = String::new();
        loop {
            let rest = &self.text[self.at..];
            let Some(n) = rest.bytes().position(|b| b == b'"' || b == b'\\' || b < 0x20) else {
                self.at = self.text.len();
                return self.fail("`\"`");
            };
            out.push_str(&rest[..n]);
            self.at += n;
            match self.peek() {
                b'"' => {
                    self.at += 1;
                    return Ok(out);
                }
                b'\\' => out.push(self.escaped()?),
                _ => return self.fail("an escaped control character"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_written_is_read_again() {
        let text = r#"{"a":[1,-2.5,1e3,0],"b":{"c":null,"d":true,"e":false},"f":"x\n\t\"\\é😀\u0001","g":[],"h":{}}"#;
        let value = Json::parse(text).unwrap();
        assert_eq!(value.at("b.d"), &Json::Bool(true));
        assert_eq!(value.at("a").list()[2].index(), Some(1000));
        assert_eq!(value.at("a").list()[1].index(), None);
        assert_eq!(value.at("f").text(), Some("x\n\t\"\\é😀\u{1}"));
        assert!(value.at("b.x.y").is_null());
        assert_eq!(Json::parse(&value.to_string()).unwrap(), value);
        assert_eq!(value.to_string(), text.replace("1e3", "1000"));
        assert_eq!(Json::parse(" [ \"\\ud83d\\ude00\\u00e9\\/\\ud83d\" ] ").unwrap(), Json::from(vec!["😀é/\u{fffd}"]));
    }

    #[test]
    fn what_is_not_json_is_refused() {
        for text in ["", "{", "[1,]", "{\"a\"}", "{a:1}", "01", "1.", "1e", "-", "\"a", "\"\n\"", "\"\\x\"", "\"\\u12g4\"", "\"\\u+123\"", "tru", "1 2", "[1 2]", "\"\\", "é"] {
            assert!(Json::parse(text).is_err(), "{text}");
        }
        assert!(Json::parse(&"[".repeat(100_000)).is_err());
        assert!(Json::parse(&format!("{}{}", "[".repeat(150), "]".repeat(150))).is_ok());
    }
}
