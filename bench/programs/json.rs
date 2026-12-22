use std::borrow::Cow;
use std::fmt::Write;

struct Account<'a> {
    id: u64,
    name: Cow<'a, str>,
    email: Cow<'a, str>,
    active: bool,
    balance: f64,
    tags: Vec<Cow<'a, str>>,
    home: Address<'a>,
}

struct Address<'a> {
    street: Cow<'a, str>,
    number: u32,
    position: Position,
}

struct Position {
    x: f64,
    y: f64,
}

#[derive(Debug)]
struct JsonError(usize);
type Parsed<T> = Result<T, JsonError>;

fn write_string(out: &mut String, s: &str) {
    out.push('"');
    let mut plain = 0;
    for (i, b) in s.bytes().enumerate() {
        if b >= 0x20 && b != b'"' && b != b'\\' {
            continue;
        }
        out.push_str(&s[plain..i]);
        plain = i + 1;
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            _ => write!(out, "\\u{b:04x}").unwrap(),
        }
    }
    out.push_str(&s[plain..]);
    out.push('"');
}

impl Account<'_> {
    fn write(&self, out: &mut String) {
        write!(out, "{{\"id\":{},\"name\":", self.id).unwrap();
        write_string(out, &self.name);
        out.push_str(",\"email\":");
        write_string(out, &self.email);
        write!(out, ",\"active\":{},\"balance\":{:?},\"tags\":[", self.active, self.balance).unwrap();
        for (i, t) in self.tags.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_string(out, t);
        }
        out.push_str("],\"home\":{\"street\":");
        write_string(out, &self.home.street);
        let Position { x, y } = self.home.position;
        write!(out, ",\"number\":{},\"position\":{{\"x\":{x:?},\"y\":{y:?}}}}}}}", self.home.number).unwrap();
    }
}

fn to_json(accounts: &[Account]) -> String {
    let mut out = String::from("[");
    for (i, a) in accounts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        a.write(&mut out);
    }
    out.push(']');
    out
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn peek(&mut self) -> u8 {
        let b = self.text.as_bytes();
        while self.at < b.len() && matches!(b[self.at], b' ' | b'\n' | b'\r' | b'\t') {
            self.at += 1;
        }
        b.get(self.at).copied().unwrap_or(0)
    }
    fn expect(&mut self, b: u8) -> Parsed<()> {
        if self.peek() != b {
            return Err(JsonError(self.at));
        }
        self.at += 1;
        Ok(())
    }
    fn more(&mut self, first: &mut bool, end: u8) -> Parsed<bool> {
        if self.peek() == end {
            self.at += 1;
            return Ok(false);
        }
        if !std::mem::replace(first, false) {
            self.expect(b',')?;
        }
        Ok(true)
    }
    fn string(&mut self) -> Parsed<Cow<'a, str>> {
        self.expect(b'"')?;
        let b = self.text.as_bytes();
        let mut start = self.at;
        let mut owned = String::new();
        loop {
            match b.get(self.at) {
                Some(b'"') => {
                    let rest = &self.text[start..self.at];
                    self.at += 1;
                    if owned.is_empty() {
                        return Ok(Cow::Borrowed(rest));
                    }
                    owned.push_str(rest);
                    return Ok(Cow::Owned(owned));
                }
                Some(b'\\') => {
                    owned.push_str(&self.text[start..self.at]);
                    let c = match b.get(self.at + 1) {
                        Some(b'n') => '\n',
                        Some(b'r') => '\r',
                        Some(b't') => '\t',
                        Some(b'b') => '\x08',
                        Some(b'f') => '\x0c',
                        Some(c @ (b'"' | b'\\' | b'/')) => *c as char,
                        Some(b'u') => {
                            let hex = self.text.get(self.at + 2..self.at + 6).ok_or(JsonError(self.at))?;
                            self.at += 4;
                            u32::from_str_radix(hex, 16).ok().and_then(char::from_u32).ok_or(JsonError(self.at))?
                        }
                        _ => return Err(JsonError(self.at)),
                    };
                    owned.push(c);
                    self.at += 2;
                    start = self.at;
                }
                Some(0x20..) => self.at += 1,
                _ => return Err(JsonError(self.at)),
            }
        }
    }
    fn number(&mut self) -> Parsed<&'a str> {
        self.peek();
        let b = self.text.as_bytes();
        let start = self.at;
        while self.at < b.len() && matches!(b[self.at], b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E') {
            self.at += 1;
        }
        Ok(&self.text[start..self.at])
    }
    fn int<T: std::str::FromStr>(&mut self) -> Parsed<T> {
        let at = self.at;
        self.number()?.parse().map_err(|_| JsonError(at))
    }
    fn bool(&mut self) -> Parsed<bool> {
        self.peek();
        for (word, value) in [("true", true), ("false", false)] {
            if self.text[self.at..].starts_with(word) {
                self.at += word.len();
                return Ok(value);
            }
        }
        Err(JsonError(self.at))
    }
    fn object(&mut self, mut field: impl FnMut(&mut Self, &str) -> Parsed<()>) -> Parsed<()> {
        self.expect(b'{')?;
        let mut first = true;
        while self.more(&mut first, b'}')? {
            self.peek();
            let name = self.string()?;
            self.expect(b':')?;
            field(self, &name)?;
        }
        Ok(())
    }
    fn position(&mut self) -> Parsed<Position> {
        let (mut x, mut y) = (None, None);
        self.object(|r, name| {
            match name {
                "x" => x = Some(r.int()?),
                "y" => y = Some(r.int()?),
                _ => return Err(JsonError(r.at)),
            }
            Ok(())
        })?;
        let missing = || JsonError(self.at);
        Ok(Position { x: x.ok_or_else(missing)?, y: y.ok_or_else(missing)? })
    }
    fn address(&mut self) -> Parsed<Address<'a>> {
        let (mut street, mut number, mut position) = (None, None, None);
        self.object(|r, name| {
            match name {
                "street" => street = Some(r.string()?),
                "number" => number = Some(r.int()?),
                "position" => position = Some(r.position()?),
                _ => return Err(JsonError(r.at)),
            }
            Ok(())
        })?;
        let missing = || JsonError(self.at);
        Ok(Address { street: street.ok_or_else(missing)?, number: number.ok_or_else(missing)?, position: position.ok_or_else(missing)? })
    }
    fn strings(&mut self) -> Parsed<Vec<Cow<'a, str>>> {
        self.expect(b'[')?;
        let mut list = vec![];
        let mut first = true;
        while self.more(&mut first, b']')? {
            self.peek();
            list.push(self.string()?);
        }
        Ok(list)
    }
    fn account(&mut self) -> Parsed<Account<'a>> {
        let (mut id, mut name, mut email, mut active, mut balance, mut tags, mut home) = (None, None, None, None, None, None, None);
        self.object(|r, field| {
            match field {
                "id" => id = Some(r.int()?),
                "name" => name = Some(r.string()?),
                "email" => email = Some(r.string()?),
                "active" => active = Some(r.bool()?),
                "balance" => balance = Some(r.int()?),
                "tags" => tags = Some(r.strings()?),
                "home" => home = Some(r.address()?),
                _ => return Err(JsonError(r.at)),
            }
            Ok(())
        })?;
        let missing = || JsonError(self.at);
        Ok(Account {
            id: id.ok_or_else(missing)?,
            name: name.ok_or_else(missing)?,
            email: email.ok_or_else(missing)?,
            active: active.ok_or_else(missing)?,
            balance: balance.ok_or_else(missing)?,
            tags: tags.ok_or_else(missing)?,
            home: home.ok_or_else(missing)?,
        })
    }
}

fn parse(text: &str) -> Parsed<Vec<Account<'_>>> {
    let mut r = Reader { text, at: 0 };
    r.expect(b'[')?;
    let mut list = vec![];
    let mut first = true;
    while r.more(&mut first, b']')? {
        list.push(r.account()?);
    }
    if r.peek() != 0 { Err(JsonError(r.at)) } else { Ok(list) }
}

struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

const NAMES: [&str; 8] = ["Ada", "Grace", "Edsger", "Barbara", "Donald", "Tony", "Leslie", "Frances"];
const TAGS: [&str; 6] = ["admin", "staff", "beta", "partner", "trial", "archived \"old\""];

fn accounts(count: usize) -> Vec<Account<'static>> {
    let mut dice = Dice { state: 11 };
    (0..count)
        .map(|id| {
            let name = NAMES[dice.roll(8) as usize];
            let tags = (0..dice.roll(4)).map(|_| TAGS[dice.roll(6) as usize].into()).collect();
            let balance = dice.roll(1000000) as f64 / 100.0;
            let number = dice.roll(300) as u32;
            let position = Position { x: dice.roll(36000) as f64 / 100.0 - 180.0, y: dice.roll(18000) as f64 / 100.0 - 90.0 };
            let home = Address { street: "Main Street".into(), number, position };
            Account { id: id as u64, name: name.into(), email: format!("{name}{id}@example.com").into(), active: dice.roll(2) == 1, balance, tags, home }
        })
        .collect()
}

fn main() {
    let count = std::env::args().nth(1).map_or(100000, |a| a.parse::<usize>().unwrap());
    let text = to_json(&accounts(count));
    let (mut total, mut tags, mut east, mut length) = (0.0, 0, 0, 0);
    for _ in 0..4 {
        let parsed = parse(&text).unwrap_or_else(|JsonError(at)| panic!("broken at byte {at}"));
        for a in &parsed {
            if a.active {
                total += a.balance;
            }
            tags += a.tags.len();
            if a.home.position.x > 0.0 {
                east += 1;
            }
        }
        length += to_json(&parsed).len();
    }
    println!("{length} {total:.2} {tags} {east}");
}
