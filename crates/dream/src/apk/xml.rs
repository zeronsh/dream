use super::resources::{Chunk, Texts};
use std::collections::HashMap;
use std::sync::LazyLock;

pub const ANDROID: &str = "http://schemas.android.com/apk/res/android";
const PREFIX: &str = "android";
const OF_ANDROID: u32 = 0x0101_0000;
const THEMES: u32 = 0x0103_0000;
const NOTHING: u32 = !0;
const LONGEST: usize = 0x7fff;

const TREE: u16 = 3;
const NAMESPACE_STARTS: u16 = 0x100;
const NAMESPACE_ENDS: u16 = 0x101;
const ELEMENT_STARTS: u16 = 0x102;
const ELEMENT_ENDS: u16 = 0x103;
const IDS: u16 = 0x180;

const REFERENCE: u8 = 1;
const TEXT: u8 = 3;
const FLOAT: u8 = 4;
const FRACTION: u8 = 6;
const POINT_BEFORE_ALL: u32 = 3 << 4;
const DECIMAL: u8 = 0x10;
const HEXADECIMAL: u8 = 0x11;
const TRUTH: u8 = 0x12;
const COLOR: u8 = 0x1c;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Element {
    pub name: String,
    pub attributes: Vec<(String, String)>,
    pub children: Vec<Element>,
}

impl Element {
    pub fn new(name: &str, attributes: &[(&str, &str)], children: Vec<Element>) -> Element {
        Element { name: name.into(), attributes: attributes.iter().map(|(n, v)| ((*n).into(), (*v).into())).collect(), children }
    }
    pub fn get(&self, name: &str) -> Option<&str> {
        self.attributes.iter().find(|a| a.0 == name).map(|a| a.1.as_str())
    }
    pub fn take_attributes(&mut self, from: &Element) {
        for (name, value) in &from.attributes {
            match self.attributes.iter_mut().find(|a| a.0 == *name) {
                Some(old) => old.1 = value.clone(),
                None => self.attributes.push((name.clone(), value.clone())),
            }
        }
    }
    pub fn child(&mut self, name: &str) -> Option<&mut Element> {
        self.children.iter_mut().find(|c| c.name == name)
    }
}

struct Reader<'a> {
    all: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn wrong(&self, what: &str) -> String {
        format!("line {}: {what}", self.all[..self.at].matches('\n').count() + 1)
    }
    fn rest(&self) -> &'a str {
        &self.all[self.at..]
    }
    fn takes(&mut self, text: &str) -> bool {
        let is_here = self.rest().starts_with(text);
        self.at += if is_here { text.len() } else { 0 };
        is_here
    }
    fn skip_to(&mut self, end: &str) -> Result<&'a str, String> {
        let Some(n) = self.rest().find(end) else { return Err(self.wrong(&format!("`{end}` is missing"))) };
        let text = &self.rest()[..n];
        self.at += n + end.len();
        Ok(text)
    }
    fn blank(&mut self) {
        self.at += self.rest().len() - self.rest().trim_start().len();
    }
    fn between(&mut self) -> Result<(), String> {
        loop {
            self.blank();
            if self.takes("<!--") {
                self.skip_to("-->")?;
            } else if self.takes("<?") {
                self.skip_to("?>")?;
            } else {
                return Ok(());
            }
        }
    }
    fn name(&mut self) -> Result<&'a str, String> {
        let is_part = |c: char| c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | ':');
        let n = self.rest().find(|c| !is_part(c)).unwrap_or(self.rest().len());
        if n == 0 {
            return Err(self.wrong("a name is missing"));
        }
        self.at += n;
        Ok(&self.all[self.at - n..self.at])
    }
    fn value(&mut self) -> Result<String, String> {
        self.blank();
        let quote = if self.takes("\"") { "\"" } else if self.takes("'") { "'" } else { return Err(self.wrong("the value of an attribute stands in quotes")) };
        let text = self.skip_to(quote)?;
        let mut out = String::new();
        let mut parts = text.split('&');
        out += parts.next().unwrap_or("");
        for part in parts {
            let known = part.split_once(';').and_then(|(name, after)| {
                let c = match name {
                    "amp" => '&',
                    "lt" => '<',
                    "gt" => '>',
                    "quot" => '"',
                    "apos" => '\'',
                    _ if name.starts_with("#x") => char::from_u32(u32::from_str_radix(&name[2..], 16).ok()?)?,
                    _ => char::from_u32(name.strip_prefix('#')?.parse().ok()?)?,
                };
                Some((c, after))
            });
            let Some((c, after)) = known else { return Err(self.wrong("`&` begins a letter that nobody knows; the sign itself is `&amp;`")) };
            out.push(c);
            out += after;
        }
        Ok(out)
    }
    fn element(&mut self) -> Result<Element, String> {
        if !self.takes("<") {
            return Err(self.wrong("an element is missing"));
        }
        let name = self.name()?;
        let mut e = Element { name: name.into(), ..Element::default() };
        loop {
            self.blank();
            if self.takes("/>") {
                return Ok(e);
            }
            if self.takes(">") {
                break;
            }
            let attribute = self.name()?;
            self.blank();
            if !self.takes("=") {
                return Err(self.wrong(&format!("`=` is missing behind `{attribute}`")));
            }
            let value = self.value()?;
            match attribute.split_once(':') {
                Some(("xmlns", PREFIX)) if value != ANDROID => return Err(self.wrong(&format!("the prefix `{PREFIX}` stands for {ANDROID}"))),
                Some(("xmlns" | "tools", _)) => {}
                Some((prefix, _)) if prefix != PREFIX => return Err(self.wrong(&format!("the prefix `{prefix}` is not known here, only `{PREFIX}`"))),
                _ if e.get(attribute).is_some() => return Err(self.wrong(&format!("`{attribute}` is written twice"))),
                _ => e.attributes.push((attribute.into(), value)),
            }
        }
        loop {
            self.between()?;
            if self.rest().is_empty() {
                return Err(self.wrong(&format!("`</{name}>` is missing")));
            }
            if self.takes("</") {
                let end = self.name()?;
                self.blank();
                return if end == name && self.takes(">") { Ok(e) } else { Err(self.wrong(&format!("`</{name}>` is missing"))) };
            }
            if !self.rest().starts_with('<') {
                return Err(self.wrong(&format!("`<{name}>` holds text, and nothing here has a use for it")));
            }
            e.children.push(self.element()?);
        }
    }
}

pub fn read(text: &str) -> Result<Element, String> {
    let mut r = Reader { all: text, at: 0 };
    r.takes("\u{feff}");
    r.between()?;
    let e = r.element()?;
    r.between()?;
    if r.rest().is_empty() { Ok(e) } else { Err(r.wrong("there is more behind the last element")) }
}

struct Known {
    id: u32,
    kinds: &'static str,
    words: Vec<(&'static str, u32)>,
}

fn number(text: &str) -> u32 {
    u32::from_str_radix(text, 16).expect("the tables hold numbers")
}

static ATTRIBUTES: LazyLock<HashMap<&str, Known>> = LazyLock::new(|| {
    let known = |line: &'static str| {
        let mut parts = line.split(' ');
        let name = parts.next()?;
        let id = OF_ANDROID | number(parts.next()?);
        let kinds = parts.next()?;
        Some((name, Known { id, kinds, words: parts.filter_map(|p| p.split_once('=')).map(|(n, v)| (n, number(v))).collect() }))
    };
    include_str!("attributes.txt").lines().filter_map(known).collect()
});

fn whole(text: &str) -> Option<(u8, u32)> {
    if let Some(digits) = text.strip_prefix("0x") {
        return u32::from_str_radix(digits, 16).ok().map(|n| (HEXADECIMAL, n));
    }
    text.parse::<i32>().ok().map(|n| (DECIMAL, n as u32))
}

fn reference(text: &str, own: &[(&str, u32)]) -> Result<u32, String> {
    let name = &text[1..];
    if let Some(theme) = name.strip_prefix("android:style/") {
        let found = include_str!("themes.txt").lines().filter_map(|l| l.split_once(' ')).find(|l| l.0 == theme);
        return found.map(|f| THEMES | number(f.1)).ok_or_else(|| format!("Android has no public theme `{theme}`"));
    }
    if let Some(digits) = name.strip_prefix("0x") {
        return u32::from_str_radix(digits, 16).map_err(|_| format!("`{text}` is no number of a resource"));
    }
    own.iter().find(|r| r.0 == name).map(|r| r.1).ok_or_else(|| {
        let all: Vec<String> = own.iter().map(|r| format!("`@{}`", r.0)).collect();
        format!("`{text}` names a resource, and this package has {}", if all.is_empty() { "none".into() } else { format!("only {}", all.join(" and ")) })
    })
}

fn value_of(name: &str, text: &str, own: &[(&str, u32)]) -> Result<(u32, u8, u32), String> {
    let known = ATTRIBUTES.get(name).ok_or_else(|| format!("a manifest of Android has no attribute `{PREFIX}:{name}`"))?;
    let has = |kind: char| known.kinds.contains(kind);
    let told = |kind: u8, value: u32| Ok((known.id, kind, value));
    if text.starts_with('@') && (has('r') || has('s')) {
        return told(REFERENCE, reference(text, own)?);
    }
    if has('e') && let Some(w) = known.words.iter().find(|w| w.0 == text) {
        return told(DECIMAL, w.1);
    }
    if has('f') {
        let parts = text.split('|').map(|p| known.words.iter().find(|w| w.0 == p.trim()).map(|w| w.1));
        if let Some(all) = parts.collect::<Option<Vec<u32>>>() {
            return told(HEXADECIMAL, all.iter().fold(0, |a, b| a | b));
        }
    }
    if has('b') && let Some(is_true) = [("true", !0), ("false", 0)].iter().find(|t| t.0 == text) {
        return told(TRUTH, is_true.1);
    }
    if let Some((kind, n)) = whole(text).filter(|_| has('i') || has('e') || has('f')) {
        return told(kind, n);
    }
    if has('n') && let Ok(n) = text.parse::<f32>() {
        return told(FLOAT, n.to_bits());
    }
    if has('p') && let Some(Ok(n)) = text.strip_suffix('%').map(str::parse::<f32>) && (0.0..100.0).contains(&n) {
        return told(FRACTION, ((n / 100.0 * (1 << 23) as f32) as u32) << 8 | POINT_BEFORE_ALL);
    }
    if (has('c') || has('r')) && let Some(n) = text.strip_prefix('#').filter(|d| d.len() == 8).and_then(|d| u32::from_str_radix(d, 16).ok()) {
        return told(COLOR, n);
    }
    if has('s') {
        return told(TEXT, 0);
    }
    let words: Vec<&str> = known.words.iter().map(|w| w.0).collect();
    let wants = if has('b') { "`true` or `false`".into() } else if !words.is_empty() { words.join(if has('f') { ", with `|` between them " } else { ", " }) } else if has('r') { "the name of a resource".into() } else { "a number".to_owned() };
    Err(format!("`{PREFIX}:{name}` is `{text}`, and has to be {wants}"))
}

struct Writer<'a> {
    texts: Texts,
    own: &'a [(&'a str, u32)],
    nodes: Vec<u8>,
}

fn names_of(e: &Element, all: &mut Vec<(u32, String)>) {
    for (name, _) in &e.attributes {
        if let Some(own) = name.strip_prefix("android:")
            && let Some(known) = ATTRIBUTES.get(own)
            && all.iter().all(|a| a.0 != known.id)
        {
            all.push((known.id, own.to_owned()));
        }
    }
    e.children.iter().for_each(|c| names_of(c, all));
}

impl Writer<'_> {
    fn node(&mut self, kind: u16, words: &[u32]) {
        let mut c = Chunk::new(kind);
        c.words(&[1, NOTHING]);
        c.head_ends();
        c.words(words);
        self.nodes.extend(c.end());
    }
    fn element(&mut self, e: &Element) -> Result<(), String> {
        let mut all = vec![];
        for (name, text) in &e.attributes {
            if text.len() > LONGEST {
                return Err(format!("`{name}` has {} bytes, and a manifest holds texts of at most {LONGEST}", text.len()));
            }
            let (space, own, (id, kind, value)) = match name.split_once(':') {
                Some((_, own)) => (self.texts.of(ANDROID), own, value_of(own, text, self.own)?),
                None => (NOTHING, name.as_str(), (NOTHING, TEXT, 0)),
            };
            let name = if id == NOTHING { self.texts.of(own) } else { self.texts.of_id(id) };
            let raw = if kind == TEXT { self.texts.of(text) } else { NOTHING };
            all.push((id, [space, name, raw, 8 | (kind as u32) << 24, if kind == TEXT { raw } else { value }]));
        }
        all.sort_by_key(|a| a.0);
        let name = self.texts.of(&e.name);
        let mut words = vec![NOTHING, name, 20 | 20 << 16, all.len() as u32, 0];
        words.extend(all.iter().flat_map(|a| a.1));
        self.node(ELEMENT_STARTS, &words);
        for c in &e.children {
            self.element(c)?;
        }
        self.node(ELEMENT_ENDS, &[NOTHING, name]);
        Ok(())
    }
}

pub fn write(e: &Element, own: &[(&str, u32)]) -> Result<Vec<u8>, String> {
    let mut names = vec![];
    names_of(e, &mut names);
    names.sort();
    let ids: Vec<u32> = names.iter().map(|n| n.0).collect();
    let mut w = Writer { texts: Texts::with_ids(names), own, nodes: vec![] };
    let space = [w.texts.of(PREFIX), w.texts.of(ANDROID)];
    w.node(NAMESPACE_STARTS, &space);
    w.element(e)?;
    w.node(NAMESPACE_ENDS, &space);
    let mut of_names = Chunk::new(IDS);
    of_names.head_ends();
    of_names.words(&ids);
    let mut tree = Chunk::new(TREE);
    tree.head_ends();
    tree.bytes(&w.texts.pool());
    tree.bytes(&of_names.end());
    tree.bytes(&w.nodes);
    Ok(tree.end())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_manifest_is_read() {
        let text = "<?xml version='1.0'?>\n<!-- a -->\n<manifest xmlns:android=\"http://schemas.android.com/apk/res/android\" package='a.b'>\n <x android:label=\"a &amp; &#x41;\"/> <!-- <y/> --> <z></z>\n</manifest>\n";
        let e = read(text).unwrap();
        assert_eq!(e, Element::new("manifest", &[("package", "a.b")], vec![Element::new("x", &[("android:label", "a & A")], vec![]), Element::new("z", &[], vec![])]));
        let wrong = [("<a>", "line 1: `</a>` is missing"), ("", "line 1: an element is missing"), ("<a>\nx</a>", "line 2: `<a>` holds text, and nothing here has a use for it"), ("<a b=1/>", "line 1: the value of an attribute stands in quotes"), ("<a>\n</b>", "line 2: `</a>` is missing"), ("<a b='1' b='2'/>", "line 1: `b` is written twice"), ("<a/><b/>", "line 1: there is more behind the last element"), ("<a b='&x;'/>", "line 1: `&` begins a letter that nobody knows; the sign itself is `&amp;`"), ("<a q:b='1'/>", "line 1: the prefix `q` is not known here, only `android`")];
        for (text, told) in wrong {
            assert_eq!(read(text).unwrap_err(), told);
        }
    }

    #[test]
    fn a_value_has_the_kind_of_its_attribute() {
        let own = [("mipmap/icon", 0x7f01_0000)];
        let is = |name: &str, text: &str| value_of(name, text, &own).map(|v| (v.1, v.2));
        assert_eq!(is("hasCode", "false"), Ok((TRUTH, 0)));
        assert_eq!(is("minSdkVersion", "29"), Ok((DECIMAL, 29)));
        assert_eq!(is("configChanges", "orientation|screenSize"), Ok((HEXADECIMAL, 0x480)));
        assert_eq!(is("screenOrientation", "portrait"), Ok((DECIMAL, 1)));
        assert_eq!(is("icon", "@mipmap/icon"), Ok((REFERENCE, 0x7f01_0000)));
        assert_eq!(is("theme", "@android:style/Theme.NoTitleBar"), Ok((REFERENCE, 0x0103_0006)));
        assert_eq!(is("inset", "25%"), Ok((FRACTION, 0x2000_0030)));
        assert_eq!(is("label", "Notes"), Ok((TEXT, 0)));
        assert_eq!(is("hasCode", "no").unwrap_err(), "`android:hasCode` is `no`, and has to be `true` or `false`");
        assert_eq!(is("icon", "@mipmap/other").unwrap_err(), "`@mipmap/other` names a resource, and this package has only `@mipmap/icon`");
        assert_eq!(is("hasKode", "1").unwrap_err(), "a manifest of Android has no attribute `android:hasKode`");
    }
}
