use crate::regex::{Groups, Regex};
use dream_base::json::Json;
use std::collections::HashMap;
use std::ops::Range;

struct Rule {
    start: Regex,
    name: String,
    captures: Vec<(usize, String)>,
    region: Option<Region>,
}
struct Region {
    end: String,
    captures: Vec<(usize, String)>,
    inside: Vec<usize>,
}

pub struct Engine {
    rules: Vec<Rule>,
    top: Vec<usize>,
    ends: HashMap<String, Regex>,
}

pub struct Scope {
    pub range: Range<usize>,
    pub name: String,
}

struct Builder<'a> {
    repository: &'a Json,
    rules: Vec<Rule>,
    known: HashMap<*const Json, usize>,
    ends: HashMap<String, Regex>,
}
impl Builder<'_> {
    fn text(rule: &Json, name: &str) -> String {
        rule.get(name).text().unwrap_or("").to_owned()
    }
    fn captures(from: &Json) -> Vec<(usize, String)> {
        let Json::Object(fields) = from else { return vec![] };
        fields.iter().map(|(n, x)| (n.parse().unwrap(), Self::text(x, "name"))).collect()
    }
    fn list(&mut self, patterns: &Json) -> Vec<usize> {
        let mut out = vec![];
        for rule in patterns.list() {
            self.add(rule, &mut out);
        }
        out
    }
    fn add(&mut self, rule: &Json, out: &mut Vec<usize>) {
        if let Some(name) = rule.get("include").text() {
            let target = self.repository.get(name.strip_prefix('#').unwrap());
            assert!(!target.is_null(), "nothing is called {name}");
            return self.add(target, out);
        }
        if let Some(known) = self.known.get(&(rule as *const Json)) {
            return out.push(*known);
        }
        let start = [rule.get("match"), rule.get("begin")].into_iter().find_map(Json::text);
        let Some(start) = start else {
            return out.extend(self.list(rule.get("patterns")));
        };
        let id = self.rules.len();
        self.known.insert(rule, id);
        out.push(id);
        let captures = Self::captures(if rule.get("begin").is_null() { rule.get("captures") } else { rule.get("beginCaptures") });
        self.rules.push(Rule { start: Regex::new(start), name: Self::text(rule, "name"), captures, region: None });
        if let Some(end) = rule.get("end").text() {
            for hashes in 0..if end.contains("\\1") { 8 } else { 1 } {
                let end = end.replace("\\1", &"#".repeat(hashes));
                self.ends.insert(end.clone(), Regex::new(&end));
            }
            let inside = self.list(rule.get("patterns"));
            self.rules[id].region = Some(Region { end: end.to_owned(), captures: Self::captures(rule.get("endCaptures")), inside });
        }
    }
}

struct Open {
    rule: usize,
    end: String,
}

impl Engine {
    pub fn new(grammar: &Json) -> Engine {
        let mut b = Builder { repository: grammar.get("repository"), rules: vec![], known: HashMap::new(), ends: HashMap::new() };
        let top = b.list(grammar.get("patterns"));
        Engine { rules: b.rules, top, ends: b.ends }
    }

    pub fn scopes(&self, text: &str) -> Vec<Scope> {
        let mut out = vec![];
        let mut open: Vec<Open> = vec![];
        let mut base = 0;
        for line in text.split_inclusive('\n') {
            let chars: Vec<char> = line.chars().collect();
            let mut bytes: Vec<usize> = line.char_indices().map(|c| base + c.0).collect();
            bytes.push(base + line.len());
            self.line(&chars, &bytes, &mut open, &mut out);
            base += line.len();
        }
        out
    }
    fn line(&self, line: &[char], bytes: &[usize], open: &mut Vec<Open>, out: &mut Vec<Scope>) {
        let mut at = 0;
        let mut entered = usize::MAX;
        let mut say = |range: (usize, usize), name: &str| {
            if range.0 < range.1 && !name.is_empty() {
                out.push(Scope { range: bytes[range.0]..bytes[range.1], name: name.to_owned() });
            }
        };
        while at <= line.len() {
            let current = open.last();
            let inside = current.map_or(&self.top, |o| &self.rules[o.rule].region.as_ref().unwrap().inside);
            let name = current.map_or("", |o| &self.rules[o.rule].name);
            let end = current.map(|o| &self.ends[&o.end]);
            let found = (at..=line.len()).find_map(|i| {
                if let Some(g) = end.and_then(|e| e.at(line, i)).filter(|g| g[0] != Some((entered, entered))) {
                    return Some((i, g, None));
                }
                inside.iter().find_map(|r| Some((i, self.rules[*r].start.at(line, i)?, Some(*r))))
            });
            let Some((from, groups, rule)) = found else { return say((at, line.len()), name) };
            say((at, from), name);
            let whole = groups[0].unwrap();
            let captures = |list: &[(usize, String)], groups: &Groups, say: &mut dyn FnMut((usize, usize), &str)| {
                let mut last = whole.0;
                for (n, name) in list {
                    if let Some(range) = groups[*n] {
                        assert!(range.0 >= last, "captures must follow each other");
                        last = range.1;
                        say(range, name);
                    }
                }
            };
            match rule {
                None => {
                    let region = self.rules[open.pop().unwrap().rule].region.as_ref().unwrap();
                    if region.captures.is_empty() { say(whole, name) } else { captures(&region.captures, &groups, &mut say) }
                }
                Some(r) => {
                    let rule = &self.rules[r];
                    if rule.captures.is_empty() { say(whole, &rule.name) } else { captures(&rule.captures, &groups, &mut say) }
                    if let Some(region) = &rule.region {
                        let hashes = groups.get(1).copied().flatten().map_or(0, |g| g.1 - g.0);
                        open.push(Open { rule: r, end: region.end.replace("\\1", &"#".repeat(hashes)) });
                        entered = whole.1;
                    } else {
                        assert!(whole.1 > whole.0, "a pattern matches nothing");
                    }
                }
            }
            at = whole.1;
            if at == line.len() && entered != at {
                return;
            }
        }
    }
}
