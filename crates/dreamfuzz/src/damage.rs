use crate::corpus::Corpus;
use crate::dice::Dice;
use crate::{grow, model};

const WORDS: [&str; 119] = [
    "mut", "move", "let", "var", "return", "x", "self", "Self", "fn", "match", "if", "else", "None", "Some(", "Ok(", "Err(", "as u8", "as usize", "loop {", "while", "for x in", "break", "continue", "yield", "defer", ".clone()", "is", "struct S {", "enum E {",
    "trait T {", "impl", "impl T for", "service V {", "provide", "provide Alloc = Arena(64)", "provide Alloc = Heap {}", "needs", "needs Alloc, Out", "fails", "requires", "ensures", "invariant", "decreases", "assert", "assume", "forall i in 0..9:", "exists", "old(", "result", "implies",
    "const N: usize =", "comptime", "comptime fn", "macro", "quote {", "$for f in t.fields {", "$if", "$name", "$(", "html! {", "sql! {", "regex! {", "@derive(Eq, Ord, Hash, Debug, Clone, Json)", "@inline", "@derive(", "use std.", "use", "pub", "type", "view", "needs shared",
    "linear", "ghost fn", "law", "any a: u8,", "test \"t\" {", "expect", "where", "once fn()", "move fn()", "fn(i64) -> i64", "catch {", "catch e {", "?", "try", "fail", "dyn", "ptr<u8>", "Vec<", "Map<", "Option<", "Iter<", "Simd<f32, 8>", "[u8; 3]", "<T: Copy>",
    "<const N: usize>", "0", "-1", "1.5", "1e999", "0x", "0b2", "1_", "'", "'a'", "\"", "\"{", "{x:?}", "r#\"", "b\"", "/*", "*/", "//", "\\", ";", "|x|", "||", "_", "@",
];
const NUMBERS: [&str; 24] = [
    "0", "1", "-1", "2", "7", "8", "63", "64", "127", "128", "255", "256", "65535", "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807", "9223372036854775808", "18446744073709551615", "18446744073709551616",
    "340282366920938463463374607431768211456", "1e308", "0.0",
];
const TYPES: [&str; 24] = [
    "u8", "i8", "i64", "usize", "bool", "String", "str", "char", "f64", "f32", "Vec<u64>", "Option<u8>", "[u8; 3]", "[u8]", "()", "i32", "u64", "never", "Self", "T", "Map<str, u8>", "Iter<i64>", "fn(i64) -> i64", "Result<u8, String>",
];
const MARKS: [&str; 44] = [
    "(", ")", "[", "]", "{", "}", "<", ">", ",", ".", "..", "..=", ":", ";", "=", "==", "!=", "<=", ">=", "=>", "->", "+", "-", "*", "/", "%", "&", "|", "^", "~", "!", "?", "@", "#", "$", "+%", "-%", "*%", "+|", "<<", ">>", "&&", "||", "+=",
];
const NESTS: [(&str, &str, &str); 34] = [
    ("(", "0", ")"),
    ("[", "0", "]"),
    ("{", "0", "}"),
    ("-", "1", ""),
    ("!", "true", ""),
    ("~", "1", ""),
    ("if true {", "0", "} else { 1 }"),
    ("if false { 0 } else ", "{ 1 }", ""),
    ("match 0 { _ => ", "0", "}"),
    ("Some(", "0", ")"),
    ("|x| ", "x", ""),
    ("f(", "0", ")"),
    ("1 + ", "1", ""),
    ("", "1", " + 1"),
    ("true && ", "true", ""),
    ("1..", "2", ""),
    ("a.", "b", ""),
    ("", "a", ".b"),
    ("", "a", "()"),
    ("", "a", "[0]"),
    ("", "a", "?"),
    ("", "1", " as u8"),
    ("Option<", "u8", ">"),
    ("Vec<", "u8", ">"),
    ("[", "u8", "; 2]"),
    ("fn(", "u8", ") -> u8"),
    ("loop {", "break", "}"),
    ("while true {", "break", "}"),
    ("for i in 0..2 {", "0", "}"),
    ("\"{", "0", "}\""),
    ("/*", "", "*/"),
    ("let a = {", "0", "}\n"),
    ("move { ", "0", " }"),
    ("quote { $(", "0", ") }"),
];

fn tokens(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let mut all = vec![];
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        i += 1;
        if word(bytes[start]) {
            while i < bytes.len() && word(bytes[i]) {
                i += 1;
            }
        } else if bytes[start].is_ascii_whitespace() {
            continue;
        }
        all.push((start, i));
    }
    all
}

pub fn text(seed: u64, corpus: &Corpus) -> String {
    let mut d = Dice::new(seed ^ 0xb7e1_5162_8aed_2a6a);
    if d.chance(1) {
        return noise(&mut d);
    }
    let source = |d: &mut Dice| match d.maybe(&corpus.0) {
        Some(text) if d.chance(70) => text,
        _ => model::print::program(&grow::unrepaired(d.any()).p),
    };
    let mut text = source(&mut d);
    if d.chance(35) {
        text = excerpt(&text, &mut d);
    }
    let in_shape = d.chance(60);
    for _ in 0..d.pick(&[1, 1, 1, 1, 2, 2, 3, 5, 9]) {
        text = if in_shape { changed(&text, &mut d) } else { damaged(&text, &mut d, &source) };
    }
    text
}

fn noise(d: &mut Dice) -> String {
    let n = d.pick(&[0, 1, 5, 40, 400, 5000]);
    match d.below(3) {
        0 => String::from_utf8_lossy(&(0..n).map(|_| d.any() as u8).collect::<Vec<_>>()).into_owned(),
        1 => (0..n).map(|_| (32 + d.below(95) as u8) as char).collect(),
        _ => (0..n).map(|_| if d.chance(50) { d.pick(&WORDS) } else { d.pick(&MARKS) }).collect::<Vec<_>>().join(d.pick(&[" ", "", "\n"])),
    }
}

fn excerpt(text: &str, d: &mut Dice) -> String {
    let parts: Vec<&str> = text.split("\n\n").collect();
    let from = d.below(parts.len());
    let to = (from + d.between(1, 6)).min(parts.len());
    parts[from..to].join("\n\n")
}

fn groups(text: &str, all: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut open = vec![];
    let mut out = vec![];
    for t in all {
        match text.as_bytes()[t.0] {
            b'(' | b'[' | b'{' => open.push(t.0),
            b')' | b']' | b'}' => out.extend(open.pop().map(|from| (from, t.1))),
            _ => {}
        }
    }
    out
}

fn changed(text: &str, d: &mut Dice) -> String {
    let all = tokens(text);
    if all.is_empty() {
        return text.to_owned();
    }
    let word = |t: &(usize, usize)| &text[t.0..t.1];
    let starts = |t: &(usize, usize), test: fn(&u8) -> bool| test(&text.as_bytes()[t.0]);
    let replaced = |(a, b): (usize, usize), new: &str| format!("{}{new}{}", &text[..a], &text[b..]);
    let exchanged = |x: (usize, usize), y: (usize, usize)| {
        let (x, y) = if x.0 <= y.0 { (x, y) } else { (y, x) };
        if x.1 <= y.0 { format!("{}{}{}{}{}", &text[..x.0], &text[y.0..y.1], &text[x.1..y.0], &text[x.0..x.1], &text[y.1..]) } else { replaced(x, &text[y.0..y.1]) }
    };
    let alike = |test: fn(&u8) -> bool| all.iter().copied().filter(|t| starts(t, test)).collect::<Vec<_>>();
    let lowercase: fn(&u8) -> bool = |b| b.is_ascii_lowercase();
    let uppercase: fn(&u8) -> bool = |b| b.is_ascii_uppercase();
    let whole = |line: &str| !groups(line, &tokens(line)).is_empty() || !line.contains(['(', ')', '[', ']', '{', '}']);
    let pair = |d: &mut Dice, of: Vec<(usize, usize)>| Some((d.maybe(&of)?, d.maybe(&of)?));
    let made = match d.below(18) {
        0..=2 => pair(d, alike(lowercase)).map(|(x, y)| replaced(x, word(&y))),
        3 | 4 => pair(d, alike(uppercase)).map(|(x, y)| replaced(x, word(&y))),
        5 => pair(d, alike(lowercase)).map(|(x, y)| exchanged(x, y)),
        6 => d.maybe(&alike(u8::is_ascii_digit)).map(|t| replaced(t, d.pick(&NUMBERS))),
        7 | 8 => {
            let places: Vec<_> = all.iter().copied().filter(|t| TYPES.contains(&word(t)) || starts(t, uppercase)).collect();
            d.maybe(&places).map(|t| replaced(t, d.pick(&TYPES)))
        }
        9 => {
            const OPERATORS: [&str; 24] = ["+", "-", "*", "/", "%", "==", "!=", "<", ">", "<=", ">=", "&&", "||", "&", "|", "^", "<<", ">>", "+%", "-%", "*%", "+|", "..", "..="];
            let places: Vec<_> = all.windows(2).map(|w| w[0]).filter(|t| OPERATORS.contains(&word(t)) && text[..t.0].ends_with(' ') && text[t.1..].starts_with(' ')).collect();
            d.maybe(&places).map(|t| replaced(t, d.pick(&OPERATORS)))
        }
        10 | 11 => pair(d, groups(text, &all)).map(|(x, y)| if d.chance(50) { exchanged(x, y) } else { replaced(x, word(&y)) }),
        12 | 13 => {
            let after_mark = |w: &[(usize, usize)]| matches!(word(&w[0]), ":" | ">" | "<") && (TYPES.contains(&word(&w[1])) || starts(&w[1], uppercase));
            pair(d, all.windows(2).filter(|w| after_mark(w)).map(|w| w[1]).collect()).map(|(x, y)| replaced(x, if d.chance(70) { word(&y) } else { d.pick(&TYPES) }))
        }
        14 => d.maybe(&groups(text, &all)).map(|(a, b)| replaced((a + 1, b - 1), "")),
        _ => {
            let mut lines: Vec<&str> = text.lines().collect();
            let fit: Vec<usize> = (0..lines.len()).filter(|i| !lines[*i].trim().is_empty() && whole(lines[*i])).collect();
            let (i, j) = (d.maybe(&fit), d.maybe(&fit));
            i.zip(j).map(|(i, j)| {
                match d.below(4) {
                    0 | 1 => _ = lines.remove(i),
                    2 => lines.insert(j, lines[i]),
                    _ => lines.swap(i, j),
                }
                lines.join("\n")
            })
        }
    };
    made.unwrap_or_else(|| text.to_owned())
}

fn char_at(text: &str, at: usize) -> usize {
    (0..=at.min(text.len())).rev().find(|i| text.is_char_boundary(*i)).unwrap_or(0)
}

fn damaged(text: &str, d: &mut Dice, source: &dyn Fn(&mut Dice) -> String) -> String {
    let all = tokens(text);
    if all.is_empty() {
        return format!("{text}{}", d.pick(&WORDS));
    }
    let cut = |a: usize, b: usize, new: &str| format!("{}{new}{}", &text[..a], &text[b..]);
    let k = d.below(all.len());
    let (a, b) = all[k];
    let some = d.pick(&[1, 1, 1, 2, 3, 6, 20]);
    let end = all[(k + some - 1).min(all.len() - 1)].1;
    let is = |t: &(usize, usize), test: fn(&u8) -> bool| test(&text.as_bytes()[t.0]);
    let alike = |test: fn(&u8) -> bool| all.iter().copied().filter(|t| is(t, test)).collect::<Vec<_>>();
    match d.below(26) {
        0..=2 => cut(a, end, ""),
        3 | 4 => cut(a, a, &format!("{} ", &text[a..end])),
        5 | 6 => {
            let (x, y) = d.pick(&all);
            let ((a, b), (x, y)) = if a <= x { ((a, b), (x, y)) } else { ((x, y), (a, b)) };
            if a == x { cut(a, b, "") } else { format!("{}{}{}{}{}", &text[..a], &text[x..y], &text[b..x], &text[a..b], &text[y..]) }
        }
        7..=9 => {
            let names = alike(u8::is_ascii_alphabetic);
            let (Some((x, y)), Some((p, q))) = (d.maybe(&names), d.maybe(&names)) else { return cut(a, b, "") };
            cut(x, y, &text[p..q])
        }
        10 => cut(a, b, d.pick(&MARKS)),
        11 | 12 => {
            let word = if d.chance(50) { d.pick(&WORDS) } else { d.pick(&TYPES) };
            let from = if d.chance(50) { a } else { b };
            cut(from, b, &format!(" {word} "))
        }
        13 | 14 => match d.maybe(&alike(u8::is_ascii_digit)) {
            Some((x, y)) => cut(x, y, d.pick(&NUMBERS)),
            None => cut(a, b, d.pick(&NUMBERS)),
        },
        15 => {
            let places: Vec<_> = all.iter().copied().filter(|t| TYPES.contains(&&text[t.0..t.1])).collect();
            let (x, y) = d.maybe(&places).unwrap_or((a, b));
            cut(x, y, d.pick(&TYPES))
        }
        16 | 17 => {
            let mut lines: Vec<&str> = text.lines().collect();
            let (i, j) = (d.below(lines.len()), d.below(lines.len()));
            match d.below(3) {
                0 => _ = lines.remove(i),
                1 => lines.insert(j, lines[i]),
                _ => lines.swap(i, j),
            }
            lines.join("\n")
        }
        18 => text[..char_at(text, d.below(text.len() + 1))].to_owned(),
        19 => text[char_at(text, d.below(text.len() + 1))..].to_owned(),
        20 => {
            let mut bytes = text.as_bytes().to_vec();
            for _ in 0..d.pick(&[1, 1, 3, 20]) {
                let at = d.below(bytes.len());
                match d.below(3) {
                    0 => bytes[at] ^= 1 << d.below(8),
                    1 => bytes[at] = d.any() as u8,
                    _ => bytes.insert(at, d.any() as u8),
                }
            }
            String::from_utf8_lossy(&bytes).into_owned()
        }
        21 | 22 => {
            let (open, inside, close) = d.pick(&NESTS);
            let n = d.pick(&[2, 5, 20, 60, 130, 260, 600, 3000, 20_000]);
            let closed = if d.chance(75) { n } else { d.below(n + 1) };
            cut(a, if d.chance(60) { b } else { a }, &format!("{}{inside}{}", open.repeat(n), close.repeat(closed)))
        }
        23 => cut(a, a, &format!("{} ", text[a..end].repeat(d.pick(&[2, 10, 100, 400])))),
        _ => {
            let other = source(d);
            let part = excerpt(&other, d);
            let theirs = tokens(&part);
            if theirs.is_empty() || d.chance(40) {
                return format!("{text}\n\n{part}");
            }
            let from = d.below(theirs.len());
            let to = (from + some).min(theirs.len() - 1);
            cut(a, end, &part[theirs[from].0..theirs[to].1])
        }
    }
}
