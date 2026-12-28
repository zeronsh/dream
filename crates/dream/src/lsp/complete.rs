use dream_base::Text;
use super::answers::{Answers, is_word, word_around};
use crate::analysis::{Texts, program_around};
use dream_ast::token::TokenKind::{self, *};
use crate::live::{self, Wanted};
use crate::process;
use dream_ast::Token;
use dream_base::json::Json;
use dream_highlight::Class;
use dream_sema::choices::{Choice, Choices, EVERYWHERE, HERE, NEAR, Place};
use dream_sema::uses::Meaning;
use dream_thir::{DefId, DefKind, FnFlavor, Program};
use std::path::{Path, PathBuf};

const CURSOR: &str = "cursor__";
const NAME_ONLY: &str = "DREAM_NAME_ONLY";

const ATTRIBUTES: [&str; 9] = ["derive", "folded", "inline", "noinline", "cold", "ordered", "align", "lends", "format"];
const ITEMS: [&str; 15] = ["fn", "struct", "enum", "trait", "service", "impl", "const", "type", "use", "pub", "test", "law", "macro", "comptime", "linear"];
const MEMBERS: [&str; 5] = ["fn", "pub", "const", "type", "comptime"];
const CLAUSES: [&str; 5] = ["needs", "fails", "requires", "ensures", "where"];
const STATEMENTS: [&str; 14] = ["let", "var", "for", "while", "return", "become", "break", "continue", "defer", "provide", "fail", "assert", "yield", "expect"];
const EXPRESSIONS: [&str; 8] = ["if", "match", "loop", "try", "move", "mut", "true", "false"];
const AFTER_VALUES: [&str; 6] = ["else", "catch", "is", "as", "in", "by"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Spot {
    File,
    Members,
    Head,
    Derive,
    Attribute,
    Statement,
    Expression,
    AfterValue,
    Arm,
    Open,
    Declaration,
    Name,
}

fn ends_value(k: TokenKind) -> bool {
    matches!(k, Ident | Int | Float | Str | StrTail | Char | RParen | RBracket | RBrace | Question | KwTrue | KwFalse)
}

fn spot(tokens: &[Token]) -> Spot {
    let Some(last) = tokens.last() else { return Spot::File };
    let mut open = vec![];
    let mut start = 0;
    for (i, t) in tokens.iter().enumerate() {
        match t.kind {
            LBrace | LParen | LBracket => {
                let owner = tokens[start..i].iter().map(|t| t.kind).find(|k| matches!(k, KwFn | KwImpl | KwTrait | KwService | KwStruct | KwEnum | KwUse | KwMatch | KwCatch));
                open.push((t.kind, owner, i));
                if t.kind == LBrace {
                    start = i + 1;
                }
            }
            RBrace | RParen | RBracket => {
                let closed = open.pop();
                if closed.is_some_and(|o| o.0 == LBrace) && !matches!(tokens.get(i + 1).map(|t| t.kind), Some(KwElse | KwCatch | Dot)) {
                    start = i + 1;
                }
            }
            Semi => start = i + 1,
            _ => {}
        }
    }
    let derives = |i: usize| i >= 2 && tokens[i - 2].kind == At && tokens[i - 1].kind == Ident && tokens[i - 1].sym().as_str() == "derive";
    let head = tokens[start..].iter().any(|t| matches!(t.kind, KwFn));
    match open.last() {
        _ if last.kind == At => Spot::Attribute,
        Some((LParen, _, i)) if derives(*i) => Spot::Derive,
        None if head && ends_value(last.kind) => Spot::Head,
        None => Spot::File,
        Some((LBrace, Some(KwImpl | KwTrait | KwService), _)) if head && ends_value(last.kind) => Spot::Head,
        Some((LBrace, Some(KwImpl | KwTrait | KwService), _)) => Spot::Members,
        Some((LBrace, Some(KwStruct | KwEnum | KwUse), _)) => Spot::Declaration,
        _ if matches!(last.kind, KwLet | KwVar | KwFor | KwFn | KwStruct | KwEnum | KwTrait | KwService | KwType | KwConst | KwMacro) => Spot::Name,
        _ if last.kind == Pipe && !tokens[..tokens.len() - 1].last().is_some_and(|t| ends_value(t.kind)) => Spot::Name,
        Some((LBrace, Some(KwMatch | KwCatch), _)) if matches!(last.kind, LBrace | RBrace | Comma) => Spot::Arm,
        Some((LBrace, ..)) if matches!(last.kind, LBrace | RBrace | Semi) => Spot::Statement,
        _ => Spot::Expression,
    }
}

fn new_line_before(tokens: &[Token], n: usize) -> bool {
    tokens.get(n).is_none_or(|t| t.nl) && tokens[..n].last().is_none_or(|t| t.kind != Dot)
}
fn opens(before: &[Token]) -> bool {
    let line = before.iter().rposition(|t| t.nl).unwrap_or(0);
    let line = &before[line..];
    line.iter().rposition(|t| matches!(t.kind, KwIf | KwWhile | KwFor | KwMatch)).is_some_and(|i| !line[i..].iter().any(|t| t.kind == LBrace))
}

fn spot_at(text: &str, at: usize) -> Spot {
    let tokens = dream_parse::lexer::lex(text, 0).tokens;
    let n = tokens.partition_point(|t| (t.lo as usize) < at);
    let ends = tokens.get(n + 1).is_none_or(|t| t.nl || t.kind == Eof);
    match spot(&tokens[..n]) {
        Spot::Expression if new_line_before(&tokens, n) => match tokens[..n].iter().rfind(|t| t.nl || t.kind == FatArrow) {
            Some(t) if t.kind == FatArrow => Spot::Arm,
            _ => Spot::Statement,
        },
        Spot::Expression if ends && opens(&tokens[..n]) => Spot::Open,
        Spot::Expression if n > 0 && ends_value(tokens[n - 1].kind) => Spot::AfterValue,
        s => s,
    }
}

fn keywords(spot: Spot, place: Option<Place>) -> Vec<&'static str> {
    if !matches!(place, None | Some(Place::Value)) {
        return vec![];
    }
    let words: &[&[&str]] = match spot {
        Spot::File => &[&ITEMS],
        Spot::Members => &[&MEMBERS],
        Spot::Head => &[&CLAUSES],
        Spot::Statement => &[&STATEMENTS, &EXPRESSIONS],
        Spot::Expression | Spot::Open => &[&EXPRESSIONS],
        Spot::AfterValue => &[&AFTER_VALUES],
        Spot::Declaration | Spot::Derive | Spot::Arm | Spot::Name | Spot::Attribute => &[],
    };
    words.concat()
}

fn kind_of(p: &Program, c: &Choice, place: Place) -> u32 {
    match c.meaning {
        Some(Meaning::Def(d)) => match p.defs[d].kind {
            DefKind::Module => 9,
            DefKind::Struct | DefKind::Alias => 22,
            DefKind::Enum => 13,
            DefKind::Trait | DefKind::Service => 8,
            DefKind::Const => 21,
            _ if place == Place::Member && p.fns.get(&d).is_some_and(|f| f.has_self) => 2,
            _ => 3,
        },
        Some(Meaning::Variant(..)) => 20,
        Some(Meaning::Field(..)) => 5,
        Some(Meaning::TypeParam) => 25,
        Some(Meaning::Local { .. }) => 6,
        None if place == Place::Member => 5,
        None => 22,
    }
}

struct Writer<'a> {
    answers: Answers<'a>,
    p: &'a Program,
    place: Place,
    snippets: bool,
    follows: Option<u8>,
}

impl Writer<'_> {
    fn call(&self, name: &str, d: DefId) -> Option<String> {
        let f = self.p.fns.get(&d)?;
        if f.flavor == FnFlavor::Macro {
            return Some(format!("{name}!"));
        }
        let shown = &f.params[(f.has_self && self.place == Place::Member) as usize..];
        Some(if shown.is_empty() { format!("{name}()") } else { format!("{name}($0)") })
    }
    fn insert(&self, c: &Choice) -> Option<String> {
        if !matches!(self.place, Place::Value | Place::Member | Place::Pattern) || matches!(self.follows, Some(b'(' | b'{' | b'!')) {
            return None;
        }
        let name = c.name.as_str();
        match c.meaning? {
            Meaning::Def(d) if self.p.defs[d].kind == DefKind::Fn => self.call(name, d),
            Meaning::Variant(d, i) => {
                let v = &self.p.adts.get(&d)?.variants[i as usize];
                match () {
                    _ if v.fields.is_empty() => None,
                    _ if v.tuple => Some(format!("{name}($0)")),
                    _ if self.place == Place::Pattern => Some(format!("{name} {{ {}$0 }}", v.fields.iter().map(|f| f.name.to_string()).collect::<Vec<_>>().join(", "))),
                    _ => Some(format!("{name} {{ $0 }}")),
                }
            }
            _ => None,
        }
    }
    fn item(&self, c: &Choice) -> Json {
        let detail = match c.meaning {
            Some(Meaning::Def(d)) if self.p.defs[d].kind != DefKind::Module => self.answers.header(d),
            Some(Meaning::Variant(d, i)) => format!("{}.{}", self.p.defs[d].name, self.answers.variant_code(d, i)),
            _ => c.ty.clone().unwrap_or_default(),
        };
        let mut fields = vec![("label", Json::from(c.name.as_str())), ("kind", kind_of(self.p, c, self.place).into()), ("sortText", format!("{}{}", c.distance, c.name).into())];
        if !detail.is_empty() {
            fields.push(("detail", detail.into()));
        }
        if let Some(Meaning::Def(d)) = c.meaning {
            let notes = self.answers.notes_of(d);
            if !notes.is_empty() {
                fields.push(("documentation", notes.into()));
            }
        }
        match self.insert(c) {
            Some(text) if self.snippets => fields.extend([("insertText", text.into()), ("insertTextFormat", 2u32.into())]),
            Some(text) if !text.contains("$0") => fields.push(("insertText", text.into())),
            _ => {}
        }
        Json::Object(fields.into_iter().map(|(n, x)| (n.to_owned(), x)).collect())
    }
}

fn derives(p: &Program) -> Vec<Choice> {
    let camel = |name: &str| name.split('_').map(|w| w[..1].to_uppercase() + &w[1..]).collect::<String>();
    let names = p.defs.iter().filter(|d| d.kind == DefKind::Fn).filter_map(|d| d.name.as_str().strip_prefix("derive_")).filter(|n| !n.contains('#') && !n.is_empty());
    names.map(|n| Choice { name: dream_base::Symbol::intern(&camel(n)), meaning: None, ty: None, distance: HERE }).collect()
}

fn own_attributes(p: &Program) -> Vec<&'static str> {
    let macros = p.fns.iter().filter(|(_, f)| f.flavor == FnFlavor::Macro && f.params.len() == 2);
    macros.map(|(d, _)| p.defs[*d].name.as_str()).filter(|n| !n.contains('#')).collect()
}

fn marked_clause(before: &str) -> Option<TokenKind> {
    let tokens = dream_parse::lexer::lex(before, 0).tokens;
    let last = tokens.iter().rfind(|t| !matches!(t.kind, Ident | Comma | Dot | Eof))?;
    matches!(last.kind, KwNeeds | KwFails).then_some(last.kind)
}

fn plain(names: impl Iterator<Item = impl Into<Json>>, kind: u32) -> Json {
    names.map(|n| Json::object([("label", n.into()), ("kind", kind.into())])).collect::<Vec<_>>().into()
}

fn modules_beside(path: &Path, before: &str) -> Vec<String> {
    let tokens = dream_parse::lexer::lex(before, 0).tokens;
    let from = tokens.iter().rposition(|t| t.kind == KwUse).map_or(tokens.len(), |i| i + 1);
    let mut directory = program_around(path, || before).as_deref().unwrap_or(path).parent().unwrap_or(Path::new("")).to_owned();
    directory.extend(tokens[from..].iter().filter(|t| t.kind == Ident).map(|t| t.sym().as_str()));
    let modules = std::fs::read_dir(directory).into_iter().flatten().flatten().filter_map(|e| {
        let file = e.path();
        let name = file.file_stem()?.to_str()?.to_owned();
        let holds = |d: &Path| std::fs::read_dir(d).is_ok_and(|mut l| l.any(|e| e.is_ok_and(|e| e.path().extension().is_some_and(|x| x == "dream"))));
        let is_module = if file.is_dir() { file.extension().is_none() && holds(&file) } else { file.extension().is_some_and(|x| x == "dream") && file != path && name != "main" };
        (is_module && name.bytes().all(is_word)).then_some(name)
    });
    modules.collect()
}

fn hidden(text: &str, word: std::ops::Range<usize>, path: &Path) -> bool {
    let pieces = crate::highlight::from_tokens(path, text.into());
    pieces.iter().find(|p| p.range.start < word.end && word.start < p.range.end).is_some_and(|p| matches!(p.class, Class::Comment | Class::String | Class::Char | Class::Number | Class::Escape))
}

pub fn complete(program: Option<&Path>, files: &[PathBuf], texts: Texts, at: usize, snippets: bool, keeps: bool, asked: &str) -> Result<Json, String> {
    let ready = live::ready(program, files, &texts, keeps, asked)?;
    let path = files[0].as_path();
    let text = texts.get(path).cloned().ok_or("no text")?;
    let word = word_around(&text, at);
    if text.as_bytes().get(word.start).is_some_and(|b| b.is_ascii_digit() && word.start < at) {
        return Ok(Json::List(vec![]));
    }
    let (before, after) = (&text[..word.end], &text[word.end..]);
    let marked = format!("{before}{CURSOR}{after}");
    if hidden(&marked, word.start..word.end + CURSOR.len(), path) {
        return Ok(Json::List(vec![]));
    }
    let spot = spot_at(&marked, word.start);
    let ask = |text: String| {
        let mut texts = texts.clone();
        texts.insert(path.to_owned(), Text::from(text));
        ready.look(&texts, Wanted::Choices(path, word.start))
    };
    let named = text[word.clone()].starts_with(|c: char| c.is_ascii_uppercase());
    if spot == Spot::Attribute {
        let seen = ask(marked)?;
        let mut own = own_attributes(seen.known.program());
        own.sort_unstable();
        own.dedup();
        let above = text[..word.start].trim_end().trim_end_matches('@').trim();
        let begins = matches!(above, "" | "@trusted").then_some("small");
        return Ok(plain(ATTRIBUTES.iter().copied().chain(begins).chain(own), 14));
    }
    if spot == Spot::Name && !named {
        return Ok(Json::List(vec![]));
    }
    let is_plain = std::env::var_os(NAME_ONLY).is_some();
    let guess = match spot {
        Spot::Arm if !is_plain => Some(" => {}"),
        Spot::Open if !is_plain => Some(" {}"),
        _ => None,
    };
    let mut seen = ask(guess.map_or(marked, |more| format!("{before}{CURSOR}{more}{after}")))?;
    if seen.choices.is_none() && guess.is_some() {
        process::read_again(asked).map_err(|e| e.to_string())?;
        return Err(process::start_over(NAME_ONLY));
    }
    let found = seen.choices.take();
    let place = found.as_ref().map(|f| f.place);
    let mut words = keywords(spot, place);
    if spot == Spot::Head && place.is_some() {
        words = CLAUSES.to_vec();
    }
    let Choices { place, mut all } = match found {
        _ if spot == Spot::Derive => Choices { place: Place::Type, all: derives(seen.known.program()) },
        Some(f) => f,
        None => Choices { place: Place::Value, all: vec![] },
    };
    let p = seen.known.program();
    let clause = marked_clause(&text[..word.start]);
    all.retain(|c| match c.meaning {
        Some(Meaning::Def(d)) => match p.defs[d].kind {
            DefKind::Trait => place != Place::Value,
            DefKind::Service => clause != Some(KwFails),
            DefKind::Module => true,
            _ => clause != Some(KwNeeds),
        },
        _ => clause != Some(KwNeeds),
    });
    if place == Place::Import {
        let file = path.file_stem().and_then(|n| n.to_str());
        all.retain(|c| !matches!(c.meaning, Some(Meaning::Def(d)) if p.defs[d].kind == DefKind::Module && Some(c.name.as_str()) == file));
    }
    let w = Writer { answers: Answers::new(&seen), p, place, snippets, follows: after.trim_start_matches(' ').bytes().next() };
    let mut out: Vec<Json> = words.iter().map(|k| Json::object([("label", (*k).into()), ("kind", 14u32.into()), ("sortText", format!("{}{k}", if spot == Spot::Head { NEAR } else { EVERYWHERE }).into())])).collect();
    out.extend(all.iter().map(|c| w.item(c)));
    if place == Place::Import {
        let known: Vec<String> = out.iter().filter_map(|c| Some(c.get("label").text()?.to_owned())).collect();
        out.extend(plain(modules_beside(path, &text[..word.start]).into_iter().filter(|m| !known.contains(m)), 9).list().iter().cloned());
    }
    out.sort_by(|a, b| a.get("sortText").text().cmp(&b.get("sortText").text()));
    Ok(out.into())
}
