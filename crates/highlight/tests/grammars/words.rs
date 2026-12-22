use dream_ast::TokenKind;
use dream_highlight::{Class, keyword_class};
use dream_parse::word;

pub fn keywords() -> Vec<TokenKind> {
    kinds().into_iter().filter(|k| k.is_keyword()).collect()
}
fn kinds() -> Vec<TokenKind> {
    (0..=TokenKind::Eof as u8).map(TokenKind::from_code).collect()
}
pub fn keywords_of(class: Class) -> Vec<&'static str> {
    keywords().into_iter().filter(|k| keyword_class(*k) == class).map(TokenKind::text).collect()
}
pub fn operators() -> Vec<&'static str> {
    let first = TokenKind::DotDot as u8;
    let mut out: Vec<&str> = kinds().into_iter().filter(|k| *k as u8 >= first && (*k as u8) < TokenKind::GroupOpen as u8 && !matches!(k, TokenKind::At | TokenKind::Dollar)).map(TokenKind::text).collect();
    out.sort_by_key(|o| (std::cmp::Reverse(o.len()), *o));
    out
}
pub fn primitives() -> Vec<&'static str> {
    dream_sema::PRIMITIVES.iter().map(|s| s.as_str()).chain(["ptr", "Self"]).collect()
}
pub fn contextual() -> Vec<&'static str> {
    word::ALL.iter().map(|s| s.as_str()).collect()
}
pub fn pattern(text: &str) -> String {
    text.chars().flat_map(|c| if c.is_ascii_punctuation() && c != '_' { vec!['\\', c] } else { vec![c] }).collect()
}
pub fn any_of(words: &[&str]) -> String {
    words.iter().map(|w| pattern(w)).collect::<Vec<_>>().join("|")
}

#[test]
fn keywords_are_spelled_as_the_lexer_reads_them() {
    for k in keywords() {
        assert_eq!(TokenKind::keyword(dream_base::Symbol::intern(k.text())), Some(k), "{}", k.text());
    }
}
