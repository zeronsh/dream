mod class;
mod meanings;
mod print;
mod roles;
#[cfg(test)]
mod tests;
mod tokens;

pub use class::{Class, Modifiers, Style};
pub use tokens::keyword as keyword_class;
pub use meanings::{Meanings, failures};
pub use print::{ansi, html, json};

use dream_ast::{Ast, Token, TokenKind};
use dream_base::SourceFile;
use dream_parse::comments::comments;
use std::ops::Range;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mark {
    pub class: Class,
    pub modifiers: Modifiers,
}
impl From<Class> for Mark {
    fn from(class: Class) -> Mark {
        Mark { class, modifiers: Modifiers::NONE }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Piece {
    pub range: Range<usize>,
    pub class: Class,
    pub modifiers: Modifiers,
}

pub fn highlight(file: &SourceFile, ast: &Ast, meanings: Option<&Meanings>) -> Vec<Piece> {
    let mut marks: Vec<Mark> = (0..ast.tokens.len()).map(|i| tokens::token(&ast.tokens, i)).collect();
    roles::Roles::assign(ast, &mut marks);
    if let Some(m) = meanings {
        m.refine(&ast.tokens, &mut marks);
    }
    Pieces { text: &file.text, base: file.base as usize, out: Vec::with_capacity(ast.tokens.len()) }.of(&ast.tokens, &marks)
}

struct Pieces<'a> {
    text: &'a str,
    base: usize,
    out: Vec<Piece>,
}

impl Pieces<'_> {
    fn of(mut self, tokens: &[Token], marks: &[Mark]) -> Vec<Piece> {
        let mut end = 0;
        let mut found = vec![];
        for (t, m) in tokens.iter().zip(marks) {
            let (lo, hi) = (t.lo as usize - self.base, (t.hi as usize - self.base).min(self.text.len()));
            if lo > end {
                comments(&self.text[end..lo], &mut found);
                self.out.extend(found.iter().map(|c| Piece { range: end + c.at..end + c.at + c.text.len(), class: Class::Comment, modifiers: Modifiers::NONE }));
            }
            end = end.max(hi);
            match t.kind {
                TokenKind::Str | TokenKind::StrHead | TokenKind::StrMid | TokenKind::StrTail | TokenKind::ByteStr | TokenKind::Char | TokenKind::Byte => self.text_token(t.kind, lo, hi, m.class),
                TokenKind::FmtSpec => self.add(lo - self.text[..lo].ends_with(':') as usize..hi, (*m).into()),
                _ => self.add(lo..hi, (*m).into()),
            }
        }
        self.out
    }
    fn add(&mut self, range: Range<usize>, (class, modifiers): (Class, Modifiers)) {
        if !range.is_empty() {
            self.out.push(Piece { range, class, modifiers });
        }
    }
    fn plain(&mut self, range: Range<usize>, class: Class) {
        self.add(range, (class, Modifiers::NONE));
    }
    fn text_token(&mut self, kind: TokenKind, mut lo: usize, mut hi: usize, class: Class) {
        let text = self.text;
        if text[lo..hi].starts_with('r') {
            return self.plain(lo..hi, class);
        }
        if matches!(kind, TokenKind::StrMid | TokenKind::StrTail) && text[lo..hi].starts_with('}') {
            self.plain(lo..lo + 1, Class::Interpolation);
            lo += 1;
        }
        let opens = matches!(kind, TokenKind::StrMid | TokenKind::StrHead) && text[lo..hi].ends_with('{');
        hi -= opens as usize;
        while let Some(at) = text[lo..hi].find('\\').map(|n| lo + n) {
            self.plain(lo..at, class);
            lo = at + escape_length(&text[at..hi]);
            self.plain(at..lo, Class::Escape);
        }
        self.plain(lo..hi, class);
        if opens {
            self.plain(hi..hi + 1, Class::Interpolation);
        }
    }
}

impl From<Mark> for (Class, Modifiers) {
    fn from(m: Mark) -> (Class, Modifiers) {
        (m.class, m.modifiers)
    }
}

fn escape_length(text: &str) -> usize {
    let mut chars = text.char_indices().skip(1);
    let length = match chars.next() {
        Some((_, 'x')) => text[2..].bytes().take(2).take_while(u8::is_ascii_hexdigit).count() + 2,
        Some((_, 'u')) if text[2..].starts_with('{') => text.find('}').map_or(text.len(), |n| n + 1),
        Some((i, c)) => i + c.len_utf8(),
        None => 1,
    };
    length.min(text.len())
}
