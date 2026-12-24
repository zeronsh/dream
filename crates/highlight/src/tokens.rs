use crate::{Class, Mark, Modifiers};
use dream_ast::token::{Token, TokenKind};
use dream_ast::TokenKind::*;
use dream_base::{FxHashSet, Symbol, sym};
use dream_parse::word;
use dream_sema::PRIMITIVES;

const LONGEST_CLAUSE: usize = 32;

pub fn is_contract(k: TokenKind) -> bool {
    matches!(k, KwRequires | KwEnsures | KwInvariant | KwDecreases | KwAssert | KwAssume | KwGhost | KwForall | KwExists | KwImplies)
}

pub fn keyword(k: TokenKind) -> Class {
    match k {
        KwTrue | KwFalse => Class::Literal,
        k if is_contract(k) => Class::Contract,
        _ => Class::Keyword,
    }
}

fn starts_upper(s: &str) -> bool {
    s.trim_start_matches('_').starts_with(|c: char| c.is_uppercase())
}
pub fn is_constant_name(s: &str) -> bool {
    s.len() > 1 && starts_upper(s) && !s.contains(|c: char| c.is_lowercase())
}

pub fn shape(name: Symbol) -> Class {
    let text = name.as_str();
    match name {
        sym::SELF_VALUE => Class::Receiver,
        sym::SELF_TYPE => Class::Primitive,
        sym::SOME | sym::NONE | sym::OK | sym::ERR => Class::Variant,
        n if PRIMITIVES.contains(&n) || n == sym::PTR => Class::Primitive,
        _ if is_constant_name(text) => Class::Constant,
        _ if starts_upper(text) => Class::Type,
        _ => Class::Variable,
    }
}

fn declared_by(k: TokenKind) -> Option<Class> {
    Some(match k {
        KwFn => Class::Function,
        KwStruct | KwEnum | KwType => Class::Type,
        KwTrait => Class::Trait,
        KwService => Class::Effect,
        KwConst => Class::Constant,
        KwMacro => Class::Macro,
        _ => return None,
    })
}

fn in_clause(before: &[Token]) -> Option<Class> {
    let clause = before.iter().rev().take(LONGEST_CLAUSE).find(|t| !matches!(t.kind, Ident | Comma | Dot))?;
    match clause.kind {
        KwNeeds => Some(Class::Effect),
        KwFails => Some(Class::Error),
        _ => None,
    }
}

pub fn is_word_of_c(before: &[Token], name: Symbol, after: &[Token]) -> bool {
    let kind = |i: usize| after.get(i).map_or(Eof, |t| t.kind);
    let is_union = |i: usize| kind(i) == Ident && kind(i + 1) == LBrace && !after[i].nl;
    match name {
        sym::FOREIGN => matches!(kind(0), Str | KwFn | KwStruct | KwEnum | KwType | KwLet) && !after[0].nl || kind(0) == Ident && after[0].sym() == sym::UNION && is_union(1),
        sym::ASM => kind(0) == Ident && kind(1) == KwFn && !after[0].nl,
        sym::UNION => is_union(0),
        sym::OUT_WORD => kind(0) == Ident && kind(1) == Colon && matches!(before.last().map(|t| t.kind), Some(LParen | Comma)),
        sym::WHEN => kind(0) == Ident && in_clause(before) == Some(Class::Error),
        _ => kind(0) == KwFn && before.last().is_some_and(|p| p.kind == Ident && p.sym() == sym::ASM) && !after[0].nl,
    }
}

fn name(before: &[Token], t: Token, after: &[Token]) -> Mark {
    let kind = |i: usize| after.get(i).map_or(Eof, |t| t.kind);
    let previous = before.last().map_or(Eof, |t| t.kind);
    let guess = shape(t.sym());
    let is_quoted = matches!((t.sym(), kind(0)), (sym::ONCE | sym::STATIC, KwFn) | (sym::VIEW | sym::BECOME | word::ANY | sym::COMES_FROM, Ident)) && !after[0].nl;
    let is_quoted = is_quoted || t.sym() == sym::SHARED && kind(0) == Ident && !after[0].nl && in_clause(before) == Some(Class::Effect);
    let is_clause = t.sym() == sym::COMES_FROM && kind(0) == LParen && after[0].ws && !after[0].nl;
    if is_quoted || is_clause || is_word_of_c(before, t.sym(), after) {
        return Class::Keyword.into();
    }
    if previous == Ident && before.last().is_some_and(|p| p.sym() == sym::UNION) && kind(0) == LBrace {
        return Mark { class: Class::Type, modifiers: Modifiers::DECLARATION };
    }
    if let Some(class) = declared_by(previous) {
        return Mark { class, modifiers: Modifiers::DECLARATION };
    }
    if guess == Class::Type
        && let Some(class) = in_clause(before)
    {
        return class.into();
    }
    let class = match (previous, kind(0)) {
        (_, Dot) if t.sym() == sym::ERR => Class::Effect,
        (At, _) => Class::Attribute,
        (_, Bang) if kind(1) == LBrace && !after[0].ws && !after[0].nl => Class::Macro,
        (Dot, LParen) if guess != Class::Type => Class::Method,
        (Dot, _) if guess == Class::Type => {
            let of_type = before.len() >= 2 && before[before.len() - 2].kind == Ident && matches!(shape(before[before.len() - 2].sym()), Class::Type);
            if of_type { Class::Variant } else { Class::Type }
        }
        (Dot, _) if guess != Class::Constant => Class::Field,
        (_, LParen) if guess == Class::Type => Class::Variant,
        (_, LParen) if guess == Class::Variable => Class::Function,
        _ => guess,
    };
    class.into()
}

pub fn token(tokens: &[Token], i: usize) -> Mark {
    let t = tokens[i];
    let previous = if i > 0 { tokens[i - 1].kind } else { Eof };
    match t.kind {
        Ident => return name(&tokens[..i], t, &tokens[i + 1..]),
        k if k.is_keyword() && previous == Dot && !t.nl => if tokens.get(i + 1).is_some_and(|n| n.kind == LParen) { Class::Method } else { Class::Field },
        k if k.is_keyword() => keyword(k),
        Int if previous == Dot && !t.ws => Class::Field,
        Int | Float => Class::Number,
        Str | StrHead | StrMid | StrTail | ByteStr => Class::String,
        FmtSpec => Class::Format,
        Char | Byte => Class::Char,
        Label => Class::Label,
        LParen | RParen | LBracket | RBracket | LBrace | RBrace | Comma | Semi | Colon | Dot => Class::Punctuation,
        At => Class::Attribute,
        Dollar => Class::Interpolation,
        Bang if i > 0 && !t.ws && previous == Ident && tokens.get(i + 1).is_some_and(|n| n.kind == LBrace) => Class::Macro,
        _ => Class::Operator,
    }
    .into()
}

#[derive(Default)]
pub struct Named {
    pub effects: FxHashSet<Symbol>,
    pub errors: FxHashSet<Symbol>,
    pub traits: FxHashSet<Symbol>,
    pub variants: FxHashSet<Symbol>,
    pub types: FxHashSet<Symbol>,
}
impl Named {
    pub fn class(&self, name: Symbol) -> Option<Class> {
        if self.variants.contains(&name) && !self.types.contains(&name) {
            return Some(Class::Variant);
        }
        let sets = [(&self.effects, Class::Effect), (&self.errors, Class::Error), (&self.traits, Class::Trait)];
        sets.into_iter().find(|s| s.0.contains(&name)).map(|s| s.1)
    }
}
