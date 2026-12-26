use crate::generated::QUOTED;
use crate::source::Span;
use crate::symbol::Symbol;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub lo: u32,
    pub hi: u32,
    pub val: u32,
    pub kind: TokenKind,
    pub nl: bool,
    pub ws: bool,
}
impl Token {
    pub fn span(self) -> Span {
        Span::new(self.lo, self.hi)
    }
    pub fn is_made(self) -> bool {
        self.lo & QUOTED != 0 || self.hi == 0
    }
    pub fn is_unwritten(self) -> bool {
        self.hi & !QUOTED == 0
    }
    pub fn sym(self) -> Symbol {
        debug_assert!(!self.kind.is_open());
        Symbol(self.val)
    }
    pub fn close_index(self) -> usize {
        debug_assert!(self.kind.is_open());
        self.val as usize
    }
    pub fn synth(kind: TokenKind, sym: Symbol, span: Span) -> Token {
        Token { lo: span.lo, hi: span.hi, val: sym.0, kind, nl: false, ws: true }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct TokenRange {
    pub start: u32,
    pub end: u32,
}
impl TokenRange {
    pub fn between(open: usize, close: usize) -> TokenRange {
        TokenRange { start: open as u32 + 1, end: close.max(open + 1) as u32 }
    }
    pub fn range(self) -> std::ops::Range<usize> {
        self.start as usize..self.end as usize
    }
    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum TokenKind {
    KwAs, KwAssert, KwAssume, KwBreak, KwCatch, KwComptime, KwConst, KwContinue, KwDefer, KwElse, KwEnsures, KwEnum, KwFail, KwFails, KwFalse, KwFn, KwFor, KwGhost, KwIf, KwImpl, KwImplies, KwIn, KwInvariant, KwIs, KwLet, KwLoop, KwMatch, KwMove, KwMut, KwNeeds, KwProvide, KwPub, KwQuote, KwRequires, KwReturn, KwService, KwStruct, KwTrait, KwTrue, KwTry, KwType, KwUse, KwVar, KwWhere, KwWhile, KwYield, KwForall, KwExists, KwDecreases, KwMacro,
    Ident, Int, Float, Str, StrHead, StrMid, StrTail, FmtSpec, ByteStr, Char, Byte, Label,
    LParen, RParen, LBracket, RBracket, LBrace, RBrace, Comma, Semi, Colon, Dot, DotDot, DotDotEq, Question, Arrow, FatArrow, At, Dollar, Hash, Tilde, Bang, Eq, EqEq, Ne, Lt, Le, Gt, Ge, Shl, Shr, ShlW, ShrW, Plus, Minus, Star, Slash, Percent, PlusW, MinusW, StarW, PlusS, MinusS, Amp, Pipe, Caret, AmpAmp, PipePipe, PlusEq, MinusEq, StarEq, SlashEq, PercentEq, AmpEq, PipeEq, CaretEq, ShlEq, ShrEq, PlusWEq, MinusWEq, StarWEq, PlusSEq, MinusSEq,
    GroupOpen, GroupClose, Unknown, Eof,
}
pub const KEYWORD_COUNT: u32 = 50;

impl TokenKind {
    #[inline]
    pub fn from_code(code: u8) -> TokenKind {
        assert!(code <= TokenKind::Eof as u8, "no token kind has the code {code}");
        unsafe { std::mem::transmute::<u8, TokenKind>(code) }
    }
    pub fn keyword(sym: Symbol) -> Option<TokenKind> {
        const KW: [TokenKind; KEYWORD_COUNT as usize] = {
            use TokenKind::*;
            [KwAs, KwAssert, KwAssume, KwBreak, KwCatch, KwComptime, KwConst, KwContinue, KwDefer, KwElse, KwEnsures, KwEnum, KwFail, KwFails, KwFalse, KwFn, KwFor, KwGhost, KwIf, KwImpl, KwImplies, KwIn, KwInvariant, KwIs, KwLet, KwLoop, KwMatch, KwMove, KwMut, KwNeeds, KwProvide, KwPub, KwQuote, KwRequires, KwReturn, KwService, KwStruct, KwTrait, KwTrue, KwTry, KwType, KwUse, KwVar, KwWhere, KwWhile, KwYield, KwForall, KwExists, KwDecreases, KwMacro]
        };
        KW.get(sym.0 as usize).copied()
    }
    #[inline]
    pub fn is_keyword(self) -> bool {
        (self as u32) < KEYWORD_COUNT
    }
    #[inline]
    pub fn can_be_a_name(self) -> bool {
        matches!(self, TokenKind::Ident | TokenKind::KwType | TokenKind::KwMacro | TokenKind::KwForall | TokenKind::KwExists)
    }
    #[inline]
    pub fn is_open(self) -> bool {
        matches!(self, TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace | TokenKind::GroupOpen)
    }
    #[inline]
    pub fn is_close(self) -> bool {
        matches!(self, TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::GroupClose)
    }
    pub fn closer(self) -> TokenKind {
        match self {
            TokenKind::LParen => TokenKind::RParen,
            TokenKind::LBracket => TokenKind::RBracket,
            TokenKind::LBrace => TokenKind::RBrace,
            _ => TokenKind::GroupClose,
        }
    }
    pub fn text(self) -> &'static str {
        use TokenKind::*;
        match self {
            KwAs => "as",
            KwAssert => "assert",
            KwAssume => "assume",
            KwBreak => "break",
            KwCatch => "catch",
            KwComptime => "comptime",
            KwConst => "const",
            KwContinue => "continue",
            KwDefer => "defer",
            KwElse => "else",
            KwEnsures => "ensures",
            KwEnum => "enum",
            KwFail => "fail",
            KwFails => "fails",
            KwFalse => "false",
            KwFn => "fn",
            KwFor => "for",
            KwGhost => "ghost",
            KwIf => "if",
            KwImpl => "impl",
            KwImplies => "implies",
            KwIn => "in",
            KwInvariant => "invariant",
            KwIs => "is",
            KwLet => "let",
            KwLoop => "loop",
            KwMatch => "match",
            KwMove => "move",
            KwMut => "mut",
            KwNeeds => "needs",
            KwProvide => "provide",
            KwPub => "pub",
            KwQuote => "quote",
            KwRequires => "requires",
            KwReturn => "return",
            KwService => "service",
            KwStruct => "struct",
            KwTrait => "trait",
            KwTrue => "true",
            KwTry => "try",
            KwType => "type",
            KwUse => "use",
            KwVar => "var",
            KwWhere => "where",
            KwWhile => "while",
            KwYield => "yield",
            KwForall => "forall",
            KwExists => "exists",
            KwDecreases => "decreases",
            KwMacro => "macro",
            LParen => "(",
            RParen => ")",
            LBracket => "[",
            RBracket => "]",
            LBrace => "{",
            RBrace => "}",
            Comma => ",",
            Semi => ";",
            Colon => ":",
            Dot => ".",
            DotDot => "..",
            DotDotEq => "..=",
            Question => "?",
            Arrow => "->",
            FatArrow => "=>",
            At => "@",
            Dollar => "$",
            Hash => "#",
            Tilde => "~",
            Bang => "!",
            Eq => "=",
            EqEq => "==",
            Ne => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            Shl => "<<",
            Shr => ">>",
            ShlW => "<<%",
            ShrW => ">>%",
            Plus => "+",
            Minus => "-",
            Star => "*",
            Slash => "/",
            Percent => "%",
            PlusW => "+%",
            MinusW => "-%",
            StarW => "*%",
            PlusS => "+|",
            MinusS => "-|",
            Amp => "&",
            Pipe => "|",
            Caret => "^",
            AmpAmp => "&&",
            PipePipe => "||",
            PlusEq => "+=",
            MinusEq => "-=",
            StarEq => "*=",
            SlashEq => "/=",
            PercentEq => "%=",
            AmpEq => "&=",
            PipeEq => "|=",
            CaretEq => "^=",
            ShlEq => "<<=",
            ShrEq => ">>=",
            PlusWEq => "+%=",
            MinusWEq => "-%=",
            PlusSEq => "+|=",
            MinusSEq => "-|=",
            StarWEq => "*%=",
            Ident => "identifier",
            Int => "integer",
            Float => "float",
            Str | StrHead | StrMid | StrTail => "string",
            FmtSpec => "format spec",
            ByteStr => "byte string",
            Char => "character",
            Byte => "byte",
            Label => "label",
            GroupOpen | GroupClose => "",
            Unknown => "unknown character",
            Eof => "end of file",
        }
    }
}

pub fn link_brackets(toks: &mut [Token], range: std::ops::Range<usize>) -> Option<usize> {
    link_and_count(toks, range).0
}

pub fn link_and_count(toks: &mut [Token], range: std::ops::Range<usize>) -> (Option<usize>, u32) {
    let mut stack: Vec<usize> = Vec::with_capacity(16);
    let mut bad = None;
    let mut strays = 0;
    for i in range.clone() {
        let k = toks[i].kind;
        if k.is_open() {
            toks[i].val = range.end as u32;
            stack.push(i);
        } else if k.is_close() {
            match stack.iter().rposition(|&o| toks[o].kind.closer() == k) {
                Some(p) => {
                    if p + 1 != stack.len() {
                        bad = bad.or(Some(*stack.last().unwrap()));
                    }
                    let o = stack[p];
                    strays += stack.len() - p - 1;
                    stack.truncate(p);
                    toks[o].val = i as u32;
                }
                None => {
                    strays += 1;
                    bad = bad.or(Some(i));
                }
            }
        }
    }
    (bad.or(stack.last().copied()), (strays + stack.len()) as u32)
}
