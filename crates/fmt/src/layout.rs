use crate::roles::{Role, Roles, ends_operand, keyword_as_name};
use dream_ast::TokenKind::*;
use dream_ast::{Ast, Token, TokenKind};
use dream_base::SourceFile;

const WIDTH: usize = 4;

struct Level {
    open: TokenKind,
    inside: usize,
    close: usize,
    hanging: bool,
    tight: bool,
    head: Option<usize>,
    clauses: bool,
}
impl Level {
    fn new(open: TokenKind, inside: usize, close: usize, hanging: bool, tight: bool) -> Level {
        Level { open, inside, close, hanging, tight, head: None, clauses: false }
    }
}

struct Trailing {
    line: usize,
    at: usize,
    column: usize,
}

pub struct Layout<'a> {
    text: &'a str,
    base: u32,
    toks: &'a [Token],
    roles: Vec<Role>,
    out: String,
    line: usize,
    line_start: usize,
    indent: usize,
    levels: Vec<Level>,
    trailing: Vec<Trailing>,
}

fn is_clause(k: TokenKind) -> bool {
    matches!(k, KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere | KwInvariant | KwDecreases)
}
fn awaits_more(k: TokenKind) -> bool {
    matches!(k, Eq | Arrow | FatArrow | PlusEq | MinusEq | StarEq | SlashEq | PercentEq | AmpEq | PipeEq | CaretEq | ShlEq | ShrEq | PlusWEq | MinusWEq | StarWEq | PlusSEq | MinusSEq | Pipe | Minus | Dot | KwIs | KwAs | KwImplies)
        || dream_parse::continues_line(k) && !matches!(k, Question | Comma | KwElse | KwCatch)
}
fn columns(indentation: &str) -> usize {
    indentation.bytes().map(|b| if b == b'\t' { WIDTH } else { 1 }).sum()
}

struct Comment<'a> {
    text: &'a str,
    own_line: bool,
    blank_before: bool,
}

fn comments<'a>(gap: &'a str, out: &mut Vec<Comment<'a>>) -> usize {
    out.clear();
    let b = gap.as_bytes();
    let (mut i, mut newlines) = (0, 0);
    while i < b.len() {
        if b[i] != b'/' {
            newlines += (b[i] == b'\n') as usize;
            i += 1;
            continue;
        }
        let start = i;
        if b.get(i + 1) == Some(&b'/') {
            i = b[i..].iter().position(|c| *c == b'\n').map_or(b.len(), |n| i + n);
        } else {
            let mut depth = 0;
            loop {
                match &b[i..] {
                    [b'/', b'*', ..] => depth += 1,
                    [b'*', b'/', ..] => depth -= 1,
                    [] => break,
                    _ => {
                        i += 1;
                        continue;
                    }
                }
                i += 2;
                if depth == 0 {
                    break;
                }
            }
        }
        out.push(Comment { text: gap[start..i].trim_end(), own_line: newlines > 0, blank_before: newlines > 1 });
        newlines = 0;
    }
    newlines
}

impl<'a> Layout<'a> {
    pub fn new(file: &'a SourceFile, ast: &'a Ast) -> Layout<'a> {
        Layout {
            text: &file.text,
            base: file.base,
            toks: &ast.tokens,
            roles: Roles::of(ast),
            out: String::with_capacity(file.text.len() + file.text.len() / 8),
            line: 0,
            line_start: 0,
            indent: 0,
            levels: vec![Level::new(LBrace, 0, 0, true, false)],
            trailing: vec![],
        }
    }
    fn source(&self, lo: u32, hi: u32) -> &'a str {
        &self.text[(lo - self.base) as usize..(hi - self.base) as usize]
    }
    fn new_line(&mut self, blank: bool) {
        self.out.push('\n');
        self.line += 1;
        if blank {
            self.out.push('\n');
            self.line += 1;
        }
        self.line_start = self.out.len();
    }
    fn pad(&mut self, columns: usize) {
        self.out.extend(std::iter::repeat_n(' ', columns));
    }
    fn raw(&mut self, s: &str) {
        self.out.push_str(s);
        if let Some(last) = s.rfind('\n') {
            self.line += s.bytes().filter(|b| *b == b'\n').count();
            self.line_start = self.out.len() - (s.len() - last - 1);
        }
    }

    pub fn run(mut self) -> String {
        let mut found = vec![];
        let mut i = 0;
        let mut end = self.base;
        loop {
            let t = self.toks[i];
            let last = t.kind == Eof;
            let gap = self.source(end, if last { self.base + self.text.len() as u32 } else { t.lo });
            let after = if gap.is_empty() || gap == " " {
                found.clear();
                0
            } else {
                comments(gap, &mut found)
            };
            let breaks = i == 0 || t.nl || after > 0 || found.last().is_some_and(|c| c.text.starts_with("//"));
            let target = if breaks { self.line_indent(i) } else { self.indent };
            let opened = i > 0 && self.toks[i - 1].kind.is_open();
            for (k, c) in found.iter().enumerate() {
                let inside = if t.kind.is_close() { self.levels.last().unwrap().inside } else { target };
                self.comment(c, inside, opened && k == 0);
            }
            if last {
                break;
            }
            if breaks {
                if !self.out.is_empty() {
                    let blank = after > 1 && !t.kind.is_close() && !(opened && found.is_empty());
                    self.new_line(blank);
                }
                self.indent = target;
                self.pad(target * WIDTH);
            } else if if found.is_empty() { self.spaced(i) } else { !matches!(t.kind, Comma | Semi | RParen | RBracket) } {
                self.out.push(' ');
            }
            i = self.token(i);
            end = self.toks[i - 1].hi;
        }
        if !self.out.is_empty() {
            self.out.push('\n');
        }
        self.align()
    }

    fn comment(&mut self, c: &Comment, indent: usize, first_inside: bool) {
        if c.own_line || self.out.is_empty() {
            if !self.out.is_empty() {
                self.new_line(c.blank_before && !first_inside);
            }
            self.pad(indent * WIDTH);
        } else {
            if c.text.starts_with("//") {
                let column = self.out[self.line_start..].chars().count();
                self.trailing.push(Trailing { line: self.line, at: self.out.len(), column });
            }
            if !self.out.ends_with(['(', '[']) || c.text.starts_with("//") {
                self.out.push(' ');
            }
        }
        self.raw(c.text);
    }

    fn token(&mut self, i: usize) -> usize {
        let t = self.toks[i];
        if t.kind == StrHead {
            let mut depth = 0;
            let mut j = i;
            loop {
                match self.toks[j].kind {
                    StrHead => depth += 1,
                    StrTail => depth -= 1,
                    _ => {}
                }
                j += 1;
                if depth == 0 {
                    break;
                }
            }
            self.raw(self.source(t.lo, self.toks[j - 1].hi));
            return j;
        }
        if t.kind == LBrace && i > 0 && self.toks[i - 1].kind == Bang && self.roles[i - 1] == Role::Plain {
            self.macro_input(i, t.close_index());
            self.top().head = None;
            return t.close_index() + 1;
        }
        self.track(i);
        self.raw(self.source(t.lo, t.hi));
        i + 1
    }
    fn macro_input(&mut self, open: usize, close: usize) {
        let before = &self.text[..(self.toks[open].lo - self.base) as usize];
        let line = &before[before.rfind('\n').map_or(0, |n| n + 1)..];
        let old = columns(&line[..line.len() - line.trim_start().len()]);
        let new = self.indent * WIDTH;
        let mut i = open;
        while i <= close {
            let t = self.toks[i];
            if i > open {
                let mut gap = self.source(self.toks[i - 1].hi, t.lo);
                while let Some(n) = gap.find('\n') {
                    self.raw(gap[..n].trim_end());
                    self.new_line(false);
                    gap = &gap[n + 1..];
                    let text = gap.trim_start_matches([' ', '\t']);
                    if !text.starts_with(['\n', '\r']) {
                        self.pad((columns(&gap[..gap.len() - text.len()]) + new).saturating_sub(old));
                    }
                    gap = text;
                }
                self.raw(gap);
            }
            self.raw(self.source(t.lo, t.hi));
            i += 1;
        }
    }

    fn top(&mut self) -> &mut Level {
        self.levels.last_mut().unwrap()
    }
    fn tight_brace(&self, open: usize) -> bool {
        open > 0 && self.toks[open - 1].kind == Dot
    }
    fn track(&mut self, i: usize) {
        let k = self.toks[i].kind;
        let next = self.toks[i + 1];
        let indent = self.indent;
        if k.is_open() {
            let top = self.levels.last_mut().unwrap();
            let from = if k == LBrace { top.head.take().unwrap_or(indent) } else { indent };
            top.clauses &= k != LBrace;
            let tight = self.tight_brace(i);
            self.levels.push(Level::new(k, from + 1, from, next.nl, tight));
        } else if k.is_close() {
            if self.levels.len() > 1 {
                self.levels.pop();
            }
        } else if match k {
            KwIf | KwWhile | KwFor | KwMatch | KwLoop | KwImpl | KwStruct | KwEnum | KwTrait | KwService => true,
            KwFn => next.kind != LParen,
            _ => false,
        } {
            self.top().head.get_or_insert(indent);
        } else if is_clause(k) && self.top().head.is_some() {
            self.top().clauses = true;
        }
    }
    fn line_indent(&mut self, i: usize) -> usize {
        let t = self.toks[i];
        let base = self.indent;
        let previous = if i > 0 { self.toks[i - 1].kind } else { Semi };
        let plain = i > 0 && self.roles[i - 1] == Role::Plain;
        let next_apart = self.toks.get(i + 1).is_some_and(|n| n.ws || n.nl);
        let top = self.top();
        if t.kind.is_close() {
            return top.close;
        }
        if previous.is_open() || previous == Semi {
            return top.inside;
        }
        if t.kind == LBrace && let Some(head) = top.head {
            return head;
        }
        if matches!(t.kind, KwElse | KwCatch) && previous == RBrace {
            return base;
        }
        if top.open == LBrace {
            if top.head.is_some() && is_clause(t.kind) {
                top.clauses = true;
                return top.head.unwrap() + 1;
            }
            if top.clauses && previous == Comma {
                return top.head.unwrap_or(top.inside) + 2;
            }
            let continues = dream_parse::continues_line(t.kind) || t.kind == Minus && next_apart;
            if continues || awaits_more(previous) && plain {
                return top.inside + 1;
            }
            top.head = None;
            top.clauses = false;
            return top.inside;
        }
        top.inside + (top.hanging && previous != Comma) as usize
    }

    fn spaced(&self, i: usize) -> bool {
        let (p, t) = (self.toks[i - 1], self.toks[i]);
        let (was, role) = (self.roles[i - 1], self.roles[i]);
        if was == Role::Quoted || role == Role::Quoted {
            return t.ws;
        }
        let operand = (ends_operand(p.kind) || keyword_as_name(self.toks, i - 1) || was == Role::AngleClose) && was != Role::Word;
        match t.kind {
            _ if role == Role::AngleOpen => return false,
            _ if matches!(role, Role::AngleClose | Role::ImplClose | Role::PipeClose) && t.kind != PipePipe => return false,
            Comma | Semi | RParen | RBracket | Question | Colon => return false,
            Dot | DotDot | DotDotEq if operand => return false,
            Bang if role == Role::Plain => return false,
            RBrace => {
                return p.kind != LBrace && !self.levels.last().unwrap().tight;
            }
            LParen if operand && p.kind != RBrace => return false,
            LParen if p.kind == KwFn => return false,
            LBracket if operand && p.kind != RBrace => return false,
            _ => {}
        }
        match p.kind {
            At => was == Role::Word,
            LParen | LBracket | Dot | Dollar => false,
            LBrace => !self.tight_brace(i - 1),
            DotDot | DotDotEq => t.kind.is_keyword() || matches!(t.kind, FatArrow | Eq | LBrace),
            _ => !matches!(was, Role::Prefix | Role::AngleOpen | Role::PipeOpen),
        }
    }
    fn align(self) -> String {
        if self.trailing.len() < 2 {
            return self.out;
        }
        let mut out = String::with_capacity(self.out.len() + self.trailing.len() * 8);
        let mut copied = 0;
        for run in self.trailing.chunk_by(|a, b| a.line + 1 == b.line) {
            let column = run.iter().map(|t| t.column).max().unwrap();
            for t in run {
                out.push_str(&self.out[copied..t.at]);
                out.extend(std::iter::repeat_n(' ', column - t.column));
                copied = t.at;
            }
        }
        out + &self.out[copied..]
    }
}
