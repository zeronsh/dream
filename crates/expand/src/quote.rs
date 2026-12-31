use crate::compile::{Func, Op};
use crate::eval::{Evaluator, Mark, R};
use crate::iter::{IterState, shared};
use crate::value::*;
use crate::world::ModId;
use dream_ast::token::{TokenKind, link_brackets};
use dream_ast::{Token, TokenRange};
use dream_base::generated::quoted;
use dream_base::source::MADE;
use dream_base::written::{TAKEN_BY, render};
use dream_base::{Span, Symbol, sym};
use std::rc::Rc;

fn source_span(t: &Tokens) -> Option<Span> {
    let items = t.items();
    let (a, b) = (items.first()?, items.last()?);
    let whole = !t.rc.is_apart && !a.span().is_none() && !a.span().is_made() && !b.span().is_made() && t.rc.in_order_until(t.lo as usize) >= t.hi as usize && b.hi - a.lo < 1 << 26;
    whole.then(|| a.span().to(b.span()))
}
pub fn located(c: &Code, span: Span) -> Code {
    let pieces = c.rc.iter().map(|p| match p {
        Piece::Quoted(t) => Piece::Token(Token { lo: span.lo, hi: span.hi, ..*t }),
        Piece::Code(c, lead) => Piece::Code(located(c, span), *lead),
        Piece::Part(c, lead) => Piece::Part(located(c, span), *lead),
        p => p.clone(),
    });
    Code::new(pieces.collect())
}
impl Evaluator<'_> {
    pub fn tokens_text(&self, t: &Tokens) -> String {
        match (t.items(), source_span(t)) {
            ([], _) => String::new(),
            (_, Some(span)) if let Some(w) = self.written.as_ref().filter(|w| w.holds(span)) => w.text(span).to_owned(),
            (items, Some(span)) if span.lo < MADE && span.lo >= self.world.sm.end_of_texts() => render(items),
            (_, Some(span)) => self.world.sm.text(span).to_owned(),
            (items, None) => render(items),
        }
    }
    pub fn token_offset(&self, t: &Tokens, i: usize) -> usize {
        let items = t.items();
        match (items.get(i), source_span(t)) {
            (None, _) => self.tokens_text(t).len(),
            (Some(x), Some(span)) => (x.lo - span.lo) as usize,
            (Some(_), None) => t.rc.start(t.lo as usize + i) - t.rc.start(t.lo as usize),
        }
    }
    pub fn code_text(&self, c: &Code) -> String {
        render(&self.laid_flat(c))
    }
    pub fn type_text(&self, t: &TypeInfo) -> String {
        render(t.code.items())
    }
    pub fn code_span(&self, c: &Code) -> Span {
        let mut span: Option<Span> = None;
        let mut add = |s: Span| {
            if !s.is_none() {
                span = Some(span.map_or(s, |x| if s.lo.abs_diff(x.lo) < 1 << 24 { x.to(s) } else { x }));
            }
        };
        for p in c.rc.iter() {
            match p {
                Piece::Token(t) => add(t.span()),
                Piece::Quoted(_) => {}
                Piece::Slice(t, _) => add(t.span()),
                Piece::Code(c, _) | Piece::Part(c, _) => add(self.code_span(c)),
            }
        }
        span.unwrap_or(Span::NONE)
    }

    pub fn marked(&mut self, base: Symbol, module: ModId) -> Symbol {
        if let Some(s) = self.mark_cache.get(&(base, module)) {
            return *s;
        }
        let origin = self.inside.get(&base).copied().unwrap_or((base, module));
        let marks = if matches!(self.mark, Mark::Site(_)) { &mut self.marks } else { &mut self.inside };
        let mut s = Symbol::intern(&format!("{base}#{}", self.mark));
        if marks.contains_key(&s) {
            s = Symbol::intern(&format!("{base}#{}.{}", self.mark, module.0));
        }
        marks.insert(s, origin);
        self.mark_cache.insert((base, module), s);
        s
    }

    pub fn quote(&mut self, f: &Rc<Func>, ops: &[Op], out: &mut Vec<Piece>) -> R<()> {
        for op in ops {
            self.burn(1)?;
            match op {
                Op::Token(t) => out.push(Piece::Quoted(*t)),
                Op::Name(t) => {
                    if let Some(Piece::Quoted(n)) = out.last_mut()
                        && !t.ws
                        && matches!(n.kind, TokenKind::Int | TokenKind::Float)
                        && (IntTy::named(t.sym().as_str()).is_some() || matches!(t.sym(), sym::F16 | sym::F32 | sym::F64))
                    {
                        n.val = Symbol::intern(&format!("{}{}", n.sym(), t.sym())).0;
                        continue;
                    }
                    let s = self.marked(t.sym(), f.module);
                    out.push(Piece::Quoted(Token { val: s.0, ..*t }));
                }
                Op::Splice { node, fields, name, commas, at } => {
                    let mut v = self.eval(f, *node)?;
                    let mut rest = &fields[..];
                    while let [(_, field), more @ ..] = rest {
                        let Some(next) = self.member(&v, field.sym()) else { break };
                        v = next;
                        rest = more;
                    }
                    let at = Token { nl: at.nl, ws: at.ws, ..*at };
                    self.splice(out, &v, *name && rest.is_empty(), *commas, &at)?;
                    for (dot, field) in rest {
                        out.push(Piece::Quoted(*dot));
                        out.push(Piece::Quoted(*field));
                    }
                }
                Op::For { pat, iter, body, commas, at } => {
                    let source = self.eval(f, *iter)?;
                    let it = self.iterator(source)?;
                    let mut first = true;
                    while let Some(v) = self.advance(&it)? {
                        if !self.bind(pat, v)? {
                            return self.trapped("the element does not match the pattern of `$for`");
                        }
                        let mut inner = vec![];
                        self.quote(f, body, &mut inner)?;
                        self.charge(inner.len() * 24)?;
                        let lead = Lead { nl: if first { at.nl } else { !commas }, ws: at.ws || !first };
                        inline(out, inner, lead);
                        first = false;
                    }
                    if first {
                        out.push(Piece::Code(Code::default(), Lead { nl: at.nl, ws: false }));
                    }
                }
                Op::If { arms, els, at } => {
                    let mut chosen = &els[..];
                    for (c, body) in arms {
                        match self.eval(f, *c)? {
                            Value::Bool(true) => {
                                chosen = body;
                                break;
                            }
                            Value::Bool(false) => {}
                            v => {
                                let what = v.describe();
                                return self.trapped(format!("`$if` needs a bool, found {what}"));
                            }
                        }
                    }
                    let mut inner = vec![];
                    self.quote(f, chosen, &mut inner)?;
                    inline(out, inner, Lead { nl: at.nl, ws: at.ws });
                }
            }
        }
        Ok(())
    }
    fn member(&mut self, v: &Value, name: Symbol) -> Option<Value> {
        match v {
            Value::Struct(r) => self.world.adt(r.adt).field_index(name).map(|i| r.fields[i].clone()),
            Value::Tuple(l) => name.as_str().parse::<usize>().ok().and_then(|i| l.get(i).cloned()),
            Value::Type(_) | Value::Field(_) | Value::VariantInfo(_) | Value::Attr(_) | Value::Token(_) | Value::Item(_) | Value::Param(_) | Value::Module(_) => self.reflected(v, name),
            _ => None,
        }
    }

    fn splice(&mut self, out: &mut Vec<Piece>, v: &Value, name: bool, commas: bool, at: &Token) -> R<()> {
        let lead = Lead { nl: at.nl, ws: at.ws };
        let mut one = |s: &mut Self, kind: TokenKind, text: &str| {
            let _ = s;
            out.push(Piece::Quoted(Token { nl: at.nl, ws: at.ws, ..Token::synth(kind, Symbol::intern(text), Span::NONE) }));
            Ok(())
        };
        match v {
            Value::Enum(e) if e.adt == AdtId::OPTION && e.fields.is_some() => {
                let inner = e.fields.as_ref().unwrap()[0].clone();
                self.splice(out, &inner, name, commas, at)
            }
            Value::Str(s) if name => {
                let c = self.identifier(s.as_str())?;
                out.push(Piece::Code(c, lead));
                Ok(())
            }
            Value::Str(s) => one(self, TokenKind::Str, s.as_str()),
            Value::Float(f) if f.v.is_sign_positive() && f.v.is_finite() => one(self, TokenKind::Float, &f.text(true)),
            Value::Char(c) => one(self, TokenKind::Char, char::from_u32(*c).unwrap_or('\u{fffd}').encode_utf8(&mut [0; 4])),
            Value::Bool(b) => one(self, if *b { TokenKind::KwTrue } else { TokenKind::KwFalse }, if *b { "true" } else { "false" }),
            Value::Int(i) if i.wide() >= 0 => {
                out.push(Piece::Quoted(Token { nl: at.nl, ws: at.ws, ..Token::synth(TokenKind::Int, Symbol::intern(&i.wide().to_string()), Span::NONE) }));
                Ok(())
            }
            Value::List(_) | Value::Tuple(_) | Value::Iter(_) | Value::Set(_) => {
                let items = match v {
                    Value::List(l) => l.clone(),
                    Value::Tuple(l) => List::new(l.to_vec()),
                    v => {
                        let it = self.iterator(v.clone())?;
                        List::new(self.drain(&it)?)
                    }
                };
                self.burn(items.len())?;
                if items.len() == 0 {
                    out.push(Piece::Code(Code::default(), Lead { ws: false, ..lead }));
                }
                for (i, x) in items.items().iter().enumerate() {
                    if i > 0 && commas {
                        out.push(Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Comma, sym::EMPTY, Span::NONE) }));
                    }
                    let at = if i == 0 { *at } else { Token { nl: !commas, ws: true, ..*at } };
                    self.splice(out, x, name, commas, &at)?;
                }
                Ok(())
            }
            v => {
                let c = self.to_code(v)?;
                out.push(Piece::Code(c, lead));
                Ok(())
            }
        }
    }

    pub fn identifier(&mut self, s: &str) -> R<Code> {
        let mut out = vec![];
        for (i, part) in s.split('.').enumerate() {
            let plain = part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
            let number = i > 0 && !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
            if !plain && !number {
                return self.trapped(format!("\"{s}\" is not a name"));
            }
            if i > 0 {
                out.push(Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Dot, sym::EMPTY, Span::NONE) }));
            }
            let sym = Symbol::intern(part);
            let kind = if number { TokenKind::Int } else { TokenKind::keyword(sym).unwrap_or(TokenKind::Ident) };
            if kind.is_keyword() && i == 0 {
                return self.trapped(format!("`{part}` is a keyword and cannot be used as a name"));
            }
            out.push(Piece::Quoted(Token { ws: false, ..Token::synth(kind, sym, Span::NONE) }));
        }
        Ok(Code::new(out))
    }
    pub fn separator(&mut self, s: &str) -> R<Code> {
        let lexed = dream_parse::lexer::lex(s, 0);
        if !lexed.diags.is_empty() {
            return self.trapped(format!("\"{s}\" cannot separate code"));
        }
        let n = lexed.tokens.len() - 1;
        let nl = s.starts_with('\n');
        let mut out: Vec<Piece> = lexed.tokens[..n].iter().enumerate().map(|(i, t)| Piece::Quoted(Token { nl: t.nl && i > 0, ..*t })).collect();
        if nl && out.is_empty() {
            out.push(Piece::Quoted(Token::synth(TokenKind::Semi, sym::EMPTY, Span::NONE)));
        }
        Ok(Code::new(out))
    }
    pub fn to_code(&mut self, v: &Value) -> R<Code> {
        Ok(match v {
            Value::Code(c) => c.clone(),
            Value::Tokens(t) => Code::new(vec![Piece::Slice(t.clone(), Lead::default())]),
            Value::Parser(t) => Code::new(vec![Piece::Slice((**t).clone(), Lead::default())]),
            Value::Token(t) if !t.kind.is_open() => Code::new(vec![Piece::Token(**t)]),
            Value::Type(t) => {
                let code = self.from_home(&t.code, &t.scope);
                Code::new(vec![Piece::Slice(taken(code, self.taker()), Lead::default())])
            }
            Value::Field(f) => self.identifier(f.name.as_str())?,
            Value::VariantInfo(f) => self.identifier(f.name.as_str())?,
            Value::Attr(f) => self.identifier(f.name.as_str())?,
            Value::Item(i) => Code::new(vec![Piece::Slice(i.tokens.clone(), Lead::default())]),
            Value::Param(p) => Code::new(vec![Piece::Token(Token { nl: false, ws: false, ..p.name })]),
            Value::Int(i) if i.wide() < 0 => {
                let digits = Symbol::intern(&(-i.wide()).to_string());
                let minus = Token::synth(TokenKind::Minus, sym::EMPTY, Span::NONE);
                Code::new(vec![Piece::Quoted(minus), Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Int, digits, Span::NONE) })])
            }
            Value::Float(f) if f.v.is_finite() && f.v.is_sign_negative() => {
                let digits = Symbol::intern(&Float { v: -f.v, ..*f }.text(true));
                let minus = Token::synth(TokenKind::Minus, sym::EMPTY, Span::NONE);
                Code::new(vec![Piece::Quoted(minus), Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Float, digits, Span::NONE) })])
            }
            Value::Unit => Code::default(),
            Value::Str(_) | Value::Int(_) | Value::Float(_) | Value::Char(_) | Value::Bool(_) | Value::List(_) | Value::Tuple(_) | Value::Set(_) | Value::Iter(_) if !matches!(v, Value::Float(f) if !f.v.is_finite()) => {
                let mut out = vec![];
                let at = Token::synth(TokenKind::Comma, sym::EMPTY, Span::NONE);
                self.splice(&mut out, v, false, true, &at)?;
                Code::new(out)
            }
            Value::Enum(e) if e.adt == AdtId::OPTION => match &e.fields {
                Some(p) => self.to_code(&p[0])?,
                None => Code::default(),
            },
            v => {
                let what = v.describe();
                return self.trapped(format!("{what} cannot be spliced into code"));
            }
        })
    }
    fn from_home(&mut self, t: &Tokens, scope: &Scope) -> Tokens {
        let home = scope.module;
        if home == self.here {
            return t.clone();
        }
        let names: Vec<(usize, Symbol)> = (t.lo as usize..t.hi as usize)
            .filter_map(|i| {
                let x = &t.rc.tokens[i];
                if x.kind != TokenKind::Ident || i > t.lo as usize && t.rc.tokens[i - 1].kind == TokenKind::Dot {
                    return None;
                }
                let name = x.sym();
                let is_of_home = !name.as_str().contains('#') && !crate::settle::primitive(name.as_str()) && !scope.generics.contains(&name) && self.world.lookup(home, name).is_some();
                is_of_home.then_some((i, name))
            })
            .collect();
        if names.is_empty() {
            return t.clone();
        }
        let mut tokens = t.rc.tokens.clone();
        for (i, name) in names {
            tokens[i].val = self.marked(name, home).0;
        }
        Tokens { rc: Rc::new(t.rc.with(tokens)), lo: t.lo, hi: t.hi }
    }
    pub fn make_code(&mut self, n: crate::native::Nat, v: Value) -> R<Value> {
        use crate::native::Nat;
        let c = match (n, &v) {
            (Nat::ident | Nat::name, Value::Str(s)) => self.identifier(s.as_str())?,
            (Nat::ident | Nat::name, Value::Token(t)) if t.kind == TokenKind::Ident => Code::new(vec![Piece::Token(**t)]),
            (Nat::bytes, Value::List(l)) => {
                let mut s = String::new();
                for b in l.items() {
                    match b {
                        Value::Int(i) if (0..256).contains(&i.wide()) => s.push(i.bits as u8 as char),
                        _ => return self.trapped("`Code.bytes` needs a list of bytes"),
                    }
                }
                self.charge(s.len())?;
                Code::token(Token::synth(TokenKind::ByteStr, Symbol::intern(&s), Span::NONE))
            }
            (Nat::ident | Nat::name | Nat::bytes, _) => return self.trapped("this cannot be turned into code"),
            (Nat::str | Nat::string, v) => {
                let mut s = String::new();
                self.display(&mut s, v)?;
                Code::token(Token::synth(TokenKind::Str, Symbol::intern(&s), Span::NONE))
            }
            (_, v) => self.to_code(v)?,
        };
        Ok(Value::Code(c))
    }

    fn lay(&self, c: &Code, out: &mut Vec<Token>) {
        let from = out.len();
        let mut lead = Lead::default();
        c.rc.iter().for_each(|p| self.lay_piece(p, from, &mut lead, out));
    }
    fn lay_piece(&self, p: &Piece, from: usize, lead: &mut Lead, out: &mut Vec<Token>) {
        let put = |out: &mut Vec<Token>, mut t: Token, lead: &mut Lead| {
            t.nl |= lead.nl;
            t.ws |= lead.ws;
            *lead = Lead::default();
            out.push(t);
        };
        let edge = |k: TokenKind| Token { ws: false, ..Token::synth(k, sym::EMPTY, quoted(Span::NONE)) };
        match p {
            Piece::Token(t) => put(out, *t, lead),
            Piece::Quoted(t) => {
                let at = quoted(t.span());
                put(out, Token { lo: at.lo, hi: at.hi, ..*t }, lead)
            }
            Piece::Slice(t, l) => {
                lead.nl |= l.nl;
                lead.ws |= l.ws;
                for (i, t) in t.items().iter().enumerate() {
                    put(out, if i == 0 { Token { nl: false, ws: false, ..*t } } else { *t }, lead);
                }
            }
            Piece::Part(inner, l) => {
                for (i, p) in inner.rc.iter().enumerate() {
                    if i == 0 { self.lay_piece(&p.led_by(*l), from, lead, out) } else { self.lay_piece(p, from, lead, out) }
                }
            }
            Piece::Code(inner, l) => {
                lead.nl |= l.nl;
                lead.ws |= l.ws;
                if inner.is_empty() {
                    return;
                }
                let is_a_part = !lead.nl && out[from..].last().is_some_and(goes_on);
                if inner.shape.group() && !is_a_part {
                    put(out, edge(TokenKind::GroupOpen), lead);
                    let at = out.len();
                    self.lay(inner, out);
                    lead_in(&mut out[at..], Lead::default());
                    out.push(edge(TokenKind::GroupClose));
                } else {
                    let at = out.len();
                    self.lay(inner, out);
                    if at > 0 && out[at - 1].kind == TokenKind::PipePipe && out[at].kind == TokenKind::LBrace {
                        out[at].ws = false;
                        out.insert(at, edge(TokenKind::GroupOpen));
                        out.push(edge(TokenKind::GroupClose));
                    }
                    let ws = lead.ws || at > 0 && wordlike(out[at - 1].kind) && wordlike(out[at].kind);
                    lead_in(&mut out[at..], Lead { nl: lead.nl, ws });
                    *lead = Lead::default();
                }
            }
        }
    }
    fn laid_flat(&self, c: &Code) -> Vec<Token> {
        let mut out = vec![];
        self.lay(c, &mut out);
        if let (Some(Piece::Token(_)), Some(t)) = (c.rc.first(), out.first_mut()) {
            (t.nl, t.ws) = (false, false);
        }
        drop_needless_groups(&mut out);
        out
    }
    pub fn flatten(&self, c: &Code) -> Vec<Token> {
        let mut out = self.laid_flat(c);
        let n = out.len();
        link_brackets(&mut out, 0..n);
        out
    }
}

const LOOSEST: u8 = 1;
const PREFIX: u8 = 13;
const POSTFIX: u8 = 14;

struct OpenGroup {
    at: usize,
    left: u8,
    weakest: u8,
    struct_literal: bool,
    depth: u32,
    last: TokenKind,
}

fn before_operand(k: TokenKind) -> bool {
    use TokenKind::*;
    dream_parse::binding_strength(k) > 0 || matches!(k, GroupOpen | Bang | Tilde | KwTry | KwComptime | KwMove)
}
fn strength_inside(g: &OpenGroup, t: &Token) -> u8 {
    use TokenKind::*;
    match t.kind {
        Minus | Bang | Tilde | KwTry | KwComptime if before_operand(g.last) => PREFIX,
        Pipe | PipePipe if g.last == GroupOpen => LOOSEST,
        KwIf | KwMatch | KwLoop | KwWhile | KwFor | KwMove | KwCatch | KwElse | KwReturn | KwBreak | KwFail | KwYield => LOOSEST,
        Lt | Gt if !t.ws => POSTFIX + 1,
        k => match dream_parse::binding_strength(k) {
            0 => POSTFIX + 1,
            p => p,
        },
    }
}
fn strength_after(t: &Token) -> u8 {
    use TokenKind::*;
    match t.kind {
        Dot | Question => POSTFIX,
        LParen | LBracket if !t.nl => POSTFIX,
        KwCatch | KwElse => LOOSEST,
        k => dream_parse::binding_strength(k),
    }
}
fn drop_needless_groups(toks: &mut Vec<Token>) {
    use TokenKind::*;
    if !toks.iter().any(|t| t.kind == GroupOpen) {
        return;
    }
    let mut open: Vec<OpenGroup> = vec![];
    let mut needless = vec![false; toks.len()];
    let mut before = Eof;
    let mut before_that = Eof;
    for i in 0..toks.len() {
        let t = toks[i];
        if t.kind == GroupOpen {
            let left = match before {
                Bang | Tilde | KwTry | KwComptime => PREFIX,
                Minus if before_that == Eof || before_operand(before_that) || matches!(before_that, LParen | LBracket | LBrace | Comma | Eq | FatArrow | KwReturn) => PREFIX,
                At => PREFIX,
                k => dream_parse::binding_strength(k),
            };
            open.push(OpenGroup { at: i, left, weakest: u8::MAX, struct_literal: false, depth: 0, last: GroupOpen });
            continue;
        }
        if t.kind == GroupClose {
            let Some(g) = open.pop() else { continue };
            let next = toks[i + 1..].iter().find(|t| t.kind != GroupClose);
            let right = next.map_or(0, strength_after);
            let in_head = g.struct_literal && next.is_some_and(|t| t.kind == LBrace);
            let after_or = g.at > 0 && toks[g.at - 1].kind == PipePipe && toks[g.at + 1].kind == LBrace;
            if g.weakest > g.left.max(right) && !in_head && !after_or {
                needless[g.at] = true;
                needless[i] = true;
            }
            if let Some(outer) = open.last_mut()
                && outer.depth == 0
            {
                if needless[i] {
                    outer.weakest = outer.weakest.min(g.weakest);
                    outer.struct_literal |= g.struct_literal;
                }
                outer.last = GroupClose;
            }
            before_that = before;
            before = GroupClose;
            continue;
        }
        if let Some(g) = open.last_mut() {
            if t.kind.is_close() {
                g.depth = g.depth.saturating_sub(1);
            } else {
                if g.depth == 0 {
                    g.weakest = g.weakest.min(strength_inside(g, &t));
                    g.struct_literal |= t.kind == LBrace;
                }
                g.depth += t.kind.is_open() as u32;
            }
            if g.depth == 0 {
                g.last = t.kind;
            }
        }
        before_that = before;
        before = t.kind;
    }
    let mut lead = Lead::default();
    let mut i = 0;
    toks.retain_mut(|t| {
        i += 1;
        if needless[i - 1] {
            if t.kind == GroupOpen {
                lead.nl |= t.nl;
                lead.ws |= t.ws;
            }
            return false;
        }
        t.nl |= lead.nl;
        t.ws |= lead.ws;
        lead = Lead::default();
        true
    });
}

fn wordlike(k: TokenKind) -> bool {
    k.is_keyword() || matches!(k, TokenKind::Ident | TokenKind::Int | TokenKind::Float)
}
fn lead_in(toks: &mut [Token], lead: Lead) {
    if let Some(t) = toks.first_mut() {
        t.nl = lead.nl;
        t.ws = lead.ws;
    }
}

fn inline(out: &mut Vec<Piece>, inner: Vec<Piece>, lead: Lead) {
    let mut inner = inner;
    match inner.first_mut() {
        None => return out.push(Piece::Code(Code::default(), Lead { ws: false, ..lead })),
        Some(Piece::Token(t) | Piece::Quoted(t)) => {
            t.nl |= lead.nl;
            t.ws = lead.ws || t.nl;
        }
        Some(Piece::Slice(_, l) | Piece::Code(_, l) | Piece::Part(_, l)) => {
            l.nl |= lead.nl;
            l.ws = lead.ws || l.nl;
        }
    }
    out.append(&mut inner);
}

pub fn taken_by(s: Symbol, by: ModId) -> Symbol {
    let text = s.as_str();
    if !text.contains('#') || text.rsplit_once(TAKEN_BY).is_some_and(|(_, last)| last.parse() == Ok(by.0)) {
        return s;
    }
    Symbol::intern(&format!("{text}{TAKEN_BY}{}", by.0))
}
pub fn taken(t: Tokens, by: ModId) -> Tokens {
    let is_marked = |t: &Token| t.kind == TokenKind::Ident && t.sym().as_str().contains('#');
    if !t.items().iter().any(is_marked) {
        return t;
    }
    let mut tokens = t.rc.tokens.clone();
    tokens[t.lo as usize..t.hi as usize].iter_mut().filter(|t| is_marked(t)).for_each(|t| t.val = taken_by(t.sym(), by).0);
    Tokens { rc: Rc::new(t.rc.with(tokens)), lo: t.lo, hi: t.hi }
}

pub fn input(toks: &[Token], range: TokenRange, end: Span) -> Tokens {
    let mut tokens = toks[range.range()].to_vec();
    for t in &mut tokens {
        if t.kind.is_open() {
            t.val = t.val.saturating_sub(range.start);
        }
    }
    let hi = tokens.len() as u32;
    Tokens { rc: Rc::new(TokenText::new(tokens, end)), lo: 0, hi }
}

pub fn list_iter(v: Vec<Value>) -> Value {
    Value::Iter(shared(IterState::List(List::new(v), 0)))
}
