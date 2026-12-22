use crate::compile::{Func, Op};
use crate::eval::{Evaluator, R};
use crate::iter::{IterState, shared};
use crate::value::*;
use crate::world::ModId;
use dream_ast::token::{TokenKind, link_brackets};
use dream_ast::{Token, TokenRange};
use dream_base::{Span, Symbol, sym};
use std::fmt::Write;
use std::rc::Rc;

pub fn base_name(s: Symbol) -> &'static str {
    let t = s.as_str();
    t.split_once('#').map_or(t, |p| p.0)
}
pub fn token_text(t: &Token) -> &'static str {
    use TokenKind::*;
    match t.kind {
        Ident => base_name(t.sym()),
        Int | Float | Str | StrHead | StrMid | StrTail | FmtSpec | ByteStr | Char | Byte | Label | Unknown => t.sym().as_str(),
        k => k.text(),
    }
}
fn literal(k: TokenKind) -> bool {
    use TokenKind::*;
    matches!(k, Str | StrHead | StrMid | StrTail | FmtSpec | ByteStr | Char | Byte)
}
pub fn token_is(t: &Token, s: &str) -> bool {
    !literal(t.kind) && token_text(t) == s
}

fn escaped(o: &mut String, s: &str, quote: char, braces: bool) {
    for c in s.chars() {
        match c {
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\0' => o.push_str("\\0"),
            '\\' => o.push_str("\\\\"),
            '{' | '}' if braces => {
                o.push('\\');
                o.push(c);
            }
            c if c == quote => {
                o.push('\\');
                o.push(c);
            }
            c if (c as u32) < 32 || c as u32 == 127 => {
                let _ = write!(o, "\\x{:02x}", c as u32);
            }
            c => o.push(c),
        }
    }
}
fn source_span(t: &Tokens) -> Option<Span> {
    let items = t.items();
    let (a, b) = (items.first()?, items.last()?);
    let whole = !a.span().is_none() && items.windows(2).all(|w| w[0].hi <= w[1].lo) && b.hi - a.lo < 1 << 26;
    whole.then(|| a.span().to(b.span()))
}
pub fn write_token(o: &mut String, t: &Token) {
    use TokenKind::*;
    let s = token_text(t);
    match t.kind {
        Str => {
            o.push('"');
            escaped(o, s, '"', true);
            o.push('"');
        }
        StrHead => {
            o.push('"');
            escaped(o, s, '"', true);
            o.push('{');
        }
        StrMid => {
            o.push('}');
            escaped(o, s, '"', true);
            o.push('{');
        }
        StrTail => {
            o.push('}');
            escaped(o, s, '"', true);
            o.push('"');
        }
        FmtSpec => {
            o.push(':');
            o.push_str(s);
        }
        ByteStr => {
            o.push_str("b\"");
            for c in s.chars() {
                match c {
                    '"' | '\\' => {
                        o.push('\\');
                        o.push(c);
                    }
                    ' '..='~' => o.push(c),
                    c => {
                        let _ = write!(o, "\\x{:02x}", c as u32);
                    }
                }
            }
            o.push('"');
        }
        Char => {
            o.push('\'');
            escaped(o, s, '\'', false);
            o.push('\'');
        }
        Byte => {
            o.push_str("b'");
            escaped(o, s, '\'', false);
            o.push('\'');
        }
        Label => {
            o.push('\'');
            o.push_str(s);
        }
        _ => o.push_str(s),
    }
}
pub fn render(toks: &[Token]) -> String {
    let mut o = String::new();
    for (i, t) in toks.iter().enumerate() {
        if i > 0 && t.nl {
            o.push('\n');
        } else if i > 0 && t.ws {
            o.push(' ');
        }
        write_token(&mut o, t);
    }
    o
}

pub fn render_indented(toks: &[Token]) -> String {
    let mut o = String::new();
    let mut depth = 0usize;
    for (i, t) in toks.iter().filter(|t| !matches!(t.kind, TokenKind::GroupOpen | TokenKind::GroupClose)).enumerate() {
        depth -= t.kind.is_close() as usize;
        if i > 0 && t.nl {
            o.push('\n');
            o.extend(std::iter::repeat_n("    ", depth));
        } else if i > 0 && t.ws {
            o.push(' ');
        }
        depth += t.kind.is_open() as usize;
        write_token(&mut o, t);
    }
    o
}

impl Evaluator<'_> {
    pub fn tokens_text(&self, t: &Tokens) -> String {
        match (t.items(), source_span(t)) {
            ([], _) => String::new(),
            (_, Some(span)) => self.world.sm.text(span).to_owned(),
            (items, None) => render(items),
        }
    }
    pub fn token_offset(&self, t: &Tokens, i: usize) -> usize {
        let items = t.items();
        match (items.get(i), source_span(t)) {
            (None, _) => self.tokens_text(t).len(),
            (Some(x), Some(span)) => (x.lo - span.lo) as usize,
            (Some(x), None) => render(&items[..=i]).len() - render(&[*x]).len(),
        }
    }
    pub fn code_text(&self, c: &Code) -> String {
        let mut out = vec![];
        self.lay(c, Lead::default(), Span::NONE, &mut out, 0);
        out.retain(|t| !matches!(t.kind, TokenKind::GroupOpen | TokenKind::GroupClose));
        render(&out)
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
                Piece::Code(c, _) => add(self.code_span(c)),
            }
        }
        span.unwrap_or(Span::NONE)
    }

    pub fn marked(&mut self, base: Symbol, module: ModId) -> Symbol {
        if let Some(s) = self.mark_cache.get(&(base, module)) {
            return *s;
        }
        let s = Symbol::intern(&format!("{base}#{}", self.mark));
        let s = if self.marks.contains_key(&s) { Symbol::intern(&format!("{base}#{}.{}", self.mark, module.0)) } else { s };
        self.marks.insert(s, (base, module));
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
                        && (IntTy::named(t.sym().as_str()).is_some() || matches!(t.sym(), sym::F32 | sym::F64))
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
            Value::Type(_) | Value::Field(_) | Value::VariantInfo(_) | Value::Attr(_) | Value::Token(_) => self.reflected(v, name),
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
            Value::Float(f) if *f >= 0.0 && f.is_finite() => one(self, TokenKind::Float, &format!("{f:?}")),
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
                Code::new(vec![Piece::Slice(t.code.clone(), Lead::default())])
            }
            Value::Field(f) => self.identifier(f.name.as_str())?,
            Value::VariantInfo(f) => self.identifier(f.name.as_str())?,
            Value::Attr(f) => self.identifier(f.name.as_str())?,
            Value::Int(i) if i.wide() < 0 => {
                let digits = Symbol::intern(&(-i.wide()).to_string());
                let minus = Token::synth(TokenKind::Minus, sym::EMPTY, Span::NONE);
                Code::new(vec![Piece::Quoted(minus), Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Int, digits, Span::NONE) })])
            }
            Value::Float(f) if f.is_finite() && *f < 0.0 => {
                let digits = Symbol::intern(&format!("{:?}", -f));
                let minus = Token::synth(TokenKind::Minus, sym::EMPTY, Span::NONE);
                Code::new(vec![Piece::Quoted(minus), Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Float, digits, Span::NONE) })])
            }
            Value::Unit => Code::default(),
            Value::Str(_) | Value::Int(_) | Value::Float(_) | Value::Char(_) | Value::Bool(_) | Value::List(_) | Value::Tuple(_) | Value::Set(_) | Value::Iter(_) if !matches!(v, Value::Float(f) if !f.is_finite()) => {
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

    fn lay(&self, c: &Code, lead: Lead, site: Span, out: &mut Vec<Token>, depth: u32) {
        let mut lead = lead;
        let put = |out: &mut Vec<Token>, mut t: Token, lead: &mut Lead| {
            t.nl |= lead.nl;
            t.ws |= lead.ws;
            *lead = Lead::default();
            out.push(t);
        };
        let edge = |k: TokenKind| Token { ws: false, ..Token::synth(k, sym::EMPTY, site) };
        for p in c.rc.iter() {
            match p {
                Piece::Token(t) => put(out, *t, &mut lead),
                Piece::Quoted(t) => put(out, Token { lo: site.lo, hi: site.hi, ..*t }, &mut lead),
                Piece::Slice(t, l) => {
                    lead.nl |= l.nl;
                    lead.ws |= l.ws;
                    for (i, t) in t.items().iter().enumerate() {
                        put(out, if i == 0 { Token { nl: false, ws: false, ..*t } } else { *t }, &mut lead);
                    }
                }
                Piece::Code(inner, l) => {
                    lead.nl |= l.nl;
                    lead.ws |= l.ws;
                    if inner.is_empty() {
                        continue;
                    }
                    if inner.shape.group() {
                        put(out, edge(TokenKind::GroupOpen), &mut lead);
                        let at = out.len();
                        let ws = out[at - 1].ws;
                        self.lay(inner, Lead::default(), site, out, depth + 1);
                        lead_in(&mut out[at..], Lead { nl: false, ws });
                        out.push(edge(TokenKind::GroupClose));
                    } else {
                        let at = out.len();
                        self.lay(inner, Lead::default(), site, out, depth + 1);
                        let ws = lead.ws || out[at..].first().is_some_and(|t| t.ws);
                        lead_in(&mut out[at..], Lead { nl: lead.nl, ws });
                        lead = Lead::default();
                    }
                }
            }
        }
    }
    pub fn flatten(&self, c: &Code, site: Span) -> Vec<Token> {
        let mut out = vec![];
        self.lay(c, Lead::default(), site, &mut out, 0);
        let n = out.len();
        link_brackets(&mut out, 0..n);
        out
    }
}

fn lead_in(toks: &mut [Token], lead: Lead) {
    if let Some(t) = toks.first_mut() {
        t.nl = lead.nl;
    }
    for t in toks {
        t.ws = lead.ws;
        if t.kind != TokenKind::GroupOpen {
            break;
        }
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
        Some(Piece::Slice(_, l) | Piece::Code(_, l)) => {
            l.nl |= lead.nl;
            l.ws = lead.ws || l.nl;
        }
    }
    out.append(&mut inner);
}

pub fn input(toks: &[Token], range: TokenRange, end: Span) -> Tokens {
    let mut tokens = toks[range.range()].to_vec();
    for t in &mut tokens {
        if t.kind.is_open() {
            t.val = t.val.saturating_sub(range.start);
        }
    }
    let hi = tokens.len() as u32;
    Tokens { rc: Rc::new(TokenText { tokens, end }), lo: 0, hi }
}

pub fn list_iter(v: Vec<Value>) -> Value {
    Value::Iter(shared(IterState::List(List::new(v), 0)))
}
