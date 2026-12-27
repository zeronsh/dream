use crate::declared::{ItemInfo, Sort};
use crate::eval::{Evaluator, R};
use crate::native::Nat;
use crate::quote::{input, list_iter, taken};
use dream_base::written::{base_name, token_is, token_text};
use crate::value::*;
use crate::world::{Def, ItemRef, ModId};
use dream_ast::token::{TokenKind, TokenRange};
use dream_ast::*;
use dream_base::{Span, Symbol, sym};
use dream_parse::Parser;
use std::rc::Rc;

fn kind_name(k: TokenKind) -> &'static str {
    use TokenKind::*;
    match k {
        Ident => "Name",
        Int => "Int",
        Float => "Float",
        Str | StrHead | StrMid | StrTail | ByteStr | FmtSpec => "Str",
        Char | Byte => "Char",
        k if k.is_keyword() => "Keyword",
        k if k.is_open() => "Open",
        k if k.is_close() => "Close",
        _ => "Punct",
    }
}
pub fn unit(adt: AdtId, name: &str) -> Value {
    Value::Enum(Variant { adt, name: Symbol::intern(name), fields: None })
}
fn token(t: &Token) -> Value {
    Value::Token(Rc::new(*t))
}

pub struct FieldSource {
    pub name: Token,
    pub ty: TokenRange,
    pub default: TokenRange,
    pub attrs: Vec<(Token, TokenRange)>,
}
pub struct VariantSource {
    pub name: Token,
    pub shape: VariantShape,
    pub fields: Vec<FieldSource>,
    pub attrs: Vec<(Token, TokenRange)>,
}
#[derive(Default)]
pub struct ItemSource {
    pub attrs: Vec<(Token, TokenRange)>,
    pub generics: Vec<Token>,
    pub fields: Vec<FieldSource>,
    pub variants: Vec<VariantSource>,
}

pub struct Scan<'a> {
    pub toks: &'a [Token],
    pub i: usize,
    pub end: usize,
}
impl Scan<'_> {
    pub fn kind(&self) -> TokenKind {
        if self.i < self.end { self.toks[self.i].kind } else { TokenKind::Eof }
    }
    pub fn close(&self) -> usize {
        self.toks[self.i].close_index().min(self.end)
    }
    pub fn part(&mut self, f: impl FnOnce(&mut Parser) -> bool) -> TokenRange {
        let mut ast = Ast::default();
        let mut p = Parser::new(&mut ast, self.toks, TokenRange { start: self.i as u32, end: self.end as u32 });
        f(&mut p);
        let r = TokenRange { start: self.i as u32, end: p.position() as u32 };
        self.i = r.end as usize;
        r
    }
    pub fn attribute(&mut self) -> (Token, TokenRange) {
        let mut name = self.toks[self.i + 1];
        self.i += 2;
        while self.kind() == TokenKind::Dot && self.i + 1 < self.end && self.toks[self.i + 1].kind == TokenKind::Ident && name.kind == TokenKind::Ident && !self.toks[self.i].nl {
            let next = self.toks[self.i + 1];
            name = Token::synth(TokenKind::Ident, Symbol::intern(&format!("{}.{}", name.sym(), base_name(next.sym()))), name.span().to(next.span()));
            self.i += 2;
        }
        let mut args = TokenRange::default();
        if self.kind() == TokenKind::LParen {
            let close = self.close().min(self.end - 1);
            args = TokenRange::between(self.i, close);
            self.i = close + 1;
        }
        (name, args)
    }
    fn attrs(&mut self) -> Vec<(Token, TokenRange)> {
        let mut out = vec![];
        while self.kind() == TokenKind::At && self.i + 1 < self.end {
            out.push(self.attribute());
        }
        out
    }
    fn fields(&mut self, tuple: bool) -> Vec<FieldSource> {
        let close = self.close();
        let end = std::mem::replace(&mut self.end, close);
        self.i += 1;
        let mut out = vec![];
        while self.i < self.end {
            let at = self.i;
            if matches!(self.kind(), TokenKind::Comma | TokenKind::Semi | TokenKind::GroupOpen | TokenKind::GroupClose) {
                self.i += 1;
                continue;
            }
            if self.kind() == TokenKind::KwInvariant {
                self.i += 1;
                self.part(|p| p.expr().is_ok());
                self.i = self.i.max(at + 1);
                continue;
            }
            let attrs = self.attrs();
            if self.kind() == TokenKind::KwPub {
                self.i += 1;
            }
            let ghost = self.kind() == TokenKind::KwGhost;
            if ghost {
                self.i += 1;
            }
            let mut name = self.toks[self.i.min(self.end - 1)];
            if tuple {
                name = Token::synth(TokenKind::Int, Symbol::intern(&out.len().to_string()), name.span());
            } else {
                self.i += 2;
            }
            let ty = self.part(|p| p.ty().is_ok());
            self.part(|p| p.from_clause().is_ok());
            let mut default = TokenRange::default();
            if self.kind() == TokenKind::Eq {
                self.i += 1;
                default = self.part(|p| p.expr().is_ok());
            }
            if !ghost {
                out.push(FieldSource { name, ty, default, attrs });
            }
            self.i = self.i.max(at + 1);
        }
        self.i = self.end + 1;
        self.end = end;
        out
    }
    pub fn generic_names(&mut self) -> Vec<Token> {
        let mut out = vec![];
        if self.kind() != TokenKind::Lt {
            return out;
        }
        let mut depth = 0;
        let mut fresh = true;
        while self.i < self.end {
            match self.kind() {
                TokenKind::Lt => depth += 1,
                TokenKind::Gt => depth -= 1,
                TokenKind::Shr => depth -= 2,
                TokenKind::Comma if depth == 1 => fresh = true,
                TokenKind::Ident if depth == 1 && fresh => {
                    out.push(self.toks[self.i]);
                    fresh = false;
                }
                _ => {}
            }
            self.i += 1;
            if depth <= 0 {
                break;
            }
        }
        out
    }
    fn item(&mut self) -> ItemSource {
        let mut out = ItemSource { attrs: self.attrs(), ..Default::default() };
        while self.i < self.end && !matches!(self.kind(), TokenKind::KwStruct | TokenKind::KwEnum) {
            self.i += 1;
        }
        let is_enum = self.kind() == TokenKind::KwEnum;
        self.i += 2;
        out.generics = self.generic_names();
        while self.i < self.end && !matches!(self.kind(), TokenKind::LBrace | TokenKind::LParen) {
            self.i += 1;
        }
        if self.i >= self.end {
            return out;
        }
        if !is_enum {
            out.fields = self.fields(self.kind() == TokenKind::LParen);
            return out;
        }
        self.end = self.close();
        self.i += 1;
        while self.i < self.end {
            if matches!(self.kind(), TokenKind::Comma | TokenKind::Semi | TokenKind::GroupOpen | TokenKind::GroupClose) {
                self.i += 1;
                continue;
            }
            let attrs = self.attrs();
            if self.i >= self.end {
                break;
            }
            let name = self.toks[self.i];
            self.i += 1;
            let (shape, fields) = match self.kind() {
                TokenKind::LBrace => (VariantShape::Record, self.fields(false)),
                TokenKind::LParen => (VariantShape::Tuple, self.fields(true)),
                _ => (VariantShape::Unit, vec![]),
            };
            out.variants.push(VariantSource { name, shape, fields, attrs });
        }
        out
    }
}

pub fn read_item(ast: &Ast, item: ItemId) -> ItemSource {
    let r = ast.items[item].tokens;
    Scan { toks: &ast.tokens, i: r.start as usize, end: r.end as usize }.item()
}

pub fn names_of(generics: &[Token]) -> impl Iterator<Item = Symbol> {
    generics.iter().map(|g| g.sym())
}

impl Evaluator<'_> {
    fn attrs(&mut self, toks: &[Token], attrs: &[(Token, TokenRange)]) -> Value {
        let by = self.taker();
        Value::list(attrs.iter().map(|(n, r)| Value::Attr(Rc::new(AttrInfo { name: Symbol::intern(base_name(n.sym())), args: taken(input(toks, *r, n.span()), by), span: n.span() }))).collect())
    }
    pub fn type_value(&mut self, r: ItemRef) -> Value {
        let ast = self.world.ast(r);
        let it = &ast.items[r.item];
        let generics = read_item(ast, r.item).generics;
        self.declared_type(it.name.sym, it.name.span, &generics, ModId(r.file), Some(r), None)
    }
    pub fn type_from_item(&mut self, i: &Rc<ItemInfo>) -> Value {
        if let Some(r) = i.source {
            return self.type_value(r);
        }
        let generics = Scan { toks: &i.tokens.rc.tokens, i: 0, end: i.tokens.rc.tokens.len() }.item().generics;
        self.declared_type(Symbol::intern(i.name()), i.span(), &generics, i.module, None, Some(i.clone()))
    }
    fn declared_type(&mut self, name: Symbol, span: Span, generics: &[Token], module: ModId, item: Option<ItemRef>, own: Option<Rc<ItemInfo>>) -> Value {
        let mut tokens = vec![Token::synth(TokenKind::Ident, name, span)];
        let tight = |k: TokenKind| Token { ws: false, ..Token::synth(k, sym::EMPTY, span) };
        for (i, g) in generics.iter().enumerate() {
            tokens.push(tight(if i == 0 { TokenKind::Lt } else { TokenKind::Comma }));
            tokens.push(Token { ws: i > 0, nl: false, ..*g });
        }
        if !generics.is_empty() {
            tokens.push(tight(TokenKind::Gt));
        }
        let scope = Scope { module, generics: names_of(generics).collect() };
        let args = generics.iter().map(|g| self.type_of_tokens(std::slice::from_ref(g), TokenRange { start: 0, end: 1 }, &scope)).collect();
        let hi = tokens.len() as u32;
        let code = Tokens { rc: Rc::new(TokenText::new(tokens, span)), lo: 0, hi };
        Value::Type(Rc::new(TypeInfo { name: Symbol::intern(base_name(name)), scope, item, own, args, code, span }))
    }
    pub fn type_of_tokens(&mut self, toks: &[Token], r: TokenRange, scope: &Scope) -> Value {
        let mut code = input(toks, r, Span::NONE);
        if let Some(t) = Rc::get_mut(&mut code.rc).and_then(|t| t.tokens.first_mut()) {
            t.nl = false;
        }
        let span = code.span();
        let mut ast = Ast::default();
        let mut p = Parser::new(&mut ast, &code.rc.tokens, TokenRange { start: 0, end: code.hi });
        let ty = p.ty().unwrap_or(TyId::NONE);
        let mut name = Symbol::intern(&dream_base::written::render(code.items()));
        let mut item = None;
        let mut args = vec![];
        if ty.is_some() {
            let parts: Vec<(u32, u32)> = match ast.tys[ty].kind {
                TyKind::Path(p) => {
                    let segs = &ast.segs[p.segs];
                    let last = segs[segs.len() - 1];
                    name = Symbol::intern(base_name(last.name.sym));
                    let path: Vec<Symbol> = segs.iter().map(|s| Symbol::intern(base_name(s.name.sym))).collect();
                    if !scope.generics.contains(&segs[0].name.sym)
                        && let Some(Def::Item(r)) = self.world.resolve_path(scope.module, &path)
                        && self.world.adt_of(r).is_some()
                    {
                        item = Some(r);
                    }
                    self.split_args(&code)
                }
                TyKind::Option(_) => {
                    name = sym::OPTION;
                    vec![(0, code.hi - 1)]
                }
                TyKind::Slice(_) => vec![(1, code.hi - 1)],
                TyKind::Array(..) => {
                    let mut depth = 0i32;
                    let end = code.items().iter().position(|t| {
                        depth += t.kind.is_open() as i32 - t.kind.is_close() as i32;
                        depth == 1 && t.kind == TokenKind::Semi
                    });
                    vec![(1, end.map_or(code.hi - 1, |e| e as u32))]
                }
                TyKind::Tuple(_) => split_commas(&code, 1, code.hi - 1),
                _ => vec![],
            };
            for (lo, hi) in parts {
                let toks = code.rc.tokens.clone();
                args.push(self.type_of_tokens(&toks, TokenRange { start: lo, end: hi }, scope));
            }
        }
        Value::Type(Rc::new(TypeInfo { name, scope: scope.clone(), item, own: None, args, code, span }))
    }
    fn split_args(&self, code: &Tokens) -> Vec<(u32, u32)> {
        let items = code.items();
        let Some(open) = items.iter().position(|t| t.kind == TokenKind::Lt) else { return vec![] };
        split_commas(code, open as u32 + 1, items.len() as u32 - 1)
    }

    fn field_values(&mut self, toks: &[Token], fs: &[FieldSource], scope: &Scope) -> Value {
        let mut out = vec![];
        for (i, f) in fs.iter().enumerate() {
            let ty = self.type_of_tokens(toks, f.ty, scope);
            let default = if f.default.is_empty() { Value::none() } else { Value::some(Value::Code(Code::new(vec![Piece::Slice(input(toks, f.default, f.name.span()), Lead::default())]))) };
            let attrs = self.attrs(toks, &f.attrs);
            out.push(Value::Field(Rc::new(FieldInfo { name: Symbol::intern(token_text(&f.name)), index: i as u32, ty, default, attrs, span: f.name.span() })));
        }
        Value::list(out)
    }
    fn item_part(&mut self, t: &TypeInfo, name: &str) -> Value {
        let own = t.own.clone();
        let (toks, src, module) = match (&own, t.item) {
            (Some(i), _) => (&i.tokens.rc.tokens[..], Scan { toks: &i.tokens.rc.tokens, i: 0, end: i.tokens.rc.tokens.len() }.item(), i.module),
            (None, Some(r)) => {
                let ast = self.world.ast(r);
                (&ast.tokens[..], read_item(ast, r.item), ModId(r.file))
            }
            (None, None) => return Value::list(vec![]),
        };
        let scope = Scope { module, generics: names_of(&src.generics).collect() };
        match name {
            "fields" => self.field_values(toks, &src.fields, &scope),
            "generics" => Value::list(src.generics.iter().map(|g| Value::str(token_text(g))).collect()),
            "attrs" => self.attrs(toks, &src.attrs),
            _ => {
                let mut out = vec![];
                for (i, v) in src.variants.iter().enumerate() {
                    let fields = self.field_values(toks, &v.fields, &scope);
                    let attrs = self.attrs(toks, &v.attrs);
                    out.push(Value::VariantInfo(Rc::new(VariantInfo { name: Symbol::intern(token_text(&v.name)), index: i as u32, fields, shape: v.shape, attrs, span: v.name.span() })));
                }
                Value::list(out)
            }
        }
    }
    fn item_kind(&self, t: &TypeInfo) -> (bool, bool, bool, bool) {
        if let Some(i) = &t.own {
            let is_struct = i.parts.sort == Sort::Struct;
            return (is_struct, i.parts.sort == Sort::Enum, is_struct && i.parts.is_tuple(), i.parts.linear);
        }
        match t.item.map(|r| self.world.item(r).kind) {
            Some(ItemKind::Struct { tuple, linear, .. }) => (true, false, tuple, linear),
            Some(ItemKind::Enum { .. }) => (false, true, false, false),
            _ => (false, false, false, false),
        }
    }

    pub fn reflected(&mut self, v: &Value, name: Symbol) -> Option<Value> {
        let n = name.as_str();
        Some(match v {
            Value::Type(t) => {
                let (is_struct, is_enum, is_tuple, linear) = self.item_kind(t);
                if self.subject != t.item && !matches!(n, "name" | "args" | "span" | "text") {
                    match t.item {
                        Some(r) => self.world.look_into(r),
                        None => self.world.miss(self.here),
                    }
                }
                match n {
                    "name" => Value::str(t.name.as_str()),
                    "kind" => unit(AdtId::TYPE_KIND, if is_struct { "Struct" } else if is_enum { "Enum" } else { "Other" }),
                    "is_struct" => Value::Bool(is_struct),
                    "is_enum" => Value::Bool(is_enum),
                    "is_tuple" => Value::Bool(is_tuple),
                    "is_linear" => Value::Bool(linear),
                    "module" => Value::str(self.world.named(t.item.map_or(t.scope.module, |r| ModId(r.file)))),
                    "args" => Value::list(t.args.clone()),
                    "span" => Value::Span(t.span),
                    "text" => Value::str(self.type_text(t)),
                    "fields" | "variants" | "generics" | "attrs" => {
                        if t.own.is_some() {
                            return Some(self.item_part(t, n));
                        }
                        let key = (t.item?, name);
                        if let Some(v) = self.parts.get(&key) {
                            return Some(v.clone());
                        }
                        let v = self.item_part(t, n);
                        self.parts.insert(key, v.clone());
                        v
                    }
                    _ => return None,
                }
            }
            Value::Field(f) => match n {
                "name" => Value::str(f.name.as_str()),
                "index" => Value::usize(f.index as usize),
                "ty" => f.ty.clone(),
                "default" => f.default.clone(),
                "attrs" => f.attrs.clone(),
                "span" => Value::Span(f.span),
                _ => return None,
            },
            Value::VariantInfo(f) => match n {
                "name" => Value::str(f.name.as_str()),
                "index" => Value::usize(f.index as usize),
                "fields" => f.fields.clone(),
                "is_tuple" => Value::Bool(f.shape == VariantShape::Tuple),
                "is_unit" => Value::Bool(f.shape == VariantShape::Unit),
                "is_record" => Value::Bool(f.shape == VariantShape::Record),
                "attrs" => f.attrs.clone(),
                "span" => Value::Span(f.span),
                _ => return None,
            },
            Value::Item(i) => {
                let i = i.clone();
                self.item_field(&i, name)?
            }
            Value::Param(p) => {
                let p = p.clone();
                self.param_field(&p, n)?
            }
            Value::Module(m) => match n {
                "name" => Value::str(self.world.named(*m)),
                _ => return None,
            },
            Value::Attr(f) => match n {
                "name" => Value::str(f.name.as_str()),
                "args" => Value::Tokens(f.args.clone()),
                "span" => Value::Span(f.span),
                _ => return None,
            },
            Value::Token(t) => match n {
                "kind" => unit(AdtId::TOKEN_KIND, kind_name(t.kind)),
                "text" => Value::str(token_text(t)),
                "raw" => {
                    let mut s = String::new();
                    dream_base::written::write_token(&mut s, t);
                    Value::str(s)
                }
                "span" => Value::Span(t.span()),
                "nl" => Value::Bool(t.nl),
                "ws" => Value::Bool(t.ws),
                _ => return None,
            },
            Value::Tokens(t) => self.stream(t, n)?,
            Value::Parser(t) => match n {
                "len" => return None,
                _ => self.stream(&t.clone(), n)?,
            },
            _ => return None,
        })
    }
    fn stream(&mut self, t: &Tokens, n: &str) -> Option<Value> {
        Some(match n {
            "len" => Value::usize(t.items().len()),
            "is_empty" => Value::Bool(t.items().is_empty()),
            "span" => Value::Span(t.span()),
            "raw" | "text" => Value::str(self.tokens_text(t)),
            _ => return None,
        })
    }

    pub fn native_meta(&mut self, n: Nat, v: &Value, a: &mut [Value]) -> R<Option<Value>> {
        match v {
            Value::Item(i) => return self.change_item(n, i, a),
            Value::Module(m) if n == Nat::items => return self.items_of(*m).map(Some),
            Value::Module(m) if n == Nat::marked => {
                let Some(Value::Str(name)) = a.first() else { return Ok(None) };
                return self.items_marked(*m, name.as_str()).map(Some);
            }
            Value::Param(_) | Value::Module(_) => return Ok(None),
            _ => {}
        }
        let text = match a.first() {
            Some(Value::Str(s)) => s.as_str().to_owned(),
            _ => String::new(),
        };
        let attrs = match v {
            Value::Type(_) => self.reflected(v, Symbol::intern("attrs")).unwrap_or(Value::list(vec![])),
            Value::Field(f) => f.attrs.clone(),
            Value::VariantInfo(f) => f.attrs.clone(),
            _ => Value::Unit,
        };
        if let (Value::List(l), Nat::has | Nat::attr) = (&attrs, n) {
            let found = l.items().iter().find(|x| matches!(x, Value::Attr(a) if a.name.as_str() == text)).cloned();
            return Ok(Some(if n == Nat::has { Value::Bool(found.is_some()) } else { Value::option(found) }));
        }
        let t = match v {
            Value::Tokens(t) => t.clone(),
            Value::Parser(p) => (**p).clone(),
            Value::Token(_) if n == Nat::code => return Ok(Some(Value::Code(self.to_code(v)?))),
            Value::Token(t) if n == Nat::is => return Ok(Some(Value::Bool(token_is(t, &text)))),
            _ => return Ok(None),
        };
        let items = t.items();
        Ok(Some(match n {
            Nat::len => Value::usize(items.len()),
            Nat::is_empty | Nat::at_end => Value::Bool(items.is_empty()),
            Nat::raw | Nat::text | Nat::to_string => Value::str(self.tokens_text(&t)),
            Nat::span => Value::Span(t.span()),
            Nat::rest => Value::Tokens(t),
            Nat::first | Nat::peek => Value::option(items.first().map(token)),
            Nat::last => Value::option(items.last().map(token)),
            Nat::get | Nat::at if matches!(a, [Value::Int(_)]) => {
                let i = self.size(&a[0].clone())?;
                Value::option(items.get(i).map(token))
            }
            Nat::peek_at => {
                let i = self.size(&a.first().cloned().unwrap_or(Value::Unit))?;
                Value::option(items.get(i).map(token))
            }
            Nat::at | Nat::is => Value::Bool(matches(&t, &text).is_some()),
            Nat::close => {
                let i = self.size(&a.first().cloned().unwrap_or(Value::int(0)))?;
                if i >= items.len() || !items[i].kind.is_open() {
                    return self.trapped("`close` needs the index of an opening bracket");
                }
                Value::usize(t.close_of(i))
            }
            Nat::offset => {
                let i = self.size(&a.first().cloned().unwrap_or(Value::int(0)))?;
                Value::usize(self.token_offset(&t, i.min(items.len())))
            }
            Nat::locate => {
                let wanted = self.size(&a.first().cloned().unwrap_or(Value::int(0)))?;
                let (mut low, mut high) = (0, items.len());
                while low < high {
                    let middle = (low + high) / 2;
                    if self.token_offset(&t, middle) < wanted { low = middle + 1 } else { high = middle }
                }
                Value::usize(low)
            }
            Nat::iter | Nat::into_iter => list_iter(items.iter().map(token).collect()),
            Nat::code => Value::Code(Code::new(vec![Piece::Slice(t, Lead::default())])),
            Nat::error => self.failure(text, here(&t)),
            Nat::parts => {
                let mut out = vec![];
                let mut from = 0;
                let mut i = 0;
                while i < items.len() {
                    if let Some(k) = matches(&t.sub(i, items.len()), &text) {
                        out.push(Value::Tokens(t.sub(from, i)));
                        from = i + k;
                        i = from;
                    } else {
                        i = skip(&t, i);
                    }
                }
                if from < items.len() {
                    out.push(Value::Tokens(t.sub(from, items.len())));
                }
                Value::list(out)
            }
            _ => return Ok(None),
        }))
    }

    pub fn parse_native(&mut self, n: Nat, v: &mut Value, a: &mut [Value]) -> R<Option<Value>> {
        let mut t = match v {
            Value::Tokens(t) => t.clone(),
            Value::Parser(p) => (**p).clone(),
            _ => return Ok(None),
        };
        let text = match a.first() {
            Some(Value::Str(s)) => s.as_str().to_owned(),
            _ => String::new(),
        };
        let len = t.items().len();
        let result = match n {
            Nat::next => {
                let x = t.items().first().map(token);
                t = t.sub(len.min(1), len);
                Value::option(x)
            }
            Nat::eat => match matches(&t, &text) {
                Some(k) => {
                    t = t.sub(k, len);
                    Value::Bool(true)
                }
                None => Value::Bool(false),
            },
            Nat::expect => match matches(&t, &text) {
                Some(k) => {
                    t = t.sub(k, len);
                    Value::Unit
                }
                None => return self.expected(&t, &format!("`{text}`")),
            },
            Nat::ident => match t.items().first() {
                Some(x) if x.kind == TokenKind::Ident => {
                    let x = token(x);
                    t = t.sub(1, len);
                    x
                }
                _ => return self.expected(&t, "a name"),
            },
            Nat::group => match t.items().first() {
                Some(x) if x.kind.is_open() => {
                    let close = t.close_of(0);
                    let inner = t.sub(1, close.max(1));
                    t = t.sub((close + 1).min(len), len);
                    Value::Tokens(inner)
                }
                _ => return self.expected(&t, "`(`, `[` or `{`"),
            },
            Nat::until | Nat::skip_to => {
                let mut i = 0;
                while i < len && matches(&t.sub(i, len), &text).is_none() {
                    i = skip(&t, i);
                }
                if i >= len {
                    let end = t.sub(len, len);
                    return self.expected(&end, &format!("`{text}`"));
                }
                let before = t.sub(0, i);
                t = t.sub(i, len);
                Value::Tokens(before)
            }
            Nat::take => {
                let k = self.size(&a.first().cloned().unwrap_or(Value::Unit))?.min(len);
                let before = t.sub(0, k);
                t = t.sub(k, len);
                Value::Tokens(before)
            }
            Nat::expr | Nat::literal | Nat::block | Nat::ty | Nat::pattern | Nat::item => {
                self.burn(16)?;
                let end = match n {
                    Nat::literal => match literal(t.items()) {
                        0 => return self.expected(&t, "a text in quotes, a number, a character, `true` or `false`"),
                        n => t.lo + n as u32,
                    },
                    _ => t.hi,
                };
                let mut ast = Ast::default();
                let mut p = Parser::new(&mut ast, &t.rc.tokens, TokenRange { start: t.lo, end });
                let ok = match n {
                    Nat::expr | Nat::literal => p.expr().is_ok(),
                    Nat::block => p.block().is_ok(),
                    Nat::ty => p.ty().is_ok(),
                    Nat::pattern => p.pattern().is_ok(),
                    _ => p.item().is_ok(),
                };
                let used = p.position() - t.lo as usize;
                let diag = p.diags.first().cloned();
                self.burn(used)?;
                if !ok || diag.is_some() {
                    let (msg, span) = diag.map_or(("this does not parse".to_owned(), here(&t)), |d| (d.msg.replace("the end of the file", "the end of the input"), if d.span.is_none() { here(&t) } else { d.span }));
                    let e = self.failure(msg, span);
                    return self.fail_with(e);
                }
                let part = t.sub(0, used);
                t = t.sub(used, len);
                Value::Code(Code::new(vec![Piece::Slice(part, Lead::default())]))
            }
            _ => return Ok(None),
        };
        match v {
            Value::Parser(p) => *p = Rc::new(t),
            v => *v = Value::Tokens(t),
        }
        self.fallible = matches!(n, Nat::expect | Nat::ident | Nat::group | Nat::until | Nat::skip_to | Nat::expr | Nat::literal | Nat::block | Nat::ty | Nat::pattern | Nat::item);
        Ok(Some(result))
    }
    fn expected<T>(&mut self, t: &Tokens, what: &str) -> R<T> {
        let found = t.items().first().map_or("the end of the input".to_owned(), |x| match token_text(x) {
            "" => "nothing".to_owned(),
            s => format!("`{s}`"),
        });
        let e = self.failure(format!("expected {what}, found {found}"), here(t));
        self.fail_with(e)
    }
}

fn literal(items: &[Token]) -> usize {
    use TokenKind::*;
    match items {
        [Token { kind: StrHead, .. }, ..] => {
            let mut open = 0;
            let ends = |t: &Token| {
                open += (t.kind == StrHead) as i32 - (t.kind == StrTail) as i32;
                open == 0
            };
            items.iter().position(ends).map_or(0, |i| i + 1)
        }
        [Token { kind: Str | ByteStr | Char | Byte | Int | Float | KwTrue | KwFalse, .. }, ..] => 1,
        [Token { kind: Minus, .. }, Token { kind: Int | Float, .. }, ..] => 2,
        _ => 0,
    }
}
fn here(t: &Tokens) -> Span {
    match t.items().first() {
        Some(x) => x.span(),
        None if t.hi > 0 && t.hi as usize <= t.rc.tokens.len() && t.rc.end.is_none() => t.rc.tokens[t.hi as usize - 1].span(),
        None => t.rc.tokens.get(t.hi as usize).map_or(t.rc.end, |x| x.span()),
    }
}
fn skip(t: &Tokens, i: usize) -> usize {
    if t.items()[i].kind.is_open() { (t.close_of(i) + 1).max(i + 1) } else { i + 1 }
}
fn matches(t: &Tokens, wanted: &str) -> Option<usize> {
    let mut rest = wanted;
    for (i, x) in t.items().iter().enumerate() {
        if i > 0 && (x.ws || x.nl) || matches!(x.kind, TokenKind::Str | TokenKind::Char | TokenKind::ByteStr | TokenKind::Byte) {
            return None;
        }
        let text = token_text(x);
        rest = rest.strip_prefix(text).filter(|_| !text.is_empty())?;
        if rest.is_empty() {
            return Some(i + 1);
        }
    }
    None
}
fn split_commas(code: &Tokens, lo: u32, hi: u32) -> Vec<(u32, u32)> {
    let items = code.items();
    let mut out = vec![];
    let mut from = lo;
    let mut depth = 0i32;
    let mut i = lo as usize;
    while i < hi as usize {
        match items[i].kind {
            TokenKind::Lt => depth += 1,
            TokenKind::Gt => depth -= 1,
            TokenKind::Shr => depth -= 2,
            TokenKind::Comma if depth == 0 => {
                out.push((from, i as u32));
                from = i as u32 + 1;
            }
            _ => {}
        }
        i = skip(code, i);
    }
    if from < hi {
        out.push((from, hi));
    }
    out
}
