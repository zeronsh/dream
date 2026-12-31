use crate::eval::{Ctl, Evaluator, R};
use crate::native::Nat;
use crate::quote::{input, taken, taken_by};
use dream_base::generated::quoted;
use dream_base::written::{base_name, render, token_text};
use crate::reflect::{Scan, unit, names_of};
use crate::types::item_apart;
use crate::value::*;
use crate::world::{ItemRef, ModId};
use dream_ast::token::{TokenKind, TokenRange, link_brackets};
use dream_ast::Token;
use dream_base::{Span, Symbol, sym};
use dream_parse::word;
use std::ops::Range;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Sort {
    Fn,
    Macro,
    Struct,
    Enum,
    Trait,
    Service,
    Impl,
    Const,
    Alias,
    Test,
    Law,
    #[default]
    Other,
}
impl Sort {
    fn name(self) -> &'static str {
        match self {
            Sort::Fn => "Fn",
            Sort::Macro => "Macro",
            Sort::Struct => "Struct",
            Sort::Enum => "Enum",
            Sort::Trait => "Trait",
            Sort::Service => "Service",
            Sort::Impl => "Impl",
            Sort::Const => "Const",
            Sort::Alias => "Alias",
            Sort::Test => "Test",
            Sort::Law => "Law",
            Sort::Other => "Other",
        }
    }
    fn has_members(self) -> bool {
        matches!(self, Sort::Trait | Sort::Service | Sort::Impl)
    }
}

#[derive(Clone)]
pub struct AttributePart {
    pub name: Token,
    pub args: TokenRange,
    pub whole: Range<usize>,
}
#[derive(Clone)]
struct ParamPart {
    name: Token,
    mode: TokenKind,
    ty: TokenRange,
    default: TokenRange,
}
#[derive(Clone)]
struct ClausePart {
    word: TokenKind,
    whole: Range<usize>,
}
impl ClausePart {
    fn inside(&self) -> TokenRange {
        TokenRange { start: self.whole.start as u32 + 1, end: self.whole.end as u32 }
    }
    fn is_contract(&self) -> bool {
        matches!(self.word, TokenKind::KwRequires | TokenKind::KwEnsures)
    }
}
impl AttributePart {
    fn called(&self) -> &'static str {
        let name = base_name(self.name.sym());
        name.rsplit_once('.').map_or(name, |p| p.1)
    }
}

#[derive(Clone, Default)]
pub struct Parts {
    pub sort: Sort,
    pub attrs: Vec<AttributePart>,
    pub is_pub: bool,
    pub linear: bool,
    tuple: bool,
    name: Option<usize>,
    generic_names: Vec<Token>,
    generics: TokenRange,
    params_at: TokenRange,
    params: Vec<ParamPart>,
    result: TokenRange,
    clauses: Vec<ClausePart>,
    head_end: usize,
    body: TokenRange,
    of: TokenRange,
    ty: TokenRange,
    members: Vec<TokenRange>,
}

impl Parts {
    pub fn is_tuple(&self) -> bool {
        self.tuple
    }
}

#[derive(Clone)]
pub struct Owner {
    ty: Tokens,
    generics: Vec<Symbol>,
}
pub struct ItemInfo {
    pub tokens: Tokens,
    pub parts: Parts,
    pub module: ModId,
    pub source: Option<ItemRef>,
    pub within: Option<Owner>,
    pub beside: Code,
    pub drops_contracts: bool,
}
impl ItemInfo {
    fn toks(&self) -> &[Token] {
        &self.tokens.rc.tokens
    }
    pub fn scope(&self) -> Scope {
        let outer = self.within.iter().flat_map(|o| o.generics.iter().copied());
        Scope { module: self.module, generics: outer.chain(names_of(&self.parts.generic_names)).collect() }
    }
    fn as_owner(&self) -> Option<Owner> {
        (self.parts.sort == Sort::Impl).then(|| Owner { ty: input(self.toks(), self.parts.ty, Span::NONE), generics: names_of(&self.parts.generic_names).collect() })
    }
    pub fn name(&self) -> &'static str {
        self.parts.name.map_or("", |i| token_text(&self.toks()[i]))
    }
    pub fn span(&self) -> Span {
        self.parts.name.map_or_else(|| self.tokens.span(), |i| self.toks()[i].span())
    }
    pub fn attribute(&self, name: &str) -> impl Iterator<Item = &AttributePart> {
        self.parts.attrs.iter().filter(move |a| a.called() == name)
    }
}

impl Scan<'_> {
    pub fn parts(&mut self) -> Parts {
        use TokenKind::*;
        let mut p = Parts::default();
        while self.kind() == GroupOpen {
            self.i += 1;
        }
        while self.kind() == At && self.i + 1 < self.end {
            let start = self.i;
            let (name, args) = self.attribute();
            p.attrs.push(AttributePart { name, args, whole: start..self.i });
        }
        p.head_end = self.i;
        if self.kind() == KwPub {
            p.is_pub = true;
            self.i += 1;
        }
        let contextual = |s: &Self, w: Symbol| s.kind() == Ident && s.toks[s.i].sym() == w;
        if contextual(self, word::LINEAR) {
            p.linear = true;
            self.i += 1;
        }
        while matches!(self.kind(), KwComptime | KwGhost) {
            self.i += 1;
        }
        p.sort = match self.kind() {
            KwFn => Sort::Fn,
            KwMacro => Sort::Macro,
            KwStruct => Sort::Struct,
            KwEnum => Sort::Enum,
            KwTrait => Sort::Trait,
            KwService => Sort::Service,
            KwImpl => Sort::Impl,
            KwConst => Sort::Const,
            KwType => Sort::Alias,
            _ if contextual(self, word::TEST) => Sort::Test,
            _ if contextual(self, word::LAW) => Sort::Law,
            _ if contextual(self, sym::FOREIGN) && self.toks.get(self.i + 1).is_some_and(|t| t.kind == KwLet) => {
                self.i += 1;
                Sort::Other
            }
            _ => return p,
        };
        self.i += 1;
        if p.sort != Sort::Impl && self.i < self.end {
            if self.toks[self.i].kind.is_open() {
                return p;
            }
            p.name = Some(self.i);
            self.i += 1;
        }
        let from = self.i;
        p.generic_names = self.generic_names();
        p.generics = TokenRange { start: from as u32, end: self.i as u32 };
        match p.sort {
            Sort::Fn | Sort::Macro => self.function(&mut p),
            Sort::Impl => {
                let first = self.part(|p| p.ty().is_ok());
                (p.of, p.ty) = if self.kind() == KwFor {
                    self.i += 1;
                    (first, self.part(|p| p.ty().is_ok()))
                } else {
                    (TokenRange::default(), first)
                };
            }
            Sort::Const | Sort::Other if self.kind() == Colon => {
                self.i += 1;
                p.ty = self.part(|p| p.ty().is_ok());
            }
            _ => {}
        }
        if p.sort.has_members() {
            self.members(&mut p);
        } else if matches!(p.sort, Sort::Struct | Sort::Enum) {
            p.tuple = p.sort == Sort::Struct && self.kind() == LParen;
            self.until(LBrace);
            if self.kind() == LBrace {
                p.body = TokenRange { start: self.i as u32, end: self.close() as u32 + 1 };
            }
        }
        p
    }
    fn until(&mut self, wanted: TokenKind) {
        while self.i < self.end && self.kind() != wanted {
            self.i = if self.kind().is_open() { self.close().max(self.i) + 1 } else { self.i + 1 };
        }
    }
    fn members(&mut self, p: &mut Parts) {
        use TokenKind::*;
        self.until(LBrace);
        if self.i >= self.end {
            return;
        }
        let close = self.close();
        p.body = TokenRange { start: self.i as u32, end: close as u32 + 1 };
        let end = std::mem::replace(&mut self.end, close);
        self.i += 1;
        while self.i < self.end {
            let at = self.i;
            if matches!(self.kind(), Semi | Comma | GroupOpen | GroupClose) {
                self.i += 1;
                continue;
            }
            let member = self.part(|p| p.item().is_ok());
            if member.end as usize > at {
                p.members.push(member);
            }
            self.i = self.i.max(at + 1);
        }
        self.end = end;
    }
    fn function(&mut self, p: &mut Parts) {
        use TokenKind::*;
        if self.kind() != LParen {
            return;
        }
        let close = self.close();
        p.params_at = TokenRange { start: self.i as u32 + 1, end: close as u32 };
        let end = std::mem::replace(&mut self.end, close);
        self.i += 1;
        while self.i < self.end {
            let at = self.i;
            if matches!(self.kind(), Comma | GroupOpen | GroupClose) {
                self.i += 1;
                continue;
            }
            let mode = if matches!(self.kind(), KwMut | KwMove) { self.kind() } else { Eof };
            self.i += (mode != Eof) as usize;
            if self.i >= self.end || self.toks[self.i].kind.is_open() {
                break;
            }
            let name = self.toks[self.i];
            self.i += 1;
            let mut part = ParamPart { name, mode, ty: TokenRange::default(), default: TokenRange::default() };
            if self.kind() == Colon {
                self.i += 1;
                part.ty = self.part(|p| p.ty().is_ok());
                self.part(|p| p.from_clause().is_ok());
            }
            if self.kind() == Eq {
                self.i += 1;
                part.default = self.part(|p| p.expr().is_ok());
            }
            p.params.push(part);
            self.i = self.i.max(at + 1);
        }
        self.end = end;
        self.i = close + 1;
        if self.kind() == Arrow {
            self.i += 1;
            p.result = self.part(|p| p.ty().is_ok());
            self.part(|p| p.from_clause().is_ok());
        }
        p.head_end = self.i;
        while self.i < self.end {
            let start = self.i;
            let word = self.kind();
            match word {
                GroupOpen | GroupClose if matches!(self.toks.get(self.i + 1).map(|t| t.kind), Some(KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere | GroupOpen | GroupClose)) => {
                    self.i += 1;
                    continue;
                }
                KwRequires | KwEnsures => {
                    self.i += 1;
                    self.part(|p| p.head_expr().is_ok());
                }
                KwNeeds | KwFails => {
                    self.i += 1;
                    self.part(|p| p.ty().is_ok());
                    while self.kind() == Comma {
                        self.i += 1;
                        self.part(|p| p.ty().is_ok());
                    }
                }
                KwWhere => {
                    self.i += 1;
                    while self.i < self.end && !matches!(self.kind(), LBrace | KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere) {
                        self.i = if self.kind().is_open() { self.close().max(self.i) + 1 } else { self.i + 1 };
                    }
                }
                _ => break,
            }
            self.i = self.i.max(start + 1).min(self.end);
            p.clauses.push(ClausePart { word, whole: start..self.i });
            p.head_end = self.i;
        }
        while self.kind() == GroupOpen {
            self.i += 1;
        }
        if self.kind() == LBrace {
            p.body = TokenRange { start: self.i as u32, end: self.close() as u32 + 1 };
        }
    }
}

fn read_parts(toks: &[Token]) -> Parts {
    Scan { toks, i: 0, end: toks.len() }.parts()
}
fn on_a_line(mut toks: Vec<Token>) -> Vec<Token> {
    if let Some(t) = toks.first_mut() {
        t.nl = true;
    }
    toks
}

pub struct Contract {
    member: &'static str,
    clause: String,
}

impl Evaluator<'_> {
    pub fn item_info(&self, tokens: Tokens, module: ModId, source: Option<ItemRef>, within: Option<Owner>) -> ItemInfo {
        let tokens = match item_apart(&tokens.rc.tokens, TokenRange { start: tokens.lo, end: tokens.hi }) {
            Some(split) => Tokens { lo: 0, hi: split.len() as u32, rc: Rc::new(tokens.rc.with(split)) },
            None => tokens,
        };
        let parts = read_parts(&tokens.rc.tokens);
        ItemInfo { tokens, parts, module, source, within, beside: Code::default(), drops_contracts: false }
    }
    pub fn item_value(&self, r: ItemRef, within: Option<ItemRef>) -> Rc<ItemInfo> {
        let ast = self.world.ast(r);
        let tokens = |i: ItemRef| input(&ast.tokens, ast.items[i.item].tokens, ast.items[i.item].span);
        let target = within.and_then(|w| self.item_info(tokens(w), ModId(w.file), Some(w), None).as_owner());
        Rc::new(self.item_info(tokens(r), ModId(r.file), Some(r), target))
    }
    fn look_at(&self, i: &ItemInfo) {
        if let Some(r) = i.source.filter(|r| self.subject != Some(*r)) {
            self.world.look_into(r);
        }
    }

    fn piece(&self, i: &ItemInfo, r: TokenRange) -> Value {
        Value::Code(Code::new(vec![Piece::Slice(input(i.toks(), r, i.span()), Lead::default())]))
    }
    fn types_in(&mut self, i: &ItemInfo, word: TokenKind) -> Value {
        let (scope, mut out) = (i.scope(), vec![]);
        for c in i.parts.clauses.iter().filter(|c| c.word == word) {
            let mut s = Scan { toks: i.toks(), i: c.whole.start, end: c.whole.end };
            while s.i < s.end {
                s.i += 1;
                let at = s.i;
                let r = s.part(|p| p.ty().is_ok());
                if r.is_empty() {
                    break;
                }
                out.push(self.type_of_tokens(i.toks(), r, &scope));
                s.i = s.i.max(at + 1);
            }
        }
        Value::list(out)
    }
    fn param_values(&mut self, i: &ItemInfo) -> Value {
        let (scope, mut out) = (i.scope(), vec![]);
        for p in &i.parts.params {
            let ty = if p.ty.is_empty() { Value::none() } else { Value::some(self.type_of_tokens(i.toks(), p.ty, &scope)) };
            let default = if p.default.is_empty() { Value::none() } else { Value::some(self.piece(i, p.default)) };
            out.push(Value::Param(Rc::new(ParamInfo { name: p.name, mode: p.mode, ty, default })));
        }
        Value::list(out)
    }
    fn members_of(&mut self, i: &ItemInfo) -> Value {
        let target = i.as_owner();
        let world = self.world;
        let known: Vec<Option<ItemRef>> = match i.source.map(|r| (r, world.item(r).kind)) {
            Some((r, dream_ast::ItemKind::Impl { items, .. } | dream_ast::ItemKind::Trait { items, .. } | dream_ast::ItemKind::Service { items, .. })) if world.ast(r).item_lists[items].len() == i.parts.members.len() => {
                world.ast(r).item_lists[items].iter().map(|m| Some(ItemRef { file: r.file, item: *m })).collect()
            }
            _ => vec![None; i.parts.members.len()],
        };
        let members = i.parts.members.iter().zip(known).map(|(m, source)| Value::Item(Rc::new(self.item_info(input(i.toks(), *m, i.span()), i.module, source, target.clone()))));
        Value::list(members.collect())
    }
    pub fn passed(&self, p: &ParamInfo) -> Vec<Piece> {
        let plain = |t: Token, ws: bool| Piece::Token(Token { nl: false, ws, ..t });
        match p.mode {
            TokenKind::Eof => vec![plain(p.name, false)],
            k => vec![Piece::Quoted(Token::synth(k, sym::EMPTY, Span::NONE)), plain(p.name, true)],
        }
    }
    fn arguments_of(&self, i: &ItemInfo) -> Value {
        let mut out = vec![];
        for p in i.parts.params.iter().filter(|p| p.name.sym() != sym::SELF_VALUE) {
            if !out.is_empty() {
                out.push(Piece::Quoted(Token { ws: false, ..Token::synth(TokenKind::Comma, sym::EMPTY, Span::NONE) }));
            }
            let lead = !out.is_empty();
            let info = ParamInfo { name: p.name, mode: p.mode, ty: Value::Unit, default: Value::Unit };
            out.push(Piece::Code(Code::new(self.passed(&info)), Lead { nl: false, ws: lead }));
        }
        Value::Code(Code::new(out))
    }
    pub fn taker(&self) -> ModId {
        self.running.unwrap_or(self.here)
    }
    fn path_of_item(&mut self, i: &ItemInfo) -> Value {
        let by = self.taker();
        let name = Symbol::intern(i.name());
        let tight = |k: TokenKind, s: Symbol| Token { ws: false, ..Token::synth(k, s, Span::NONE) };
        Value::Code(match &i.within {
            Some(target) => {
                let home = self.type_of_tokens(&target.ty.rc.tokens, TokenRange { start: target.ty.lo, end: target.ty.hi }, &i.scope());
                let Value::Type(t) = home else { return Value::Code(Code::default()) };
                let owner = t.item.map_or(i.module, |_| t.home());
                let head = taken_by(self.marked(t.name, owner), by);
                Code::new(vec![Piece::Quoted(tight(TokenKind::Ident, head)), Piece::Quoted(tight(TokenKind::Dot, sym::EMPTY)), Piece::Quoted(tight(TokenKind::Ident, name))])
            }
            None => Code::new(vec![Piece::Quoted(tight(TokenKind::Ident, taken_by(self.marked(name, i.module), by)))]),
        })
    }
    fn own_type(&mut self, i: &Rc<ItemInfo>) -> Value {
        match i.parts.sort {
            Sort::Struct | Sort::Enum => Value::some(self.type_from_item(i)),
            Sort::Impl => Value::some(self.type_of_tokens(i.toks(), i.parts.ty, &i.scope())),
            Sort::Const | Sort::Other if !i.parts.ty.is_empty() => Value::some(self.type_of_tokens(i.toks(), i.parts.ty, &i.scope())),
            _ => Value::none(),
        }
    }

    pub fn item_field(&mut self, i: &Rc<ItemInfo>, name: Symbol) -> Option<Value> {
        let p = &i.parts;
        let n = name.as_str();
        if !matches!(n, "name" | "kind" | "module" | "is_pub" | "attrs" | "span" | "path") {
            self.look_at(i);
        }
        let contracts = |s: &Self, w: TokenKind| Value::list(p.clauses.iter().filter(|c| c.word == w).map(|c| s.piece(i, c.inside())).collect());
        Some(match n {
            "name" => Value::str(i.name()),
            "kind" => unit(AdtId::ITEM_KIND, p.sort.name()),
            "module" => Value::str(self.world.named(i.module)),
            "is_pub" => Value::Bool(p.is_pub),
            "is_linear" => Value::Bool(p.linear),
            "is_method" => Value::Bool(p.params.first().is_some_and(|p| p.name.sym() == sym::SELF_VALUE)),
            "span" => Value::Span(i.span()),
            "attrs" => Value::list(p.attrs.iter().map(|a| Value::Attr(Rc::new(AttrInfo { name: Symbol::intern(a.called()), args: taken(input(i.toks(), a.args, a.name.span()), self.taker()), span: a.name.span() }))).collect()),
            "generics" => Value::list(p.generic_names.iter().map(|g| Value::str(token_text(g))).collect()),
            "params" => self.param_values(i),
            "result" => match p.result.is_empty() {
                true => Value::none(),
                false => Value::some(self.type_of_tokens(i.toks(), p.result, &i.scope())),
            },
            "services" => self.types_in(i, TokenKind::KwNeeds),
            "errors" => self.types_in(i, TokenKind::KwFails),
            "preconditions" => contracts(self, TokenKind::KwRequires),
            "postconditions" => contracts(self, TokenKind::KwEnsures),
            "body" if p.sort == Sort::Fn && !p.body.is_empty() => Value::some(self.piece(i, p.body)),
            "body" => Value::none(),
            "ty" => self.own_type(i),
            "of" if !p.of.is_empty() => Value::some(self.type_of_tokens(i.toks(), p.of, &i.scope())),
            "of" => Value::none(),
            "items" => self.members_of(i),
            "arguments" => self.arguments_of(i),
            "path" => self.path_of_item(i),
            "fields" | "variants" => match self.own_type(i) {
                Value::Enum(e) if e.fields.is_some() && matches!(p.sort, Sort::Struct | Sort::Enum) => self.reflected(&e.fields.unwrap()[0].clone(), name)?,
                _ => Value::list(vec![]),
            },
            _ => return None,
        })
    }
    pub fn param_field(&mut self, p: &ParamInfo, n: &str) -> Option<Value> {
        Some(match n {
            "name" => Value::str(token_text(&p.name)),
            "mode" => unit(AdtId::PASSING, match p.mode {
                TokenKind::KwMut => "Mut",
                TokenKind::KwMove => "Move",
                _ => "Read",
            }),
            "ty" => p.ty.clone(),
            "default" => p.default.clone(),
            "is_self" => Value::Bool(p.name.sym() == sym::SELF_VALUE),
            "passed" => Value::Code(Code::new(self.passed(p))),
            "span" => Value::Span(p.name.span()),
            _ => return None,
        })
    }

    fn rewritten(&mut self, i: &ItemInfo, edits: Vec<(Range<usize>, Vec<Token>)>) -> R<Value> {
        let mut edits = edits;
        edits.sort_by_key(|e| (e.0.start, e.0.end));
        let mut out = Vec::with_capacity(i.toks().len() + edits.iter().map(|e| e.1.len()).sum::<usize>());
        let mut at = 0;
        for (r, new) in edits {
            out.extend_from_slice(&i.toks()[at..r.start]);
            out.extend(new);
            at = r.end;
        }
        out.extend_from_slice(&i.toks()[at..]);
        self.charge(out.len() * 24)?;
        self.burn(out.len())?;
        let n = out.len();
        link_brackets(&mut out, 0..n);
        let tokens = Tokens { hi: n as u32, lo: 0, rc: Rc::new(TokenText::new(out, i.tokens.rc.end)) };
        let new = ItemInfo { beside: i.beside.clone(), drops_contracts: i.drops_contracts, ..self.item_info(tokens, i.module, None, i.within.clone()) };
        Ok(Value::Item(Rc::new(new)))
    }
    fn laid(&mut self, v: Option<&Value>) -> R<Vec<Token>> {
        let code = match v {
            Some(v) => self.to_code(v)?,
            None => Code::default(),
        };
        Ok(self.flatten(&code))
    }
    fn wrong_sort<T>(&mut self, i: &ItemInfo, method: &str, wanted: &str) -> R<T> {
        let shown = if i.name().is_empty() { "this item".to_owned() } else { format!("`{}`", i.name()) };
        self.trapped(format!("`{method}` works on {wanted}, and {shown} is none"))
    }

    pub fn change_item(&mut self, n: Nat, i: &Rc<ItemInfo>, a: &[Value]) -> R<Option<Value>> {
        let p = &i.parts;
        let is_fn = matches!(p.sort, Sort::Fn | Sort::Macro);
        let made = |k: TokenKind| Token::synth(k, sym::EMPTY, quoted(Span::NONE));
        let word = |k: TokenKind| Token { nl: true, ..made(k) };
        let joined = |k: TokenKind, mut new: Vec<Token>| {
            if let Some(t) = new.first_mut() {
                (t.nl, t.ws) = (false, true);
            }
            [vec![word(k)], new].concat()
        };
        let text = match a.first() {
            Some(Value::Str(s)) => s.as_str().to_owned(),
            _ => String::new(),
        };
        self.look_at(i);
        let end = i.toks().len();
        let edits = match n {
            Nat::has => return Ok(Some(Value::Bool(i.attribute(&text).next().is_some()))),
            Nat::attr => {
                let Some(Value::List(all)) = self.item_field(i, Symbol::intern("attrs")) else { return Ok(None) };
                return Ok(Some(Value::option(all.items().iter().find(|x| matches!(x, Value::Attr(a) if a.name.as_str() == text)).cloned())));
            }
            Nat::with_name => {
                let Some(at) = p.name else { return self.wrong_sort(i, "with_name", "items with a name") };
                let name = self.identifier(&text)?;
                let name = self.flatten(&name);
                let ws = i.toks()[at].ws;
                vec![(at..at + 1, name.into_iter().map(|t| Token { ws, ..t }).collect())]
            }
            Nat::with_body => {
                if !is_fn {
                    return self.wrong_sort(i, "with_body", "functions");
                }
                let mut body = self.laid(a.first())?;
                if body.first().is_none_or(|t| t.kind != TokenKind::LBrace) || body[0].close_index() + 1 != body.len() {
                    body = [vec![made(TokenKind::LBrace)], body, vec![made(TokenKind::RBrace)]].concat();
                }
                body[0].nl = !p.clauses.is_empty();
                body[0].ws = true;
                let at = if p.body.is_empty() { p.head_end..p.head_end } else { p.body.range() };
                vec![(at, body)]
            }
            Nat::with_result => {
                if !is_fn {
                    return self.wrong_sort(i, "with_result", "functions");
                }
                let ty = self.laid(a.first())?;
                match p.result.is_empty() {
                    true => {
                        let at = p.params_at.end as usize + 1;
                        vec![(at..at, [vec![made(TokenKind::Arrow)], ty.into_iter().enumerate().map(|(i, t)| Token { ws: t.ws || i == 0, ..t }).collect()].concat())]
                    }
                    false => vec![(p.result.range(), ty.into_iter().enumerate().map(|(i, t)| Token { ws: t.ws || i == 0, ..t }).collect())],
                }
            }
            Nat::add_needs | Nat::add_fails | Nat::add_requires | Nat::add_ensures => {
                if !is_fn {
                    return self.wrong_sort(i, "add_needs", "functions");
                }
                let kind = match n {
                    Nat::add_needs => TokenKind::KwNeeds,
                    Nat::add_fails => TokenKind::KwFails,
                    Nat::add_requires => TokenKind::KwRequires,
                    _ => TokenKind::KwEnsures,
                };
                let new = self.laid(a.first())?;
                if new.is_empty() {
                    return Ok(Some(Value::Item(i.clone())));
                }
                let listed = matches!(kind, TokenKind::KwNeeds | TokenKind::KwFails);
                if listed && p.clauses.iter().filter(|c| c.word == kind).any(|c| names_already(&i.toks()[c.inside().range()], &new)) {
                    return Ok(Some(Value::Item(i.clone())));
                }
                vec![(p.head_end..p.head_end, joined(kind, new))]
            }
            Nat::add_param => {
                if !is_fn {
                    return self.wrong_sort(i, "add_param", "functions");
                }
                let mut new = self.laid(a.first())?;
                let at = p.params_at.end as usize;
                if !p.params.is_empty() && i.toks()[at - 1].kind != TokenKind::Comma {
                    new.insert(0, Token { ws: false, ..made(TokenKind::Comma) });
                    new[1].ws = true;
                }
                vec![(at..at, new)]
            }
            Nat::add_field | Nat::add_item => {
                let fits = if n == Nat::add_field { matches!(p.sort, Sort::Struct | Sort::Enum) } else { p.sort.has_members() };
                if !fits || p.body.is_empty() {
                    return if n == Nat::add_field { self.wrong_sort(i, "add_field", "structs with named fields and enums") } else { self.wrong_sort(i, "add_item", "impls, traits and services") };
                }
                let at = p.body.end as usize - 1;
                let mut new = on_a_line(self.laid(a.first())?);
                if at < end && at > p.body.start as usize + 1 && !i.toks()[at].nl && i.toks()[at - 1].kind != TokenKind::Comma && n == Nat::add_field {
                    new.insert(0, Token { ws: false, ..made(TokenKind::Comma) });
                }
                vec![(at..at, new), (at..at + 1, vec![Token { nl: true, ..i.toks()[at] }])]
            }
            Nat::add_attr => {
                let at = p.attrs.last().map_or(0, |a| a.whole.end);
                let new = on_a_line(self.laid(a.first())?);
                if at >= end {
                    return Ok(Some(Value::Item(i.clone())));
                }
                vec![(at..at, new), (at..at + 1, vec![Token { nl: true, ..i.toks()[at] }])]
            }
            Nat::without_attr => i.attribute(&text).map(|a| (a.whole.clone(), vec![])).collect(),
            Nat::without_contracts => {
                let own = p.clauses.iter().filter(|c| c.is_contract()).map(|c| (c.whole.clone(), vec![]));
                let edits = own.chain(self.contracts_inside(i)).collect();
                let Value::Item(new) = self.rewritten(i, edits)? else { return Ok(None) };
                let mut new = Rc::into_inner(new).expect("a new item");
                new.drops_contracts = true;
                return Ok(Some(Value::Item(Rc::new(new))));
            }
            Nat::beside => {
                let code = match a.first() {
                    Some(v) => self.to_code(v)?,
                    None => Code::default(),
                };
                let mut both = i.beside.clone();
                both.push(Piece::Code(code, Lead { nl: true, ws: true }));
                let copy = ItemInfo { tokens: i.tokens.clone(), parts: i.parts.clone(), within: i.within.clone(), beside: both, ..**i };
                return Ok(Some(Value::Item(Rc::new(copy))));
            }
            _ => return Ok(None),
        };
        self.rewritten(i, edits).map(Some)
    }
    fn contracts_inside(&self, i: &ItemInfo) -> Vec<(Range<usize>, Vec<Token>)> {
        let mut out = vec![];
        for m in &i.parts.members {
            let member = input(i.toks(), *m, Span::NONE);
            let parts = read_parts(&member.rc.tokens);
            let by = m.start as usize;
            out.extend(parts.clauses.iter().filter(|c| c.is_contract()).map(|c| (c.whole.start + by..c.whole.end + by, vec![])));
        }
        if i.parts.sort == Sort::Struct && !i.parts.body.is_empty() {
            out.extend(invariants(i.toks(), i.parts.body).into_iter().map(|r| (r, vec![])));
        }
        out
    }

    pub fn contracts(&self, i: &ItemInfo) -> Vec<Contract> {
        let shown = |toks: &[Token]| render(&toks.iter().map(|t| Token { nl: false, ws: t.ws || t.nl, ..*t }).collect::<Vec<_>>());
        let of = |toks: &[Token], parts: &Parts, member: &'static str, out: &mut Vec<Contract>| {
            out.extend(parts.clauses.iter().filter(|c| c.is_contract()).map(|c| Contract { member, clause: shown(&toks[c.whole.clone()]) }));
        };
        let mut out = vec![];
        of(i.toks(), &i.parts, "", &mut out);
        for m in &i.parts.members {
            let member = input(i.toks(), *m, Span::NONE);
            let parts = read_parts(&member.rc.tokens);
            let name = parts.name.map_or("", |n| token_text(&member.rc.tokens[n]));
            of(&member.rc.tokens, &parts, name, &mut out);
        }
        if i.parts.sort == Sort::Struct && !i.parts.body.is_empty() {
            out.extend(invariants(i.toks(), i.parts.body).into_iter().map(|r| Contract { member: "", clause: shown(&i.toks()[r]) }));
        }
        out
    }
    pub fn lost_contract(&self, before: &ItemInfo, after: &ItemInfo) -> Option<String> {
        if after.drops_contracts {
            return None;
        }
        let mut kept = self.contracts(after);
        self.contracts(before).into_iter().find_map(|c| match kept.iter().position(|k| k.member == c.member && k.clause == c.clause) {
            Some(at) => {
                kept.swap_remove(at);
                None
            }
            None if c.member.is_empty() => Some(format!("`{}`", c.clause)),
            None => Some(format!("`{}` of `{}`", c.clause, c.member)),
        })
    }

    pub fn items_of(&mut self, m: ModId) -> R<Value> {
        if !self.world.is_settled {
            return Err(Ctl::Later);
        }
        self.world.miss(self.here);
        self.world.miss(m);
        self.world.sm.unread.listed(&self.world.module(m).name);
        let mut out = vec![];
        for r in self.world.items_in(m) {
            let it = &self.world.asts[r.file as usize].items[r.item];
            if it.tokens.is_empty() || matches!(it.kind, dream_ast::ItemKind::Use(_) | dream_ast::ItemKind::MacroCall { .. } | dream_ast::ItemKind::Error) {
                continue;
            }
            self.burn((it.tokens.end - it.tokens.start) as usize / 8 + 8)?;
            out.push(Value::Item(self.item_value(r, None)));
        }
        Ok(Value::list(out))
    }
    pub fn uses_of(&mut self, m: ModId) -> R<Value> {
        if !self.world.is_settled {
            return Err(Ctl::Later);
        }
        self.world.sm.unread.listed(&self.world.module(m).name);
        let sees_all = [self.taker(), self.here].iter().any(|by| self.world.are_of_one_package(*by, m));
        let Some(adt) = self.world.of_macros("Use") else { return self.trapped("`uses` needs `std.macros`") };
        let mut out = vec![];
        for b in self.world.uses_in(m) {
            self.burn(8)?;
            if sees_all || b.is_pub {
                let item = b.item.map_or_else(Value::none, |i| Value::some(Value::str(i)));
                out.push(Value::Struct(Rc::new(Record { adt, fields: vec![Value::str(b.name.as_str()), Value::Module(b.module), item, Value::Bool(b.is_pub)] })));
            }
        }
        Ok(Value::list(out))
    }
    pub fn items_marked(&mut self, m: ModId, name: &str) -> R<Value> {
        let Value::List(all) = self.items_of(m)? else { return Ok(Value::list(vec![])) };
        let mut out = vec![];
        for v in all.items() {
            let Value::Item(i) = v else { continue };
            if i.attribute(name).next().is_some() {
                out.push(v.clone());
            }
            if i.parts.members.is_empty() {
                continue;
            }
            self.look_at(i);
            let Value::List(members) = self.members_of(i) else { continue };
            out.extend(members.items().iter().filter(|m| matches!(m, Value::Item(m) if m.attribute(name).next().is_some())).cloned());
        }
        Ok(Value::list(out))
    }
    pub fn module_value(&mut self, name: Option<&str>) -> Option<Value> {
        let Some(name) = name else { return Some(Value::Module(self.here)) };
        self.world.miss(self.here);
        self.world.sm.unread.asked_for_module(name);
        let path: Vec<Symbol> = name.split('.').map(Symbol::intern).collect();
        self.world.seen_from(self.here, &path).map(Value::Module)
    }

    pub fn item_from(&mut self, v: &Value, module: ModId) -> R<Value> {
        let code = self.to_code(v)?;
        let mut tokens = self.flatten(&code);
        let n = tokens.len();
        let mut ast = dream_ast::Ast::default();
        let mut p = dream_parse::Parser::new(&mut ast, &tokens, TokenRange { start: 0, end: n as u32 });
        let read = p.item().is_ok() && p.position() == n;
        if let Some(d) = p.diags.first() {
            let e = self.failure(d.msg.clone(), d.span);
            return self.fail_with(e);
        }
        if !read {
            let e = self.failure("this is not one item", self.code_span(&code));
            return self.fail_with(e);
        }
        if let Some(t) = tokens.first_mut() {
            t.nl = true;
        }
        let tokens = Tokens { hi: n as u32, lo: 0, rc: Rc::new(TokenText::new(tokens, self.site)) };
        self.fallible = true;
        Ok(Value::Item(Rc::new(self.item_info(tokens, module, None, None))))
    }
}

fn names_already(listed: &[Token], new: &[Token]) -> bool {
    let word = |t: &[Token]| render(&t.iter().map(|t| Token { nl: false, ws: false, ..*t }).collect::<Vec<_>>());
    let new = word(new);
    listed.split(|t| t.kind == TokenKind::Comma).any(|l| word(l) == new)
}
fn invariants(toks: &[Token], body: TokenRange) -> Vec<Range<usize>> {
    let mut s = Scan { toks, i: body.start as usize + 1, end: body.end as usize - 1 };
    let mut out = vec![];
    while s.i < s.end {
        let at = s.i;
        if s.kind() == TokenKind::KwInvariant {
            s.i += 1;
            s.part(|p| p.expr().is_ok());
            out.push(at..s.i);
            s.i = s.i.max(at + 1);
        } else {
            s.i = if s.kind().is_open() { s.close().max(at) + 1 } else { at + 1 };
        }
    }
    out
}
