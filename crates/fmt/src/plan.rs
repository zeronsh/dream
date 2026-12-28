use dream_parse::comments::comments;
use crate::bodies::MacroBody;
use crate::roles::{Role, Roles, Tokens, is_machine, spaced};
use dream_ast::TokenKind::*;
use dream_ast::*;
use dream_base::{List, Span, sym};
use dream_parse::binding_strength;

pub mod flag {
    pub const SPACE: u16 = 1;
    pub const BLANK: u16 = 1 << 1;
    pub const COMMENT: u16 = 1 << 2;
    pub const HARD: u16 = 1 << 3;
    pub const CLAUSE: u16 = 1 << 4;
    pub const BODY: u16 = 1 << 5;
    pub const ROW: u16 = 1 << 6;
    pub const OPENS: u16 = 1 << 7;
    pub const TALL: u16 = 1 << 8;
    pub const QUOTED: u16 = 1 << 9;
    pub const RAW: u16 = 1 << 10;
    pub const MACRO: u16 = 1 << 11;
    pub const LABEL: u16 = 1 << 12;
    pub const ITEM: u16 = 1 << 13;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Root,
    Braces,
    Branches,
    List,
    Fill,
    Head,
    Binary,
    Chain,
    Assign,
    Attributes,
    Stacked,
}

#[derive(Clone, Copy)]
pub struct Group {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
    pub next: u32,
    pub first: u32,
    pub last: u32,
    pub hugs: bool,
    pub moves: bool,
}

pub const NONE: u32 = 0;
pub const ROOT: u32 = 1;
pub const NEVER: u32 = u32::MAX;
const HANDLED: u32 = u32::MAX;
const LONGEST_FILLED: u32 = 20;
const SHORTEST_BROKEN: usize = 4;

pub struct Plan {
    pub marks: usize,
    pub flags: Vec<u16>,
    pub owner: Vec<u32>,
    pub first: Vec<u32>,
    pub groups: Vec<Group>,
}

pub struct Region {
    pub start: usize,
    pub end: usize,
}

struct Planner<'a> {
    ast: &'a Ast,
    text: &'a str,
    base: u32,
    toks: Tokens<'a>,
    roles: Vec<Role>,
    plan: Plan,
    given: Vec<u32>,
    links: Vec<usize>,
}

fn prefer_newline(k: TokenKind) -> bool {
    !matches!(k, Comma | Semi) && !k.is_open()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    AtEnd,
    OfMachine,
    NextBrace,
    Absent,
}

fn is_clause(k: TokenKind) -> bool {
    matches!(k, KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere)
}

pub fn plan(ast: &Ast, text: &str, base: u32, raw: &[Region], bodies: &[MacroBody]) -> Plan {
    let n = ast.tokens.len();
    let nowhere = Group { kind: Kind::Root, start: 0, end: 0, next: NONE, first: 0, last: 0, hugs: false, moves: false };
    let mut p = Planner {
        ast,
        text,
        base,
        toks: Tokens::new(&ast.tokens),
        roles: Roles::of(ast),
        plan: Plan { marks: 0, flags: vec![0; n], owner: vec![NONE; n], first: vec![NONE; n], groups: Vec::with_capacity(ast.exprs.len() / 2 + 2) },
        given: vec![NONE; ast.exprs.len()],
        links: vec![],
    };
    p.plan.groups.extend([nowhere; 2]);
    let spans: Vec<Span> = raw.iter().map(|r| Span::new(ast.tokens[r.start].lo, ast.tokens[r.end].lo)).collect();
    let sound = |s: Span| spans.is_empty() || !spans.iter().any(|r| r.lo <= s.lo && s.lo < r.hi);
    for at in [ast.trusted, ast.small].into_iter().flatten() {
        let first = ast.tokens.partition_point(|t| t.lo < at.lo);
        p.starts(first, ROOT);
        p.plan.marks += 1;
    }
    for item in &ast.root {
        let at = ast.items[*item].tokens.start as usize;
        p.starts(at, ROOT);
    }
    for i in ast.items.raw.iter().rev().filter(|i| sound(i.span)) {
        p.item(i);
    }
    for i in (0..ast.exprs.len()).rev() {
        if sound(ast.exprs.raw[i].span) {
            p.expr(i);
        }
    }
    for s in ast.stmts.raw.iter().filter(|s| sound(s.span)) {
        p.stmt(s);
    }
    for a in ast.arms.raw.iter().filter(|a| sound(ast.pats[a.pat].span)) {
        p.assign(a.body);
    }
    for pat in ast.pats.raw.iter().filter(|p| sound(p.span)) {
        p.pattern(pat);
    }
    for body in bodies {
        p.members_of(body.block);
    }
    p.breaks(raw, bodies);
    p.plan
}

impl Planner<'_> {
    fn kind(&self, i: usize) -> TokenKind {
        self.toks.all[i].kind
    }
    fn at(&mut self, lo: u32) -> usize {
        self.toks.from(lo)
    }
    fn first_of(&mut self, e: ExprId) -> usize {
        let e = self.ast.exprs[e];
        let at = self.at(e.span.lo);
        let after_move = matches!(e.kind, ExprKind::Closure { owned: true, .. }) && at > 0 && self.kind(at) != KwMove && self.kind(at - 1) == KwMove;
        at - after_move as usize
    }
    fn end_of(&mut self, e: ExprId) -> usize {
        self.at(self.ast.exprs[e].span.hi)
    }
    fn letters(&mut self, e: ExprId) -> u32 {
        let (start, end) = (self.first_of(e), self.end_of(e));
        self.toks.all[start..end].iter().map(|t| t.hi - t.lo).sum()
    }
    fn set(&mut self, i: usize, flag: u16) {
        self.plan.flags[i] |= flag;
    }
    fn open(&mut self, kind: Kind, start: usize, end: usize) -> u32 {
        let id = self.plan.groups.len() as u32;
        let mut before = NONE;
        let mut after = self.plan.first[start];
        while after != NONE && self.plan.groups[after as usize].end >= end as u32 {
            before = after;
            after = self.plan.groups[after as usize].next;
        }
        self.plan.groups.push(Group { kind, start: start as u32, end: end as u32, next: after, first: 0, last: 0, hugs: false, moves: false });
        if before == NONE { self.plan.first[start] = id } else { self.plan.groups[before as usize].next = id }
        self.set(start, flag::OPENS);
        id
    }
    fn own(&mut self, i: usize, group: u32) {
        self.plan.owner[i] = group;
    }
    fn starts(&mut self, i: usize, group: u32) {
        self.own(i, group);
        self.set(i, flag::ITEM);
    }
    fn element(&mut self, lo: u32) -> usize {
        let mut i = self.at(lo);
        while i > 0 && self.kind(i - 1) != Comma && !self.kind(i - 1).is_open() && self.roles[i - 1] != Role::AngleOpen {
            i -= 1;
        }
        i
    }
    fn bracket(&mut self, kind: Kind, open: usize) -> u32 {
        let close = self.toks.all[open].close_index();
        let group = self.open(kind, open, close + 1);
        if close > open + 1 {
            self.own(close, group);
            self.own(open + 1, group);
            if self.kind(close - 1) == Comma {
                self.set(open + 1, flag::HARD);
            }
        }
        group
    }
    fn braces(&mut self, open: usize) -> u32 {
        let group = self.bracket(Kind::Braces, open);
        self.keep_open(open);
        group
    }
    fn keep_open(&mut self, open: usize) {
        if self.toks.all[open + 1].nl && !self.kind(open + 1).is_close() {
            self.set(open + 1, flag::HARD);
        }
    }

    fn block(&mut self, e: ExprId, given: u32) {
        let ExprKind::Block { stmts, tail } = self.ast.exprs[e].kind else { return };
        let open = self.first_of(e);
        if self.kind(open) != LBrace {
            return;
        }
        let group = if given == NONE {
            self.braces(open)
        } else {
            let close = self.toks.all[open].close_index();
            if close > open + 1 {
                self.own(close, given);
                self.own(open + 1, given);
                self.keep_open(open);
            }
            given
        };
        for s in &self.ast.stmts[stmts] {
            let at = self.at(s.span.lo);
            self.own(at, group);
        }
        if tail.is_some() {
            let at = self.first_of(tail);
            self.own(at, group);
        }
    }

    fn members_of(&mut self, block: ExprId) {
        let ExprKind::Block { stmts, tail } = self.ast.exprs[block].kind else { return };
        let stmts = &self.ast.stmts[stmts];
        if tail.is_none() && stmts.iter().all(|s| matches!(s.kind, StmtKind::Item(_))) {
            for s in stmts {
                let at = self.at(s.span.lo);
                self.set(at, flag::ITEM);
            }
        }
    }

    fn attributes(&mut self, kind: Kind, attrs: List<Attr>, end: usize, always: bool) {
        let attrs = &self.ast.attrs[attrs];
        let Some(first) = attrs.first() else { return };
        let start = self.at(first.span.lo);
        let group = self.open(kind, start, end);
        for a in attrs {
            if !a.args.is_empty() {
                let open = self.at(a.name.span.hi);
                let group = self.bracket(Kind::List, open);
                self.expr_list(a.args, group);
            }
            let after = self.at(a.span.hi);
            self.own(after, group);
            if always {
                self.set(after, flag::HARD);
            }
        }
    }
    fn expr_list(&mut self, list: List<ExprId>, group: u32) {
        for e in &self.ast.expr_lists[list] {
            let at = self.first_of(*e);
            self.own(at, group);
        }
    }

    fn head(&mut self, start: usize, from: usize, end: usize, body: Body) -> Option<usize> {
        let mut i = from;
        let mut angles = 0i32;
        let mut clause = NONE;
        let mut found = None;
        let mut has_clauses = false;
        let group = self.open(Kind::Head, start, end);
        while i < end {
            let t = self.toks.all[i];
            let role = self.roles[i];
            if t.kind == LBrace && angles <= 0 && body == Body::NextBrace {
                found = Some(i);
                break;
            }
            if (is_clause(t.kind) || body == Body::OfMachine && self.is_machine_clause(i)) && role != Role::InnerClause && angles <= 0 {
                self.own(i, group);
                self.set(i, flag::CLAUSE | flag::HARD);
                has_clauses = true;
                self.close_clause(clause, i);
                clause = if matches!(t.kind, KwRequires | KwEnsures) { NONE } else { self.open(Kind::Fill, i, i + 1) };
            }
            match role {
                Role::AngleOpen => angles += 1,
                Role::AngleClose | Role::ImplClose => angles -= if matches!(t.kind, Shr | ShrEq) { 2 } else { 1 },
                _ => {}
            }
            if t.kind == Comma && clause != NONE && angles <= 0 && i + 1 < end {
                self.own(i + 1, clause);
            }
            i = if t.kind.is_open() { t.close_index() } else { i } + 1;
        }
        self.close_clause(clause, i.min(end));
        self.plan.groups[group as usize].end = i.min(end) as u32;
        if matches!(body, Body::AtEnd | Body::OfMachine) {
            found = Some(end);
        }
        if let Some(open) = found {
            self.body(open, group);
            if has_clauses {
                self.after_clauses(open);
            }
        }
        found
    }
    fn close_clause(&mut self, clause: u32, end: usize) {
        if clause != NONE {
            self.plan.groups[clause as usize].end = end as u32;
        }
    }
    fn after_clauses(&mut self, open: usize) {
        self.set(open, flag::HARD);
        if !self.kind(open + 1).is_close() {
            self.set(open + 1, flag::HARD);
        }
    }
    fn body(&mut self, open: usize, head: u32) {
        self.plan.groups[head as usize].end = open as u32;
        self.own(open, head);
        self.set(open, flag::BODY);
    }

    fn item(&mut self, item: &Item) {
        let ast = self.ast;
        let (start, end) = (item.tokens.start as usize, item.tokens.end as usize);
        let is_type = !matches!(item.kind, ItemKind::Fn(_) | ItemKind::Const { .. } | ItemKind::TypeAlias { .. });
        self.attributes(Kind::Stacked, item.attrs, end, is_type);
        let after_attrs = ast.attrs[item.attrs].last().map_or(start, |a| self.at(a.span.hi));
        let name = if item.name.is_none() { after_attrs } else { self.at(item.name.span.lo) };
        match item.kind {
            ItemKind::Fn(f) => {
                let mut open = name + 1;
                while open < end && self.kind(open) != LParen {
                    open += 1;
                }
                if open == end {
                    return;
                }
                let group = self.bracket(Kind::List, open);
                for p in &ast.params[f.params] {
                    let at = self.element(p.name.span.lo);
                    self.own(at, group);
                }
                let close = self.toks.all[open].close_index();
                let has_body = !f.body_tokens.is_empty();
                if is_machine(&f) {
                    self.machine(close, f.body_tokens);
                }
                let body = if has_body { f.body_tokens.start as usize } else { end };
                self.head(after_attrs, close + 1, body, if is_machine(&f) { Body::OfMachine } else if has_body { Body::AtEnd } else { Body::Absent });
            }
            ItemKind::Struct { fields, invariants, tuple, .. } => {
                if tuple {
                    let open = self.element(ast.fields[fields].first().map_or(ast.tokens[end - 1].lo, |f| f.name.span.lo));
                    if open > 0 && self.kind(open - 1) == LParen {
                        let group = self.bracket(Kind::List, open - 1);
                        self.fields(fields, group);
                        let close = self.toks.all[open - 1].close_index();
                        self.head(after_attrs, close + 1, end, Body::NextBrace);
                    }
                } else if let Some(open) = self.head(after_attrs, name + 1, end, Body::NextBrace) {
                    let group = self.braces(open);
                    self.fields(fields, group);
                    for e in &ast.expr_lists[invariants] {
                        let mut at = self.at(ast.exprs[*e].span.lo);
                        while self.kind(at) != KwInvariant {
                            at -= 1;
                        }
                        self.own(at, group);
                    }
                }
            }
            ItemKind::Enum { variants, .. } => {
                let Some(open) = self.head(after_attrs, name + 1, end, Body::NextBrace) else { return };
                let close = self.toks.all[open].close_index();
                let variants = &ast.variants[variants];
                let plain = variants.iter().all(|v| v.shape == VariantShape::Unit && v.attrs.is_empty());
                let kind = if plain && self.kind(close - 1) != Comma { Kind::Fill } else { Kind::Braces };
                let group = self.bracket(kind, open);
                self.keep_open(open);
                for v in variants {
                    let at = self.at(ast.attrs[v.attrs].first().map_or(v.name.span.lo, |a| a.span.lo));
                    self.own(at, group);
                    let first = self.at(v.name.span.lo);
                    let end = if v.shape == VariantShape::Unit { first + 1 } else { self.toks.all[first + 1].close_index() + 1 };
                    self.attributes(Kind::Attributes, v.attrs, end, false);
                    match v.shape {
                        VariantShape::Unit => {}
                        VariantShape::Tuple => {
                            let group = self.bracket(Kind::List, first + 1);
                            self.fields(v.fields, group);
                        }
                        VariantShape::Record => {
                            let group = self.braces(first + 1);
                            self.fields(v.fields, group);
                        }
                    }
                }
            }
            ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } | ItemKind::Foreign { items, .. } => {
                let Some(open) = self.head(after_attrs, name + 1, end, Body::NextBrace) else { return };
                if matches!(item.kind, ItemKind::Impl { .. }) {
                    self.impl_head(after_attrs, open);
                }
                let group = self.braces(open);
                for item in &ast.item_lists[items] {
                    self.starts(ast.items[*item].tokens.start as usize, group);
                }
            }
            ItemKind::Law { params, body } => {
                self.block(body, NONE);
                self.given[body.0 as usize] = HANDLED;
                let open = self.first_of(body);
                let group = self.plan.owner[open + 1];
                for p in &ast.params[params] {
                    let at = self.at(p.name.span.lo) - 1;
                    if self.kind(at) == Ident {
                        self.own(at, group);
                    }
                }
            }
            ItemKind::Const { value, .. } => self.assign(value),
            ItemKind::Use(tree) => self.import(&tree),
            ItemKind::Test { params, body, .. } if !params.is_empty() => {
                let open = name + 1;
                let group = self.bracket(Kind::List, open);
                for p in &ast.params[params] {
                    let at = self.element(p.name.span.lo);
                    self.own(at, group);
                }
                let close = self.toks.all[open].close_index();
                let body = self.first_of(body);
                self.head(after_attrs, close + 1, body, Body::AtEnd);
            }
            ItemKind::Test { .. } | ItemKind::TypeAlias { .. } | ItemKind::MacroCall { .. } | ItemKind::Error => {}
        }
    }
    fn is_machine_clause(&self, i: usize) -> bool {
        let t = self.toks.all[i];
        t.kind == Ident && [sym::PURE, sym::READS, sym::CHANGES, sym::STACK].contains(&t.sym()) && !matches!(self.kind(i - 1), Comma | KwIn | Arrow) && self.toks.all[i - 1].val != sym::CHANGES.0
    }
    fn machine(&mut self, params: usize, body: TokenRange) {
        let toks = self.toks.all;
        if self.kind(params + 1) == Arrow && self.kind(params + 2) == LParen {
            let open = params + 2;
            let group = self.bracket(Kind::List, open);
            let mut i = open + 1;
            while i < toks[open].close_index() {
                if self.kind(i) == Comma {
                    self.own(i + 1, group);
                }
                i = if self.kind(i).is_open() { toks[i].close_index() } else { i } + 1;
            }
        }
        let body = body.range();
        let group = self.braces(body.start);
        let mut i = body.start + 1;
        while i < body.end - 1 {
            if toks[i].nl {
                self.own(i, group);
                self.set(i, flag::HARD);
                if self.kind(i) == Ident && self.kind(i + 1) == Colon {
                    self.set(i, flag::LABEL);
                }
            }
            i = if self.kind(i).is_open() { toks[i].close_index() } else { i } + 1;
        }
    }
    fn impl_head(&mut self, start: usize, open: usize) {
        let end = (start..open).find(|i| self.plan.flags[*i] & flag::CLAUSE != 0).unwrap_or(open);
        let group = self.open(Kind::Fill, start, end);
        for i in start + 1..end {
            if self.roles[i - 1] == Role::ImplClose || self.kind(i) == KwFor {
                self.own(i, group);
            }
        }
    }
    fn fields(&mut self, fields: List<FieldDecl>, group: u32) {
        for f in &self.ast.fields[fields] {
            let mut at = self.at(self.ast.attrs[f.attrs].first().map_or(f.name.span.lo, |a| a.span.lo));
            while at > 0 && matches!(self.kind(at - 1), KwPub | KwGhost) {
                at -= 1;
            }
            self.own(at, group);
        }
    }
    fn import(&mut self, tree: &UseTree) {
        let ast = self.ast;
        let (true, Some(last)) = (tree.braced, ast.idents[tree.path].last()) else { return };
        let open = self.at(last.span.hi) + 1;
        if self.kind(open) != LBrace {
            return;
        }
        let close = self.toks.all[open].close_index();
        let kind = if self.kind(close - 1) == Comma { Kind::List } else { Kind::Fill };
        let group = self.bracket(kind, open);
        for child in &ast.uses[tree.children] {
            if let Some(first) = ast.idents[child.path].first() {
                let at = self.at(first.span.lo);
                self.own(at, group);
            }
            self.import(child);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s.kind {
            StmtKind::Let { init, .. } if init.is_some() => self.assign(init),
            StmtKind::Provide { value, .. } => self.assign(value),
            _ => {}
        }
    }
    fn assign(&mut self, value: ExprId) {
        if value.is_none() || self.ast.exprs[value].span.is_none() {
            return;
        }
        let mut start = self.first_of(value);
        if start > 1 && self.kind(start - 1) == KwMut && self.kind(start - 2) == Eq {
            start -= 1;
        }
        if start == 0 || !matches!(self.kind(start - 1), FatArrow | Eq) && !(PlusEq..=MinusSEq).contains(&self.kind(start - 1)) {
            return;
        }
        let end = self.end_of(value);
        let group = self.open(Kind::Assign, start - 1, end);
        self.plan.groups[group as usize].hugs = self.hangs(value);
        self.own(start, group);
    }
    fn hangs(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Comptime(e) | ExprKind::Move(e) | ExprKind::Place(e) | ExprKind::ToResult(e) | ExprKind::Return(e) | ExprKind::Become(e) | ExprKind::Fail(e) | ExprKind::Yield(e) if e.is_some() => self.hangs(e),
            ExprKind::Catch { .. } | ExprKind::Else { .. } | ExprKind::Repeat(..) => true,
            _ => self.huggable(e),
        }
    }
    fn huggable(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Closure { body, .. } => matches!(self.ast.exprs[body].kind, ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. }),
            ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } | ExprKind::Quote(_) | ExprKind::MacroCall { .. } => true,
            ExprKind::Struct { fields, base, .. } => !fields.is_empty() || base.is_some(),
            ExprKind::Array(l) | ExprKind::Tuple(l) => !l.is_empty(),
            ExprKind::Str(_) | ExprKind::Interp(_) => self.spans_lines(self.ast.exprs[e].span),
            ExprKind::Comptime(e) | ExprKind::Move(e) | ExprKind::Place(e) | ExprKind::ToResult(e) => self.huggable(e),
            _ => false,
        }
    }
    fn spans_lines(&self, s: Span) -> bool {
        let toks = self.toks.all;
        toks[toks.partition_point(|t| t.lo < s.lo)..].iter().take_while(|t| t.lo < s.hi).any(|t| self.is_tall(t))
    }
    fn is_tall(&self, t: &Token) -> bool {
        matches!(t.kind, Str | StrHead | StrMid | StrTail | ByteStr) && self.text[(t.lo - self.base) as usize..(t.hi - self.base) as usize].contains('\n')
    }
    fn ends_huggable(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Call { args, .. } | ExprKind::Method { args, .. } => self.ast.args[args].last().is_some_and(|a| self.huggable(a.value)),
            ExprKind::Propagate(e) => self.ends_huggable(e),
            _ => self.huggable(e),
        }
    }
    fn is_call(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Call { callee: of, args } | ExprKind::Method { recv: of, args, .. } => !args.is_empty() && !self.calls(of),
            ExprKind::Propagate(e) => self.is_call(e),
            _ => false,
        }
    }
    fn calls(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Call { .. } | ExprKind::Method { .. } => true,
            ExprKind::Propagate(of) | ExprKind::Field(of, _) | ExprKind::Index(of, _) => self.calls(of),
            _ => false,
        }
    }

    fn start_of_field(&mut self, f: &FieldInit) -> usize {
        let name = self.at(f.name.span.lo);
        if self.kind(name - 1) == KwMove { name - 1 } else { name }
    }

    fn expr(&mut self, i: usize) {
        let ast = self.ast;
        let e = ast.exprs.raw[i];
        let given = self.given[i];
        let id = ExprId(i as u32);
        match e.kind {
            ExprKind::Block { .. } if given != HANDLED => self.block(id, given),
            ExprKind::Call { args, .. } => self.arguments(args),
            ExprKind::Method { args, .. } => {
                self.arguments(args);
                if given != HANDLED {
                    self.chain(id);
                }
            }
            ExprKind::Struct { fields, base, .. } => {
                let first = ast.field_inits[fields].first().map(|f| self.start_of_field(f));
                let rest = base.is_some().then(|| self.first_of(base) - 1);
                let Some(at) = first.into_iter().chain(rest).min() else { return };
                let group = self.braces(at - 1);
                for f in &ast.field_inits[fields] {
                    let at = self.start_of_field(f);
                    self.own(at, group);
                }
                if base.is_some() {
                    let at = self.first_of(base) - 1;
                    self.own(at, group);
                }
            }
            ExprKind::Array(list) => self.array(self.ast.expr_lists[list].len(), list, e.span.lo),
            ExprKind::Tuple(list) if !list.is_empty() => {
                let open = self.at(e.span.lo);
                let close = self.toks.all[open].close_index();
                if list.len() == 1 && self.kind(close - 1) == Comma {
                    return;
                }
                let group = self.bracket(Kind::List, open);
                self.expr_list(list, group);
            }
            ExprKind::Binary(_, lhs, rhs) => self.binary(id, given, lhs, rhs),
            ExprKind::Assign { value, .. } => self.assign(value),
            ExprKind::If { cond, then, els } => {
                let start = self.at(e.span.lo);
                let group = if given == NONE {
                    let end = self.at(e.span.hi);
                    self.open(Kind::Branches, start, end)
                } else {
                    given
                };
                let head = self.open(Kind::Head, start, start + 1);
                let open = self.end_of(cond);
                self.body(open, head);
                self.given[then.0 as usize] = group;
                if els.is_some() {
                    self.given[els.0 as usize] = group;
                }
            }
            ExprKind::Match { scrut, arms, .. } => {
                let start = self.at(e.span.lo);
                let head = self.open(Kind::Head, start, start + 1);
                let open = self.end_of(scrut);
                self.body(open, head);
                self.arms(arms, open);
            }
            ExprKind::Catch { value, arms } => {
                let open = self.end_of(value) + 1;
                if self.kind(open) == LBrace {
                    self.arms(arms, open);
                }
            }
            ExprKind::Loop { specs, body, .. } | ExprKind::While { specs, body, .. } | ExprKind::For { specs, body, .. } => {
                let start = self.at(e.span.lo);
                let head = self.open(Kind::Head, start, start + 1);
                let open = self.first_of(body);
                self.body(open, head);
                for s in &ast.loop_specs[specs] {
                    let (LoopSpec::Invariant(p) | LoopSpec::Decreases(p)) = *s;
                    let at = self.first_of(p) - 1;
                    self.own(at, head);
                    self.set(at, flag::CLAUSE | flag::HARD);
                }
                if !specs.is_empty() {
                    self.after_clauses(open);
                }
            }
            ExprKind::Quote(range) => {
                let range = range.range();
                for i in range.start..=range.end {
                    self.set(i, flag::QUOTED);
                }
            }
            _ => {}
        }
    }
    fn arms(&mut self, arms: List<Arm>, open: usize) {
        let group = self.braces(open);
        for a in &self.ast.arms[arms] {
            let at = self.at(self.ast.pats[a.pat].span.lo);
            let parens = self.toks.all[..at].iter().rev().take_while(|t| t.kind == LParen).count();
            self.own(at - parens, group);
        }
    }
    fn arguments(&mut self, args: List<Arg>) {
        let args = &self.ast.args[args];
        let trailing = |a: &Arg| matches!(self.ast.exprs[a.value].kind, ExprKind::Closure { trailing: true, .. });
        let args = if args.last().is_some_and(trailing) { &args[..args.len() - 1] } else { args };
        let [first, .., last] = args else {
            let [only] = args else { return };
            return self.arguments_within(args, only, only);
        };
        self.arguments_within(args, first, last)
    }
    fn arguments_within(&mut self, args: &[Arg], first: &Arg, last: &Arg) {
        let open = self.element(self.ast.exprs[first.value].span.lo) - 1;
        if self.kind(open) != LParen {
            return;
        }
        let group = self.bracket(Kind::List, open);
        let mut at = open + 1;
        for a in args {
            at = self.element(self.ast.exprs[a.value].span.lo);
            self.own(at, group);
        }
        let text = args.len() == 1 && matches!(self.ast.exprs[last.value].kind, ExprKind::Str(_) | ExprKind::Interp(_));
        let hugs = text || self.huggable(last.value) || args.len() == 1 && self.is_call(last.value);
        let g = &mut self.plan.groups[group as usize];
        g.last = if text { NEVER } else { at as u32 };
        g.hugs = hugs;
        g.moves = matches!(self.ast.exprs[last.value].kind, ExprKind::If { .. });
    }
    fn array(&mut self, n: usize, list: List<ExprId>, lo: u32) {
        if n == 0 {
            return;
        }
        let ast = self.ast;
        let open = self.at(lo);
        let close = self.toks.all[open].close_index();
        let elements = &ast.expr_lists[list];
        let number = |e: ExprId| matches!(ast.exprs[e].kind, ExprKind::Int { .. } | ExprKind::Float { .. } | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Byte(_));
        let numbers = elements.iter().all(|e| number(*e) || matches!(ast.exprs[*e].kind, ExprKind::Unary(UnOp::Neg, e) if number(e)));
        let filled = numbers || self.kind(close - 1) != Comma && n > 1 && elements.iter().all(|e| {
            let is_atom = || matches!(ast.exprs[*e].kind, ExprKind::Path(_) | ExprKind::Field(..) | ExprKind::Str(_) | ExprKind::Unary(..));
            number(*e) || is_atom() && self.letters(*e) <= LONGEST_FILLED
        });
        let group = self.bracket(if filled { Kind::Fill } else { Kind::List }, open);
        self.expr_list(list, group);
        if n == 1 {
            let hugs = self.huggable(elements[0]) || self.is_call(elements[0]);
            let g = &mut self.plan.groups[group as usize];
            g.last = open as u32 + 1;
            g.hugs = hugs;
        }
        if filled {
            self.rows(elements);
        }
    }
    fn rows(&mut self, elements: &[ExprId]) {
        let mut row = 0;
        let mut length = None;
        for (k, e) in elements.iter().enumerate().skip(1) {
            let at = self.first_of(*e);
            if self.toks.all[at].nl {
                if length.is_some_and(|l| l != k - row) || k - row < 2 {
                    return;
                }
                length = Some(k - row);
                row = k;
            }
        }
        let Some(length) = length else { return };
        if elements.len() - row > length {
            return;
        }
        let owner = self.first_of(elements[0]);
        let group = self.plan.owner[owner];
        self.plan.groups[group as usize].hugs = true;
        for k in (length..elements.len()).step_by(length) {
            let at = self.first_of(elements[k]);
            self.set(at, flag::ROW);
        }
    }
    fn binary(&mut self, id: ExprId, given: u32, lhs: ExprId, rhs: ExprId) {
        let at = self.first_of(rhs);
        let level = binding_strength(self.kind(at - 1));
        let group = if given == NONE || given == HANDLED {
            let (start, end) = (self.first_of(id), self.end_of(id));
            self.open(Kind::Binary, start, end)
        } else {
            given
        };
        self.own(at, group);
        let hugs = self.ends_huggable(rhs);
        let g = &mut self.plan.groups[group as usize];
        if at as u32 > g.last {
            g.last = at as u32;
            g.hugs = hugs;
        }
        if g.first == 0 || g.first > at as u32 {
            g.first = at as u32;
        }
        for side in [lhs, rhs] {
            if let ExprKind::Binary(_, _, inner) = self.ast.exprs[side].kind {
                let op = self.first_of(inner) - 1;
                if binding_strength(self.kind(op)) == level {
                    self.given[side.0 as usize] = group;
                }
            }
        }
    }
    fn chain(&mut self, top: ExprId) {
        let ast = self.ast;
        let mut links = std::mem::take(&mut self.links);
        links.clear();
        let mut calls = 0;
        let mut after_last_call = 0;
        let mut e = top;
        let last_args = match ast.exprs[top].kind {
            ExprKind::Method { args, .. } => ast.args[args].last().copied(),
            _ => None,
        };
        loop {
            match ast.exprs[e].kind {
                ExprKind::Method { recv, name, .. } => {
                    links.push(self.at(name.span.lo) - 1);
                    after_last_call = links.len();
                    calls += 1;
                    self.given[e.0 as usize] = HANDLED;
                    e = recv;
                }
                ExprKind::Field(of, name) => {
                    links.push(self.at(name.span.lo) - 1);
                    e = of;
                }
                ExprKind::Index(of, _) | ExprKind::Propagate(of) => e = of,
                ExprKind::Call { callee, args } => {
                    calls += !args.is_empty() as usize;
                    after_last_call = links.len();
                    e = callee;
                }
                _ => break,
            }
        }
        links.truncate(after_last_call);
        links.reverse();
        if calls >= 2 && !links.is_empty() {
            let (start, end) = (self.first_of(top), self.end_of(top));
            let root: u32 = self.toks.all[start..links[0]].iter().map(|t| t.hi - t.lo).sum();
            let is_type = ast.tokens[start].kind == Ident && ast.tokens[start].sym().as_str().starts_with(|c: char| c.is_ascii_uppercase());
            let glued = root as usize <= SHORTEST_BROKEN || is_type && links[0] == start + 1;
            let own = &links[glued as usize..];
            if !own.is_empty() {
                let group = self.open(Kind::Chain, start, end);
                own.iter().for_each(|dot| self.plan.owner[*dot] = group);
                let hugs = last_args.is_some_and(|a| self.huggable(a.value));
                let g = &mut self.plan.groups[group as usize];
                g.first = own[0] as u32;
                g.last = own[own.len() - 1] as u32;
                g.hugs = hugs;
            }
        }
        self.links = links;
    }

    fn pattern(&mut self, p: &Pat) {
        let ast = self.ast;
        match p.kind {
            PatKind::Or(list) => {
                let (start, end) = (self.at(p.span.lo), self.at(p.span.hi));
                let group = self.open(Kind::Fill, start, end);
                for p in &ast.pat_lists[list][1..] {
                    let mut at = self.at(ast.pats[*p].span.lo);
                    while self.kind(at - 1) != Pipe {
                        at -= 1;
                    }
                    self.own(at, group);
                }
            }
            PatKind::Record { path, fields, rest } => {
                let open = self.at(path.span.hi);
                if self.kind(open) != LBrace || fields.is_empty() && !rest {
                    return;
                }
                let group = self.bracket(Kind::List, open);
                for f in &ast.field_pats[fields] {
                    let at = self.element_in_braces(f.name.span.lo);
                    self.own(at, group);
                }
                let close = self.toks.all[open].close_index();
                let last = close - 1 - (self.kind(close - 1) == Comma) as usize;
                if rest && self.kind(last) == DotDot {
                    self.own(last, group);
                }
            }
            _ => {}
        }
    }
    fn element_in_braces(&mut self, lo: u32) -> usize {
        let at = self.at(lo);
        if at > 0 && matches!(self.kind(at - 1), KwMut | KwMove) { at - 1 } else { at }
    }

    fn breaks(&mut self, raw: &[Region], bodies: &[MacroBody]) {
        let (text, base) = (self.text, self.base);
        for r in raw {
            self.set(r.start, flag::RAW | flag::HARD);
            if self.plan.owner[r.start] == NONE {
                self.starts(r.start, ROOT);
            }
        }
        let toks = self.toks.all;
        let mut found = vec![];
        let mut end = base;
        let is_kept = |i: usize| raw[..raw.partition_point(|r| r.start <= i)].last().is_some_and(|r| i < r.end);
        for (i, t) in toks.iter().enumerate() {
            let hi = if t.kind == Eof { base + text.len() as u32 } else { t.lo };
            let mut flags = self.plan.flags[i];
            if hi > end {
                let gap = &text[(end - base) as usize..(hi - base) as usize];
                if gap != " " {
                    let mut newlines = 0;
                    let mut commented = false;
                    for b in gap.bytes() {
                        newlines += (b == b'\n') as u32;
                        commented |= b == b'/';
                    }
                    if commented {
                        newlines = comments(gap, &mut found) as u32;
                        flags |= flag::COMMENT;
                        if found.iter().any(|c| c.ends_line()) {
                            flags |= flag::HARD;
                        }
                    }
                    if newlines > 1 {
                        flags |= flag::BLANK;
                    }
                }
            }
            end = t.hi;
            if i > 0 && t.kind != Eof && spaced(toks, &self.roles, i) {
                flags |= flag::SPACE;
            }
            if flags & flag::QUOTED != 0 && t.nl {
                flags |= flag::HARD;
            }
            let owner = self.plan.owner[i];
            if owner != NONE && !t.kind.is_close() && i > 0 {
                let kind = self.plan.groups[owner as usize].kind;
                let in_braces = matches!(kind, Kind::Braces | Kind::List | Kind::Fill) && toks[self.plan.groups[owner as usize].start as usize].kind == LBrace;
                if (in_braces || matches!(kind, Kind::Branches | Kind::Root)) && (kind == Kind::Root || prefer_newline(toks[i - 1].kind)) {
                    flags |= flag::HARD;
                }
            }
            if t.kind == Bang && self.roles[i] == Role::Plain && toks.get(i + 1).is_some_and(|n| n.kind == LBrace) && !is_kept(i) && !bodies.iter().any(|b| b.open == i + 1) {
                self.plan.flags[i + 1] |= flag::MACRO;
            }
            if self.is_tall(t) {
                flags |= flag::TALL;
            }
            self.plan.flags[i] = flags;
        }
    }
}
