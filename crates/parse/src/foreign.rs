use super::ty::is_type_name;
use super::*;

const REFERENCE: &str = "E0022";
const PATH: &str = "E0023";
const DECLARATION: &str = "E0024";
const SIGNATURE: &str = "E0025";
const WORD: &str = "E0026";
const MACRO: &str = "E0027";
const CONTROL: &str = "E0028";
const QUOTE: &str = "E0029";

enum Change {
    Nothing,
    Delete,
    Write(&'static str),
}

struct Foreign {
    words: &'static [&'static str],
    message: &'static str,
    change: Change,
}

const MOST_BRACKETS: usize = 4;
const BEFORE_VALUES: &[Foreign] = &[
    Foreign { words: &["not"], message: "`not` is written `!`", change: Change::Write("!") },
    Foreign { words: &["new"], message: "there is no `new`: write `Point { x: 1 }` to build a struct, `Point(1)` to call its function `new`", change: Change::Delete },
    Foreign { words: &["await"], message: "there is no `await`: a call that waits looks like any other call", change: Change::Delete },
    Foreign { words: &["throw", "raise"], message: "an error is reported with `fail`", change: Change::Write("fail") },
    Foreign { words: &["go", "spawn"], message: "a task is started with `Io.spawn(move || { .. })`", change: Change::Nothing },
    Foreign { words: &["typeof", "instanceof", "sizeof"], message: "types are only known to the compiler: there is nothing to ask while the program runs", change: Change::Nothing },
    Foreign { words: &["del", "delete", "free"], message: "nothing is deleted by hand: memory is given back when the `Alloc` region it came from ends", change: Change::Nothing },
    Foreign { words: &["switch", "when", "select"], message: "a choice between patterns is written `match value { pattern => result }`", change: Change::Write("match") },
    Foreign { words: &["with", "using"], message: "there is no `with`: write `defer` and the clean-up after opening something, or `provide` to lend a service to the rest of the block", change: Change::Nothing },
    Foreign { words: &["lambda"], message: "a closure is written `|x| x * 2`", change: Change::Nothing },
    Foreign { words: &["print", "println", "echo", "puts", "printf"], message: "text is printed with `Out.println(..)`, in a function that `needs Out`", change: Change::Nothing },
    Foreign { words: &["import", "from", "include", "require"], message: "a module is brought in with `use name`, outside of functions", change: Change::Nothing },
    Foreign { words: &["until"], message: "there is no `until`: write `while` with the opposite condition", change: Change::Nothing },
    Foreign { words: &["unless"], message: "there is no `unless`: write `if` with the opposite condition", change: Change::Nothing },
    Foreign { words: &["foreach"], message: "a loop over a collection is written `for x in xs { .. }`", change: Change::Write("for") },
    Foreign { words: &["func", "function", "def", "fun"], message: "a function starts with `fn`", change: Change::Write("fn") },
    Foreign { words: &["val", "auto", "final", "local", "global", "nonlocal", "dim", "my", "static", "int", "float", "double", "string", "bool", "char"], message: "a name is introduced with `let`, or with `var` if its value changes", change: Change::Write("let") },
    Foreign { words: &["async"], message: "there is no `async`: any function may wait if it `needs Io`", change: Change::Delete },
    Foreign { words: &["chan"], message: "a channel has the type `Channel<T>` and is made with `Channel.new(..)`", change: Change::Nothing },
    Foreign { words: &["goto"], message: "there is no `goto`: use a loop with a label, `break 'name` or `continue 'name`", change: Change::Nothing },
];

enum After {
    Item,
    Skip,
}

struct ForeignItem {
    words: &'static [&'static str],
    message: &'static str,
    change: Change,
    after: After,
}

const ITEMS: &[ForeignItem] = &[
    ForeignItem { words: &["func", "function", "fun", "fnc", "proc", "sub"], message: "a function starts with `fn`", change: Change::Write("fn"), after: After::Item },
    ForeignItem { words: &["def"], message: "a function starts with `fn` and has its body in `{ }`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["class", "object", "record", "data"], message: "there are no classes: the data goes in a `struct`, the methods in an `impl` block for it", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["interface", "protocol"], message: "behaviour shared by types is a `trait`; something a function needs from its surroundings is a `service`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["import", "from", "include", "require", "using", "open"], message: "a module is brought in with `use`, as in `use net.http`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["mod", "module", "package", "namespace"], message: "a file is a module and is named after the file: there is nothing to declare", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["export", "public"], message: "what other modules may use is marked `pub`", change: Change::Write("pub"), after: After::Item },
    ForeignItem { words: &["private", "protected", "internal"], message: "everything is private to its module unless it is marked `pub`", change: Change::Delete, after: After::Item },
    ForeignItem { words: &["static", "final", "let", "var", "val", "global"], message: "there are no global variables: write `const NAME: Type = ..` for a fixed value, and pass anything that changes to the functions that use it", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["async"], message: "there is no `async`: any function may wait if it `needs Io`", change: Change::Delete, after: After::Item },
    ForeignItem { words: &["unsafe", "virtual", "abstract", "override"], message: "there is no such marker for a function", change: Change::Delete, after: After::Item },
    ForeignItem { words: &["extern"], message: "what a library of C has is declared in `foreign \"NAME\" { .. }` with the name of the library, a function that C calls is a `foreign fn`: `dream guide foreign`", change: Change::Write("foreign"), after: After::Skip },
    ForeignItem { words: &["inline"], message: "a function is marked with `@inline`", change: Change::Write("@inline"), after: After::Item },
    ForeignItem { words: &["typedef", "alias"], message: "another name for a type is written `type Name = ..`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["union", "variant"], message: "a value that is one of several things is an `enum`; a union of C is a `foreign union`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["macro_rules"], message: "a macro is a function over tokens: `macro name(input: Tokens) -> Code { .. }`", change: Change::Nothing, after: After::Skip },
    ForeignItem { words: &["extension", "extend"], message: "methods are added to a type with `impl Type { .. }`", change: Change::Nothing, after: After::Skip },
];

const MACROS: &[(&[&str], &str)] = &[
    (&["println", "print"], "text is printed with `Out.println(\"..\")`, in a function that `needs Out`"),
    (&["eprintln", "eprint", "dbg"], "messages for the terminal are printed with `Err.println(\"..\")`, in a function that `needs Err`"),
    (&["format", "write", "writeln"], "a string with values in it is written `\"hello {name}\"`"),
    (&["vec"], "a list is written `[1, 2, 3]`, with the type `Vec<T>` where it is needed"),
    (&["panic", "todo", "unimplemented", "unreachable"], "a program is stopped with `panic(\"..\")`"),
    (&["assert", "debug_assert"], "a check at run time is written `if !ok { panic(\"..\") }`, in a test `expect ok`; `assert ok` is proven when compiling"),
    (&["assert_eq", "assert_ne", "debug_assert_eq"], "a test checks with `expect a == b`; other code with `if a != b { panic(\"..\") }`"),
    (&["asm", "llvm_asm", "global_asm"], "assembly is a function of its own, in a module marked `@trusted`: `asm x64 fn name(a: u64) -> u64 { .. }`; `dream guide assembly`"),
    (&["matches"], "whether a value matches a pattern is written `value is pattern`"),
];

fn is_text_prefix(word: &str) -> bool {
    matches!(word, "f" | "F" | "u" | "rf" | "fr" | "s" | "L" | "c")
}

fn begins_operand(t: Token) -> bool {
    !t.nl && matches!(t.kind, Ident | Int | Float | Str | StrHead | ByteStr | Char | Byte | LParen | LBracket | Minus | Bang | Pipe | Star | Amp | KwTrue | KwFalse | KwIf | KwMatch | KwMove | KwFn | KwTry)
}

fn touches(t: Token) -> bool {
    !t.ws && !t.nl
}

fn owned(word: Token) -> &'static str {
    if word.kind == Ident { word.sym().as_str() } else if word.kind.is_keyword() { word.kind.text() } else { "" }
}

#[cold]
fn change(d: Diag, words: Span, next: Token, c: &Change) -> Diag {
    match c {
        Change::Nothing => d,
        Change::Delete => d.replace(Span::new(words.lo, next.lo), ""),
        Change::Write("!") => d.replace(Span::new(words.lo, next.lo), "!"),
        Change::Write(w) => d.replace(words, *w),
    }
}

impl Parser<'_> {
    fn before(&self, n: usize) -> Token {
        if self.i >= n { self.token_at(self.i - n) } else { self.eof }
    }
    fn has_no_new(&self, ty: Symbol) -> bool {
        let next = |i: usize, name: Symbol| self.toks.get(i + 1).is_some_and(|t| t.kind == Ident && t.sym() == name);
        let is_here = (0..self.toks.len()).any(|i| matches!(self.toks[i].kind, KwStruct | KwEnum) && next(i, ty));
        is_here && !(0..self.toks.len()).any(|i| self.toks[i].kind == KwFn && next(i, Symbol::intern("new")))
    }
    fn line_start(&self, i: usize) -> usize {
        let from = i.min(self.toks.len() - 1);
        let (known, start) = self.last_line.get();
        let stop = if known <= from { known } else { 0 };
        let line = self.toks[stop + 1..from + 1].iter().rposition(|t| t.nl).map_or(if stop == 0 { 0 } else { start }, |k| stop + 1 + k);
        self.last_line.set((from, line));
        line
    }
    fn enclosing_brace(&self, i: usize) -> usize {
        self.toks[..i].iter().rposition(|t| t.kind == LBrace && t.close_index() > i).unwrap_or(0)
    }
    fn mention_once(&mut self, scope: usize, d: Diag) {
        self.mention_habit(scope, d.msg.clone(), d);
    }
    fn mention_habit(&mut self, scope: usize, habit: String, d: Diag) {
        if self.mentioned.insert((scope, habit)) {
            self.last_error = Some(d.span.lo);
            self.diags.push(d);
        }
    }
    fn line_of_mention(&self) -> usize {
        self.line_start(self.i.min(self.end.saturating_sub(1)))
    }
    pub(crate) fn mention(&mut self, d: Diag) {
        self.mention_once(self.line_of_mention(), d);
    }
    fn written(&self, from: usize, to: usize) -> String {
        self.written_up_to(from, to, usize::MAX)
    }
    fn written_up_to(&self, from: usize, to: usize, most: usize) -> String {
        let mut out = String::new();
        for i in from..to.min(self.end) {
            if out.len() > most {
                break;
            }
            let t = self.toks[i];
            if i > from && (t.ws || t.nl) {
                out.push(' ');
            }
            let text = if t.kind.is_open() { "" } else { t.sym().as_str() };
            let quoted = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");
            match t.kind {
                Ident | Int | Float | Unknown => out.push_str(text),
                Str => out += &format!("\"{}\"", quoted(text)),
                StrHead => out += &format!("\"{}{{", quoted(text)),
                StrMid => out += &format!("}}{}{{", quoted(text)),
                StrTail => out += &format!("}}{}\"", quoted(text)),
                FmtSpec => out += &format!(":{text}"),
                ByteStr => out += &format!("b\"{}\"", quoted(text)),
                Char => out += &format!("'{text}'"),
                Byte => out += &format!("b'{text}'"),
                Label => out += &format!("'{text}"),
                k => out.push_str(k.text()),
            }
        }
        out
    }
    fn short(&self, from: usize, to: usize, otherwise: &str) -> String {
        let text = self.written_up_to(from, to, 40);
        if text.is_empty() || text.len() > 40 { otherwise.into() } else { text }
    }
    fn expression_start(&self, end: usize) -> usize {
        let first = self.line_start(end.saturating_sub(1));
        let mut depth = 0;
        let mut i = end;
        while i > first {
            let k = self.toks[i - 1].kind;
            if k.is_close() {
                depth += 1;
            } else if k.is_open() && depth > 0 {
                depth -= 1;
            } else if depth == 0 && (k.is_open() || k == Ident && matches!(self.toks[i - 1].sym().as_str(), "and" | "or") || matches!(k, AmpAmp | PipePipe | Eq | Comma | Semi | FatArrow | StrHead | StrMid | KwReturn | KwIf | KwWhile | KwLet | KwVar | KwAssert | KwFail | KwBreak | KwYield | Colon)) {
                break;
            }
            i -= 1;
        }
        i
    }
    fn dummy(&mut self, s: Span) -> ExprId {
        self.mk(ExprKind::Tuple(List::EMPTY), s)
    }
    fn skip_to_body(&mut self) {
        while !matches!(self.peek(), LBrace | Eof | RBrace) {
            let next = if self.cur.kind.is_open() { self.cur.close_index().saturating_add(1) } else { self.i + 1 };
            self.seek(next);
        }
    }

    #[cold]
    pub(crate) fn pointer_on_a_line_of_its_own(&mut self, product: ExprId) -> R<()> {
        let ExprKind::Binary(_, before, _) = self.ast.exprs[product].kind else { return Ok(()) };
        let from = self.ast.exprs[before].span.hi;
        let Some(star) = (0..self.i).rev().take_while(|&i| self.toks[i].span().lo >= from).filter(|&i| self.toks[i].kind == Star).last() else { return Ok(()) };
        if !self.toks[star].nl || !touches(self.token_at(star + 1)) {
            return Ok(());
        }
        let x = self.short(star + 1, self.i, "x");
        self.mention(Diag::error(REFERENCE, self.toks[star].span(), format!("there are no pointers to follow: `{x}` is the value itself")).replace(self.toks[star].span(), ""));
        Err(())
    }
    #[cold]
    pub(crate) fn foreign_operand(&mut self) -> R<ExprId> {
        let t = self.cur;
        let s = t.span();
        match t.kind {
            Amp | AmpAmp => self.reference(),
            Star if begins_operand(self.nth(1)) => {
                self.bump();
                let at = self.i;
                let e = self.unary()?;
                let x = self.short(at, self.i, "x");
                self.mention(Diag::error(REFERENCE, s, format!("there are no pointers to follow: `{x}` is the value itself")).replace(s, ""));
                Ok(e)
            }
            KwLet | KwVar if self.cx.head => self.let_condition(),
            KwFn if matches!(self.nth(1).kind, LParen) => {
                self.bump();
                let inside = self.short(self.i + 1, self.cur.close_index(), "");
                self.seek(self.cur.close_index() + 1);
                if self.eat(Arrow) {
                    self.ty()?;
                }
                self.mention(Diag::error(WORD, s, format!("a function without a name is a closure: `|{inside}| {{ .. }}`")));
                self.block()
            }
            Label => self.single_quotes(),
            Unknown if matches!(t.sym().as_str(), "`" | "'") => self.single_quotes(),
            Plus if begins_operand(self.nth(1)) => {
                self.bump();
                self.mention(Diag::error(WORD, s, "a number needs no `+` in front of it").replace(s, ""));
                self.unary()
            }
            Dot if touches(self.nth(1)) && self.nth(1).kind == Int => {
                self.mention(Diag::error("E0014", s.to(self.nth(1).span()), "a number starts with a digit").insert_before(s, "0"));
                self.seek(self.i + 2);
                Ok(self.dummy(s))
            }
            Dot if touches(self.nth(1)) && self.nth(1).kind == Ident => {
                self.mention(Diag::error(PATH, s, format!("a variant is written without a dot in front: `{}`", self.nth(1).sym())).replace(s, ""));
                self.bump();
                self.postfix()
            }
            Hash => {
                self.hash();
                Err(())
            }
            _ => self.unexpected("an expression"),
        }
    }

    fn reference(&mut self) -> R<ExprId> {
        let named = self.i > 0 && self.toks[self.i - 1].kind == Eq;
        let s = self.bump().span();
        if self.at(Label) {
            self.bump();
        }
        let exclusive = self.at(KwMut).then(|| self.bump().span());
        let at = self.i;
        let e = self.unary()?;
        let x = self.short(at, self.i, "x");
        let value = self.toks[at].span();
        let d = match exclusive {
            Some(m) => Diag::error(REFERENCE, s.to(m), format!("there is no `&mut`: write `mut {x}` to {}", if named { "give the place a name" } else { "let the call change it" })).replace(Span::new(s.lo, m.lo), ""),
            None => Diag::error(REFERENCE, s, format!("there is no `&`: a plain argument is only borrowed, so write `{x}`")).replace(Span::new(s.lo, value.lo), ""),
        };
        self.mention(d);
        Ok(e)
    }
    #[cold]
    pub(crate) fn reference_pattern(&mut self) -> R<PatId> {
        let s = self.bump().span();
        self.eat(KwMut);
        self.mention(Diag::error(REFERENCE, s, "there is no `&`: a pattern looks at the borrowed value directly").replace(s, ""));
        self.pattern_single()
    }
    #[cold]
    pub(crate) fn reference_parameter(&mut self) {
        let s = self.bump().span();
        if self.at(Label) {
            self.bump();
        }
        let name = if self.at(KwMut) { self.nth(1) } else { self.cur };
        let x = if name.kind == Ident { name.sym().as_str() } else { "x" };
        let deleted = Span::new(s.lo, self.cur.lo);
        let d = if self.at(KwMut) {
            Diag::error(REFERENCE, s.to(self.span()), format!("there is no `&mut`: a parameter that may be changed is written `mut {x}`"))
        } else {
            Diag::error(REFERENCE, s, format!("there is no `&`: a plain parameter is only borrowed, so write `{x}`"))
        };
        self.mention(d.replace(deleted, ""));
    }
    #[cold]
    pub(crate) fn misplaced_mut(&mut self, name: Name, mode: Mode) {
        let s = self.bump().span();
        let d = Diag::error(REFERENCE, s, format!("`mut` stands before the name of the parameter: `mut {}: ..`", name.sym)).replace(Span::new(s.lo, self.cur.lo), "");
        self.mention(if mode == Mode::Read { d.insert_before(name.span, "mut ") } else { d });
    }
    #[cold]
    pub(crate) fn clause_of_a_loop(&mut self) -> R<()> {
        let ends = self.at(KwDecreases);
        let at = self.bump().span();
        let stated = self.in_head(|p| p.expr())?;
        let whole = Span::new(at.lo, self.ast.exprs[stated].span.hi);
        let d = if ends {
            Diag::error("E0010", whole, "`decreases` belongs to a loop, not to a function").note("that a `ghost fn` ends is seen where it calls itself: a number, a list or a part of a value is smaller there")
        } else {
            Diag::error("E0010", whole, "`invariant` belongs to a loop or a struct, not to a function").note("what holds before a call is a `requires`, what holds after it an `ensures`")
        };
        self.mention(d);
        Ok(())
    }
    #[cold]
    pub(crate) fn reference_type(&mut self, parameter: Option<(Name, Mode)>) -> R<TyId> {
        let star = self.at(Star);
        let s = self.bump().span();
        if self.at(Label) {
            self.bump();
        }
        let exclusive = self.at(KwMut) || self.at(KwConst);
        let is_mut = self.at(KwMut);
        let end = if exclusive { self.bump().span() } else { s };
        let first = self.cur;
        let at = self.i;
        let ty = self.ty()?;
        let t = self.short(at, self.i, "T");
        let whole = Span::new(s.lo, first.lo);
        let is_view = first.kind == LBracket || first.kind == Ident && matches!(first.sym().as_str(), "str" | "view");
        let d = match parameter {
            _ if star && parameter.is_none() => {
                Diag::error(REFERENCE, s.to(end), "there are no pointer types").note(format!("to link values together keep them in a `Vec` and store the index, or write `Vec<{t}>` for a part that is owned"))
            }
            Some((name, mode)) if is_mut => {
                let d = Diag::error(REFERENCE, s.to(end), format!("there is no `&mut`: a parameter that may be changed is written `mut {}: {t}`", name.sym)).replace(whole, "");
                if mode == Mode::Read { d.insert_before(name.span, "mut ") } else { d }
            }
            Some((name, _)) => Diag::error(REFERENCE, s.to(end), format!("there is no `{}`: a plain parameter is only borrowed, so write `{}: {t}`", if star { "*" } else { "&" }, name.sym)).replace(whole, ""),
            None if is_view => Diag::error(REFERENCE, s.to(end), format!("there is no `&`: `{t}` already is a view of something stored elsewhere")).replace(whole, ""),
            None => Diag::error(REFERENCE, s.to(end), format!("there is no `&`: write `view {t}` for a value borrowed from somewhere else, or `{t}` for an owned one")).replace(whole, "view "),
        };
        self.mention(d);
        Ok(ty)
    }
    #[cold]
    pub(crate) fn lifetime(&mut self) {
        let from = self.cur;
        while self.at(Label) {
            self.bump();
            if self.eat(Colon) {
                while self.at(Label) || self.at(Plus) {
                    self.bump();
                }
            }
            if !self.eat(Comma) {
                break;
            }
        }
        let all = self.at_gt() && self.before(1).kind != Comma && self.toks[..self.i].iter().rev().find(|t| t.lo < from.lo).is_some_and(|t| t.kind == Lt);
        let span = Span::new(from.lo, self.prev.hi);
        let d = Diag::error(REFERENCE, span, "there are no lifetimes to write: the compiler follows on its own what a view points into");
        let d = if all { d.replace(Span::new(from.lo - 1, self.cur.lo + 1), "") } else { d.replace(Span::new(from.lo, self.cur.lo), "") };
        self.mention(d);
    }

    pub(crate) fn at_colons(&self) -> bool {
        self.cur.kind == Colon && self.nth(1).kind == Colon && touches(self.nth(1))
    }
    #[cold]
    pub(crate) fn colons(&mut self) {
        let before = self.before(1);
        let s = self.bump().span().to(self.span());
        self.bump();
        let turbofish = self.at(Lt);
        let next = if self.at(LBrace) { "{ .. }".into() } else if self.at(Ident) { self.cur.sym().to_string() } else { "name".into() };
        let word = owned(before);
        let d = match word {
            _ if turbofish => Diag::error(PATH, s, "type arguments follow the name directly").replace(s, ""),
            "crate" | "super" | "self" => Diag::error(PATH, before.span().to(s), format!("there is no `{word}`: modules are named by their path from the folder of the main file")).replace(before.span().to(s), ""),
            _ => Diag::error(PATH, s, format!("the parts of a path are joined with a dot: `{}.{next}`", if word.is_empty() { "module" } else { word })).replace(s, "."),
        };
        self.mention(d);
    }

    fn let_condition(&mut self) -> R<ExprId> {
        let s = self.bump().span();
        let from = self.i;
        self.pattern()?;
        let to = self.i;
        self.expect(Eq)?;
        let at = self.i;
        let e = self.prec(4)?;
        let (value, pattern) = (self.short(at, self.i, "value"), self.short(from, to, "pattern"));
        self.mention(Diag::error(CONTROL, s, format!("whether a value matches is written `{value} is {pattern}`")).replace(Span::new(s.lo, self.prev.hi), format!("{} is {}", self.written(at, self.i), self.written(from, to))));
        Ok(e)
    }

    fn single_quotes(&mut self) -> R<ExprId> {
        let t = self.cur;
        let quote = if t.kind == Label { "'" } else { t.sym().as_str() };
        let open = Span::new(t.lo, t.lo + 1);
        let close = (self.i + 1..self.end).take_while(|j| !self.toks[*j].nl).find(|j| self.toks[*j].kind == Unknown && self.toks[*j].sym().as_str() == quote);
        let mut d = Diag::error(QUOTE, open, if quote == "'" { "text is written in double quotes; single quotes are for one character, like `'x'`" } else { "text is written in double quotes, with values in it as `\"hello {name}\"`" });
        let Some(j) = close else {
            self.mention(d);
            self.sync_line();
            return Err(());
        };
        let simple = !self.toks[self.i..j].iter().any(|t| matches!(t.kind, Str | StrHead));
        if simple {
            d = d.replace(open, "\"").replace(self.toks[j].span(), "\"");
            for k in self.i..j {
                if quote == "`" && self.toks[k].kind == Dollar && self.toks[k + 1].kind == LBrace {
                    d = d.replace(self.toks[k].span(), "");
                }
            }
        }
        self.mention(d);
        self.seek(j + 1);
        Ok(self.dummy(open))
    }

    fn hash(&mut self) {
        let s = self.span();
        let attribute = self.nth(1).kind == LBracket || self.nth(1).kind == Bang && self.nth(2).kind == LBracket;
        if attribute {
            let open = if self.nth(1).kind == LBracket { self.i + 1 } else { self.i + 2 };
            let close = self.toks[open].close_index().min(self.end.saturating_sub(1));
            let whole = s.to(self.toks[close].span());
            let inside = self.short(open + 1, close, "derive(Eq)");
            self.mention(Diag::error(WORD, whole, format!("an attribute is written `@{inside}`")).replace(whole, format!("@{inside}")));
            return self.seek(close + 1);
        }
        self.mention(Diag::error(WORD, s, "a comment starts with `//`").replace(s, "//"));
        let mut i = self.i + 1;
        while i < self.end && !self.toks[i].nl {
            i += 1;
        }
        self.seek(i);
    }

    #[cold]
    pub(crate) fn foreign_item(&mut self, s: Span) -> R<(Name, ItemKind)> {
        let t = self.cur;
        if t.kind == Hash {
            self.hash();
            return if self.at_item() { self.item_kind(self.cur.span()) } else { Err(()) };
        }
        let word = owned(t);
        let next = self.nth(1);
        if let Some(f) = ITEMS.iter().find(|f| f.words.contains(&word))
            && !next.nl
            && !matches!(next.kind, Dot | Eq | LParen)
        {
            self.mention_once(self.i, change(Diag::error(WORD, t.span(), f.message), t.span(), next, &f.change));
            self.bump();
            return match f.after {
                After::Skip => Err(()),
                After::Item if f.message.contains("starts with `fn`") => self.func_after_keyword(FnFlavor::Normal),
                After::Item => {
                    self.eat(KwPub);
                    self.item_kind(s)
                }
            };
        }
        if matches!(t.kind, KwIf | KwFor | KwWhile | KwLoop | KwMatch | KwReturn | KwDefer | KwProvide | KwAssert) || t.kind == Ident && matches!(next.kind, Dot | LParen | Eq | PlusEq | Bang) {
            self.mention_once(self.i, Diag::error("E0010", t.span(), "statements belong inside a function; a program starts in `fn main() { .. }`"));
            return Err(());
        }
        self.unexpected("a declaration such as `fn`, `struct`, `enum` or `use`")
    }

    #[cold]
    pub(crate) fn restricted_pub(&mut self) {
        let s = self.span();
        let close = self.cur.close_index();
        let whole = Span::new(s.lo, self.token_at(close).hi);
        self.mention(Diag::error(WORD, whole, "`pub` has no levels: a public name can be used by every module").replace(whole, ""));
        self.seek(close.saturating_add(1));
    }
    #[cold]
    pub(crate) fn keyword_after_name(&mut self, name: Name) -> R<(Name, ItemKind)> {
        let c = self.cur;
        let word = owned(c);
        let better = if word == "interface" { "trait" } else { word };
        self.mention(Diag::error(DECLARATION, self.before(2).span().to(c.span()), if c.kind == Ident && better != "trait" { format!("another name for a type is written `type {} = {word}`", name.sym) } else { format!("a type is declared with its kind first: `{better} {} {{ .. }}`", name.sym) }));
        Err(())
    }
    #[cold]
    pub(crate) fn star_import(&mut self, path: &[Name]) -> R<UseTree> {
        let module = path.last().map_or("module", |n| n.sym.as_str());
        let s = self.bump().span();
        self.mention(Diag::error(WORD, s, format!("names are imported one by one: `use {module}.{{a, b}}`, or `use {module}` and then `{module}.a`")));
        Err(())
    }
    #[cold]
    pub(crate) fn quoted_pattern(&mut self) -> R<PatId> {
        let e = self.single_quotes()?;
        Ok(self.ast.pats.push(Pat { kind: PatKind::Lit(e), span: self.prev }))
    }
    #[cold]
    pub(crate) fn method_receiver(&mut self) {
        let s = self.span();
        let close = self.cur.close_index();
        let ty = self.toks[self.i..close.min(self.end)].iter().rev().find(|t| t.kind == Ident).map_or("Type", |t| t.sym().as_str());
        let name = Some(owned(self.token_at(close.saturating_add(1)))).filter(|n| !n.is_empty()).unwrap_or("name");
        self.mention(Diag::error(SIGNATURE, s.to(self.token_at(close).span()), format!("a method goes in an `impl` block: `impl {ty} {{ fn {name}(self) {{ .. }} }}`")));
        self.seek(close + 1);
    }
    #[cold]
    pub(crate) fn bracketed_generics(&mut self) {
        let s = self.span();
        let close = self.token_at(self.cur.close_index());
        self.mention(Diag::error(SIGNATURE, s.to(close.span()), "type parameters are written in `< >`").replace(s, "<").replace(close.span(), ">"));
        self.seek(self.cur.close_index() + 1);
    }
    #[cold]
    pub(crate) fn untyped_parameter(&mut self, name: Name, field: bool) -> R<TyId> {
        let what = if field { "field" } else { "parameter" };
        let c = self.cur;
        let follows = !c.nl && matches!(c.kind, Ident | LBracket | Star | Amp | KwFn | KwMut);
        if !follows {
            if matches!(c.kind, Comma | RParen | RBrace | Eq) || c.nl {
                self.mention(Diag::error(SIGNATURE, name.span, format!("the type of `{0}` is missing: write `{0}: Type`", name.sym)));
                return Ok(self.ast.tys.push(Ty { kind: TyKind::Error, span: name.span }));
            }
            return self.unexpected("`:` and a type");
        }
        let is_type = |w: &str| is_type_name(Symbol::intern(w)) || matches!(w, "int" | "float" | "double" | "string" | "str" | "char" | "bool" | "boolean" | "number" | "long" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "f16" | "f32" | "f64");
        if c.kind == Ident && self.nth(1).kind == Colon {
            let one = format!("{}_{}", name.sym, c.sym());
            self.mention(Diag::error(SIGNATURE, name.span.to(c.span()), format!("a name is one word: `{one}`")).replace(name.span.to(c.span()), one));
            self.seek(self.i + 2);
            return self.ty();
        }
        if c.kind == Ident && is_type(name.sym.as_str()) && !is_type(c.sym().as_str()) {
            self.bump();
            self.mention(Diag::error(SIGNATURE, name.span, format!("the name of a {what} comes first: `{}: {}`", c.sym(), name.sym)).replace(name.span.to(c.span()), format!("{}: {}", c.sym(), name.sym)));
            return Ok(self.ast.tys.push(Ty { kind: TyKind::Error, span: name.span }));
        }
        self.mention(Diag::error(SIGNATURE, c.span(), format!("a `:` goes between a {what} and its type")).insert_after(name.span, ":"));
        self.ty()
    }
    #[cold]
    pub(crate) fn return_type_without_arrow(&mut self) -> R<TyId> {
        let s = self.span();
        let symbol = matches!(self.peek(), Colon | FatArrow);
        if symbol {
            self.bump();
        }
        if self.at(LBrace) {
            self.mention(Diag::error(CONTROL, s, "the body follows directly, in `{ }`").replace(s, ""));
            return Ok(TyId::NONE);
        }
        if symbol && self.cur.nl {
            self.mention(Diag::error(CONTROL, s, "the body of a function goes in `{ }`"));
            return Err(());
        }
        let at = self.i;
        let ty = self.ty()?;
        let t = self.short(at, self.i, "Type");
        if ["void", "Void", "None", "unit", "Unit"].contains(&&*t) {
            let from = if at > 0 { self.toks[at - 1 - symbol as usize].hi } else { s.lo };
            self.mention(Diag::error(SIGNATURE, s, "a function that gives nothing says nothing about it: the body follows its parameters").replace(Span::new(from, self.prev.hi), ""));
            return Ok(TyId::NONE);
        }
        let d = Diag::error(SIGNATURE, s, format!("the return type is written `-> {t}`"));
        self.mention(if symbol { d.replace(s, " ->") } else { d.insert_before(s, "-> ") });
        Ok(ty)
    }
    #[cold]
    pub(crate) fn clause_separator(&mut self) {
        let before = self.prev;
        let s = self.bump().span();
        self.mention(Diag::error(SIGNATURE, s, "the names after `needs` and `fails` are separated by commas").replace(Span::new(before.hi, s.hi), ","));
    }
    #[cold]
    pub(crate) fn services_in_brackets(&mut self) -> R<List<TyId>> {
        let close = if self.at(LParen) { RParen } else { RBracket };
        let open = self.bump().span();
        let names = self.ty_seq()?;
        let end = self.expect(close)?.span();
        self.mention(Diag::error(SIGNATURE, open.to(end), "the names after `needs` stand without brackets").replace(open, "").replace(end, ""));
        if !self.eat(Comma) {
            return Ok(names);
        }
        let more = self.services()?;
        Ok(self.join(names, more))
    }
    pub(crate) fn foreign_clause(&mut self) -> bool {
        if self.peek() != Ident || self.cur.nl || self.nth(1).kind != Ident {
            return false;
        }
        let word = self.cur.sym();
        let (instead, message) = match word.as_str() {
            "throws" | "raises" | "throw" | "rethrows" => ("fails", "the errors of a function are listed after `fails`"),
            "with" | "uses" | "using" | "effects" => ("needs", "the services a function uses are listed after `needs`"),
            _ => return false,
        };
        let s = self.bump().span();
        self.mention(Diag::error(SIGNATURE, s, message).replace(s, instead));
        true
    }
    #[cold]
    pub(crate) fn variable_parameter(&mut self) {
        let s = self.bump().span();
        self.mention(Diag::error(SIGNATURE, s, "a parameter is not declared with `var`").note("`mut x: T` changes the variable of the caller; to change a copy write `var x = x` in the body").replace(Span::new(s.lo, self.cur.lo), ""));
    }
    #[cold]
    pub(crate) fn field_with_equals(&mut self) -> bool {
        let before = self.prev;
        let s = self.bump().span();
        self.mention(Diag::error(SIGNATURE, s, "a field gets its value with a colon: `name: value`").replace(Span::new(before.hi, s.hi), ":"));
        true
    }
    #[cold]
    pub(crate) fn ghost_in_a_literal(&mut self) {
        let s = self.bump().span();
        self.mention(Diag::error(WORD, s, "a value names its ghost fields like the others: `name: value`").replace(Span::new(s.lo, self.span().lo), ""));
    }
    #[cold]
    pub(crate) fn message_of_expect(&mut self) {
        let before = self.prev;
        let s = self.bump().span();
        let last = self.bump().span();
        self.mention(Diag::error(WORD, s, "`expect` takes no message: it shows both sides of the comparison").replace(Span::new(before.hi, last.hi), ""));
    }
    #[cold]
    pub(crate) fn late_return_type(&mut self, parameters: Span) -> R<TyId> {
        let before = self.prev;
        let s = self.bump().span();
        let at = self.i;
        let ty = self.ty()?;
        let t = self.written(at, self.i);
        self.mention(Diag::error(SIGNATURE, s.to(self.prev), "the return type comes right after the parameters, before `needs`, `fails` and the other clauses").insert_after(parameters, format!(" -> {t}")).replace(Span::new(before.hi, self.prev.hi), ""));
        Ok(ty)
    }
    #[cold]
    pub(crate) fn union_type(&mut self) -> R<()> {
        let s = self.span();
        while self.eat(Pipe) {
            if matches!(self.peek(), Str | Int) {
                self.bump();
            } else {
                self.ty()?;
            }
        }
        self.mention(Diag::error(WORD, s, "a type is one type: for a value that is one of several things declare an `enum` with a variant for each").note("a value that may be missing has the type `T?`"));
        Ok(())
    }
    #[cold]
    pub(crate) fn bracketed_type(&mut self, start: usize) -> R<()> {
        let open = self.span();
        let close = self.cur.close_index();
        let behind = |p: &Self, close: usize| Some(p.token_at(close + 1)).filter(|t| t.kind == LBracket && !t.ws && !t.nl).map(|t| (close + 1, t.close_index()));
        if behind(self, close).is_some() {
            let all: Vec<(usize, usize)> = std::iter::successors(Some((self.i, close)), |x| behind(self, x.1)).collect();
            let last = all[all.len() - 1].1;
            let is_plain = |x: &(usize, usize)| x.1 == x.0 + 1 || x.1 == x.0 + 2 && self.toks[x.0 + 1].kind == Int;
            let element = self.short(start, self.i, "");
            let d = if all.len() <= MOST_BRACKETS && !element.is_empty() && all.iter().all(is_plain) {
                let whole = all.iter().rev().fold(element, |t, (from, to)| if to - from == 1 { format!("[{t}]") } else { format!("[{t}; {}]", self.written(from + 1, *to)) });
                Diag::error(SIGNATURE, open.to(self.token_at(last).span()), format!("the brackets of a type stand around it: `{whole}`")).replace(self.toks[start].span().to(self.token_at(last).span()), whole)
            } else {
                Diag::error(SIGNATURE, open.to(self.token_at(last).span()), "type arguments are written in `< >`")
            };
            self.mention(d);
            self.seek(last + 1);
            return Ok(());
        }
        let element = self.short(start, self.i, "T");
        let whole = self.toks[start].span().to(self.token_at(close).span());
        let d = if close == self.i + 1 {
            Diag::error(SIGNATURE, open.to(self.token_at(close).span()), format!("a view of many `{element}` is written `[{element}]`, a growable list `Vec<{element}>`")).replace(whole, format!("[{element}]"))
        } else {
            let inside = self.short(self.i + 1, close, "T");
            let known = match &*element {
                "list" | "List" | "array" | "Array" | "vector" | "Vector" | "vec" | "slice" => "Vec",
                "dict" | "Dict" | "map" | "HashMap" | "hashmap" => "Map",
                "set" | "HashSet" => "Set",
                e => e,
            };
            let place = open.to(self.token_at(close).span());
            if matches!(self.toks[self.i + 1].kind, Int) && close == self.i + 2 {
                Diag::error(SIGNATURE, place, format!("{inside} values of the type `{element}` are written `[{element}; {inside}]`")).replace(whole, format!("[{element}; {inside}]"))
            } else {
                let d = Diag::error(SIGNATURE, place, "type arguments are written in `< >`");
                let inside = match &*inside {
                    "int" => "i64",
                    "float" => "f64",
                    i => i,
                };
                if known.starts_with(|c: char| c.is_ascii_uppercase()) { d.replace(whole, format!("{known}<{inside}>")) } else { d }
            }
        };
        let habit = if close == self.i + 2 && self.toks[self.i + 1].kind == Int { "a length behind a type".into() } else { d.msg.clone() };
        self.mention_habit(self.line_of_mention(), habit, d);
        self.seek(close + 1);
        Ok(())
    }
    #[cold]
    pub(crate) fn empty_bracket_type(&mut self) -> R<()> {
        let s = self.before(1).span().to(self.span());
        self.bump();
        if !begins_operand(self.cur) {
            self.mention(Diag::error(SIGNATURE, s, "the element type is missing: write `[T]`"));
            return Ok(());
        }
        let at = self.i;
        self.ty()?;
        let t = self.written(at, self.i);
        self.mention(Diag::error(SIGNATURE, s, format!("a view of many `{t}` is written `[{t}]`, a growable list `Vec<{t}>`")).replace(s.to(self.prev), format!("[{t}]")));
        Ok(())
    }
    #[cold]
    pub(crate) fn prefixed_option(&mut self) -> R<TyKind> {
        let s = self.bump().span();
        let at = self.i;
        let ty = self.ty()?;
        let t = self.written(at, self.i);
        self.mention(Diag::error(SIGNATURE, s, format!("a value that may be missing has the type `{t}?`")).replace(s.to(self.prev), format!("{t}?")));
        Ok(TyKind::Option(ty))
    }
    #[cold]
    pub(crate) fn abstract_type(&mut self) -> R<TyKind> {
        let word = owned(self.cur);
        let s = self.bump().span();
        let at = self.i;
        let ty = self.ty()?;
        let t = self.short(at, self.i, "Trait");
        let d = if word == "dyn" {
            Diag::error(SIGNATURE, s, format!("there is no `dyn`: the type of a value that can be any `{t}` is written `any {t}`")).replace(s, "any").note(format!("a function that is compiled for each type is generic: `fn name<T: {t}>(x: T)`"))
        } else {
            Diag::error(SIGNATURE, s, format!("there is no `{word}`: a function that takes any `{t}` is generic, `fn name<T: {t}>(x: T)`"))
        };
        self.mention(d);
        Ok(self.ast.tys[ty].kind)
    }
    #[cold]
    pub(crate) fn trailing_comma(&mut self) {
        let s = self.prev;
        self.mention(Diag::error(SIGNATURE, s, "nothing follows this comma").replace(s, ""));
    }
    #[cold]
    pub(crate) fn inheritance(&mut self) {
        let s = self.span();
        self.mention(Diag::error(WORD, s, "a struct does not inherit from anything").note("put the other struct in a field, or declare what they have in common as a `trait`"));
        self.skip_to_body();
    }
    #[cold]
    pub(crate) fn numbered_variant(&mut self) -> R<()> {
        let s = self.bump().span();
        let value = self.expr()?;
        let span = s.to(self.ast.exprs[value].span);
        self.mention_once(self.item_start, Diag::error(WORD, span, "a variant has no number of its own").note("write a function that maps each variant to its number"));
        Ok(())
    }
    #[cold]
    pub(crate) fn method_in_struct<T>(&mut self) -> R<T> {
        let s = self.span();
        self.mention_once(self.enclosing_brace(self.i), Diag::error(SIGNATURE, s, "a struct only lists its fields: methods go in an `impl` block of their own"));
        Err(())
    }
    #[cold]
    pub(crate) fn invariant_of_a_variant(&mut self, e: ExprId) {
        let s = self.ast.exprs[e].span;
        self.mention(Diag::error(SIGNATURE, s, "a variant has no `invariant`").note("give it a struct as payload, and the struct the `invariant`"));
    }

    #[cold]
    pub(crate) fn mutable_let(&mut self, s: Span, names_place: bool) {
        let m = self.bump().span();
        let x = if self.at(Ident) { self.cur.sym().as_str() } else { "x" };
        if names_place {
            return self.mention(Diag::error(DECLARATION, s.to(m), format!("the `mut` before the place says it: `let {x} = mut ..`")).replace(s.to(m), "let"));
        }
        self.mention(Diag::error(DECLARATION, s.to(m), format!("a variable that changes is declared with `var {x}`")).replace(s.to(m), "var"));
    }
    #[cold]
    pub(crate) fn declaration(&mut self, s: Span, pat: PatId, first: usize) -> R<TyId> {
        let c = self.cur;
        let x = self.short(first, self.i, "x");
        match c.kind {
            Colon | Eq if self.nth(1).kind == Eq || c.kind == Eq => {
                if c.kind == Colon {
                    self.bump();
                }
                self.mention(Diag::error(DECLARATION, c.span().to(self.span()), format!("write `let {x} = ..`")).replace(c.span().to(self.span()), "="));
                Ok(TyId::NONE)
            }
            Comma => {
                let mut last = "";
                while self.eat(Comma) {
                    last = owned(self.cur);
                    self.pattern()?;
                }
                let names = self.short(first, self.i, "a, b");
                let d = if matches!(last, "err" | "error" | "ok" | "e") {
                    Diag::error(DECLARATION, c.span(), format!("a call gives one result; a failure is handled at the call: `let {x} = f() catch {{ .. }}`, or `f()?` to pass it on"))
                } else {
                    Diag::error(DECLARATION, c.span(), format!("a tuple is taken apart with parentheses: `let ({names}) = ..`")).insert_before(self.toks[first].span(), "(").insert_after(self.prev, ")")
                };
                self.mention(d);
                Ok(TyId::NONE)
            }
            Ident | LBracket | Star | Amp if matches!(self.ast.pats[pat].kind, PatKind::Bind { .. }) => {
                if c.kind == Ident && matches!(x.as_str(), "int" | "float" | "double" | "string" | "bool" | "char" | "i32" | "i64" | "u32" | "u64" | "usize" | "f64" | "f32" | "f16" | "u8") {
                    self.bump();
                    self.mention(Diag::error(DECLARATION, c.span(), format!("the name comes first: `let {}: {x} = ..`", c.sym())).replace(self.toks[first].span().to(c.span()), format!("{}: {x}", c.sym())));
                    return Ok(TyId::NONE);
                }
                let at = self.i;
                let ty = self.ty()?;
                let t = self.short(at, self.i, "Type");
                self.mention(Diag::error(DECLARATION, c.span(), format!("a `:` goes between a name and its type: `{x}: {t}`")).insert_after(self.toks[at - 1].span(), ":"));
                Ok(ty)
            }
            _ => {
                let _ = s;
                self.unexpected("`=` and a value")
            }
        }
    }
    #[cold]
    pub(crate) fn assert_macro(&mut self) {
        let s = self.bump().span();
        let keyword = self.before(2).span();
        let close = self.token_at(self.cur.close_index()).span();
        self.mention(Diag::error(MACRO, keyword.to(s), "`assert` is a statement: `assert x > 0`").note("it is proven when compiling; a check at run time is `if !(x > 0) { panic(\"..\") }`, or `expect x > 0` in a test").replace(Span::new(s.lo, self.cur.hi), " ").replace(close, ""));
    }
    #[cold]
    pub(crate) fn named_argument(&mut self) {
        let name = self.cur;
        let eq = self.nth(1);
        self.mention(Diag::error(SIGNATURE, eq.span(), format!("an argument is named with a colon: `{}: ..`", name.sym())).replace(Span::new(name.hi, self.nth(2).lo), ": "));
        self.seek(self.i + 2);
    }
    #[cold]
    pub(crate) fn slice_colon(&mut self, first: usize) -> R<()> {
        let s = self.bump().span();
        let from = self.written(first, self.i - 1);
        let at = self.i;
        if !self.at(RBracket) {
            self.expr()?;
        }
        let to = self.written(at, self.i);
        self.mention(Diag::error(WORD, s, format!("a part of a sequence is written with `..`: `[{from}..{to}]`")).replace(s, ".."));
        Ok(())
    }
    #[cold]
    pub(crate) fn chained_comparison(&mut self, operator: usize) -> R<ExprId> {
        let middle = self.short(operator + 1, self.i, "");
        let way = |k: TokenKind| match k {
            Lt | Le => 1,
            Gt | Ge => 2,
            _ => 0,
        };
        let (first, second) = (way(self.toks[operator].kind), way(self.peek()));
        if first == 0 || first != second {
            self.report(Diag::error("E0012", self.span(), "comparisons cannot be chained: put the one whose answer is compared in parentheses, or join two of them with `&&`"));
            return Err(());
        }
        let d = Diag::error("E0012", self.span(), "comparisons cannot be chained: join two of them with `&&`");
        self.report(if middle.is_empty() { d } else { d.insert_after(self.prev, format!(" && {middle}")) });
        Err(())
    }
    #[cold]
    pub(crate) fn try_block(&mut self, s: Span) -> R<ExprId> {
        self.mention(Diag::error(CONTROL, s, "there is no `try` block: an error is handled at the call that can fail").note("`f() catch { Bad => .. }` handles it, `f() else { .. }` ignores it, `f()?` passes it on"));
        if !self.at(LBrace) {
            return Err(());
        }
        let e = self.block()?;
        while self.at(KwCatch) || self.at(Ident) && matches!(self.cur.sym().as_str(), "finally" | "except") {
            self.skip_to_body();
            if !self.at(LBrace) {
                return Err(());
            }
            let close = self.cur.close_index();
            self.seek(close.saturating_add(1));
        }
        Ok(e)
    }
    #[cold]
    pub(crate) fn double_operator(&mut self, k: TokenKind, start: usize) -> R<Option<ExprId>> {
        let c = self.cur;
        let s = self.prev.to(c.span());
        let lhs = self.short(start, self.i - 1, "x");
        let (message, better) = match (k, c.kind) {
            (EqEq, Eq) => ("values are compared with `==`", "=="),
            (Ne, Eq) => ("values are compared with `!=`", "!="),
            (Lt, Gt) => ("\"not equal\" is written `!=`", "!="),
            (Amp, Caret) => ("bits are cleared with `a & ~b`", "& ~"),
            (Pipe, Gt) => {
                self.mention(Diag::error(WORD, s, "calls are chained with methods: `xs.iter().map(..)`"));
                return Err(());
            }
            (Plus, Plus) | (Minus, Minus) if !begins_operand(self.nth(1)) || matches!(self.nth(1).kind, LBrace) => {
                let sign = if k == Plus { "+" } else { "-" };
                let first = self.ast.exprs.raw.last().map_or(Span::NONE, |e| e.span);
                self.bump();
                self.mention(Diag::error(WORD, s, format!("there is no `{sign}{sign}`: write `{lhs} {sign}= 1`")).replace(s, format!(" {sign}= 1")));
                return Ok(Some(self.dummy(first)));
            }
            (Star, Star) => {
                let before = self.toks[self.i - 2].hi;
                self.bump();
                let after = self.cur.lo;
                let rhs = self.prec(12)?;
                self.mention(Diag::error(WORD, s, "a power is written `x.pow(n)`").replace(Span::new(before, after), ".pow(").insert_after(self.prev, ")"));
                return Ok(Some(rhs));
            }
            _ => return Ok(None),
        };
        self.bump();
        let end = if better.ends_with('~') { self.cur.lo } else { s.hi };
        self.mention(Diag::error(WORD, s, message).replace(Span::new(s.lo, end), better));
        Ok(None)
    }
    fn source_between(&self, from: u32, to: u32) -> &str {
        let (text, base) = self.source;
        text.get(from.wrapping_sub(base) as usize..to.wrapping_sub(base) as usize).unwrap_or("")
    }
    #[cold]
    pub(crate) fn bang_after(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let bang = self.span();
        let name = self.before(1);
        let next = self.nth(1);
        let word = owned(name);
        if !word.is_empty() && matches!(next.kind, LParen | LBracket) && !next.nl {
            let whole = name.span().to(bang);
            let d = match MACROS.iter().find(|m| m.0.contains(&word)) {
                Some((_, message)) => Diag::error(MACRO, whole, *message),
                None => Diag::error(MACRO, whole, format!("a macro is called with braces: `{word}! {{ .. }}`")),
            };
            let close = next.close_index();
            let one = close == self.i + 3;
            let given = self.source_between(next.span().hi, self.token_at(close).lo);
            let all = whole.to(self.token_at(close).span());
            let close_span = self.token_at(close).span();
            let d = match word {
                "println" | "print" | "eprintln" | "eprint" | "panic" | "format" | "write" | "writeln" | "todo" | "unimplemented" | "unreachable" if let Some(text) = interpolated(word, given) => d.replace(all, text),
                "vec" => d.replace(whole, ""),
                "println" | "print" if one => d.replace(whole, format!("Out.{word}")),
                "eprintln" | "eprint" if one => d.replace(whole, format!("Err.{}", &word[1..])),
                "panic" if one => d.replace(whole, word),
                "format" if one => d.replace(whole.to(next.span()), "").replace(close_span, ""),
                _ => d,
            };
            self.mention(d);
            self.seek(close.saturating_add(1));
            return Ok(Some(e));
        }
        if matches!(next.kind, Dot | RParen | RBracket | Comma | Semi | RBrace | Eof) || next.nl {
            self.mention(Diag::error(WORD, bang, "there is no `!` to claim that a value is present: write `x else { .. }` to say what happens if it is missing"));
            self.bump();
            return Ok(Some(e));
        }
        Ok(None)
    }
    fn foreign_pairs(&self, whole: Span, at: usize, list: usize) -> Diag {
        let (pair, xs) = (self.short(at, list, "i, x"), self.short(list + 1, self.i, "xs"));
        let written = &self.toks[at..self.i];
        if written.iter().any(|t| t.kind == KwMut) {
            return Diag::error(CONTROL, whole, "a loop that counts elements and changes them runs over the indices: `for i in 0..xs.len { xs[i] = .. }`");
        }
        if written[0].kind == Ident && matches!(written[0].sym().as_str(), "k" | "key") {
            return Diag::error(CONTROL, whole, format!("pairs are taken apart with `for ({pair}) in {xs}`")).replace(whole, format!("({pair}) in {xs}"));
        }
        let (mut simple, mut i, mut called) = (true, list + 1, None);
        while i < self.i {
            let t = self.toks[i];
            if t.kind.is_open() {
                called = (t.kind == LParen && i > list + 1 && self.toks[i - 1].kind == Ident).then(|| self.toks[i - 1].sym());
                i = t.close_index();
            } else {
                called = None;
                simple = simple && matches!(t.kind, Ident | Dot | Question);
            }
            i += 1;
        }
        let counted = match called {
            _ if !simple => format!("({xs}).iter().enumerate()"),
            Some(m) if matches!(m.as_str(), "enumerate" | "zip") => xs,
            Some(_) => format!("{xs}.enumerate()"),
            None => format!("{xs}.iter().enumerate()"),
        };
        Diag::error(CONTROL, whole, format!("elements are counted with `for ({pair}) in {counted}`")).replace(whole, format!("({pair}) in {counted}"))
    }
    #[cold]
    pub(crate) fn foreign_loop(&mut self, first: usize) -> R<ExprKind> {
        self.seek(first);
        let s = self.span();
        let at = self.i;
        self.skip_to_body();
        let head = &self.toks[at..self.i];
        let flat: Vec<Token> = head.to_vec();
        let has = |k: TokenKind| flat.iter().any(|t| t.kind == k);
        let word = |w: &str| flat.iter().any(|t| t.kind == Ident && t.sym().as_str() == w);
        let names: Vec<&str> = flat.iter().filter(|t| t.kind == Ident).map(|t| t.sym().as_str()).filter(|w| !matches!(*w, "of" | "range" | "int")).collect();
        let (x, xs) = (names.first().copied().unwrap_or("x"), names.last().copied().unwrap_or("xs"));
        let parenthesized = has(LParen) && flat[0].kind == LParen && self.toks[at].close_index() == self.i - 1;
        let whole = s.to(self.prev);
        let d = if has(Semi) {
            Diag::error(CONTROL, whole, format!("a counting loop runs over a range: `for {x} in 0..10 {{ .. }}`")).note("`while` is for every other condition")
        } else if parenthesized && (has(KwIn) || word("of")) || word("of") || word("range") || has(KwConst) || has(KwLet) {
            Diag::error(CONTROL, whole, format!("a loop over a collection is written `for {x} in {xs}`")).replace(whole, format!("{x} in {xs}"))
        } else if has(Comma) && has(KwIn) {
            let list = flat.iter().position(|t| t.kind == KwIn).unwrap_or(0) + at;
            self.foreign_pairs(whole, at, list)
        } else if has(Colon) && !has(KwIn) {
            Diag::error(CONTROL, whole, format!("a loop over a collection is written `for {x} in {xs}`"))
        } else if flat.iter().any(|t| matches!(t.kind, Lt | Le | Gt | Ge | EqEq | Ne | AmpAmp | PipePipe | Dot | Bang)) {
            Diag::error(CONTROL, whole, "a loop with a condition is a `while`").replace(self.toks[at - 1].span(), "while")
        } else if flat.is_empty() {
            Diag::error(CONTROL, self.toks[at - 1].span(), "an endless loop is written `loop { .. }`").replace(self.toks[at - 1].span(), "loop")
        } else {
            self.seek(at);
            self.pattern()?;
            return self.unexpected("`in`");
        };
        self.mention(d);
        let body = self.block()?;
        let iter = self.dummy(whole);
        let pat = self.ast.pats.push(Pat { kind: PatKind::Wild, span: whole });
        Ok(ExprKind::For { label: Name::NONE, pat, iter, mode: Mode::Read, specs: List::EMPTY, body })
    }
    #[cold]
    pub(crate) fn else_if_word(&mut self) -> bool {
        let is = self.at(Ident) && matches!(self.cur.sym().as_str(), "elif" | "elseif" | "elsif");
        if is {
            let s = self.bump().span();
            self.mention(Diag::error(CONTROL, s, "another condition is written `else if`").replace(s, "else if"));
        }
        is
    }
    #[cold]
    pub(crate) fn listed_patterns(&mut self) -> R<()> {
        if !self.toks[self.i..].iter().take_while(|t| !t.nl && t.kind != LBrace).any(|t| t.kind == FatArrow) {
            return Ok(());
        }
        let mut d = Diag::error(CONTROL, self.span(), "patterns that share an arm are separated by `|`");
        while self.at(Comma) {
            d = d.replace(self.bump().span(), " |");
            self.pattern()?;
        }
        self.mention(d);
        Ok(())
    }
    #[cold]
    pub(crate) fn catch_without_arms(&mut self, catch: Span) {
        self.mention(Diag::error(CONTROL, catch, "`catch` takes arms, `catch { pattern => value }`; a block that does not look at the error follows `else`").replace(catch, "else"));
    }
    #[cold]
    pub(crate) fn arm_arrow(&mut self, first: usize) -> R<()> {
        let start = self.toks[first];
        let scope = self.enclosing_brace(first);
        if owned(start) == "case" && self.i == first + 1 {
            self.mention_once(scope, Diag::error(CONTROL, start.span(), "an arm starts with the pattern itself: `pattern => value`").replace(Span::new(start.lo, self.cur.lo), ""));
            self.pattern()?;
        }
        if self.at(Colon) && self.nth(1).kind == Ident {
            let is_named = |k: TokenKind| matches!(k, Ident | Dot);
            let end = (self.i + 1..self.end).find(|j| !is_named(self.toks[*j].kind) || self.toks[*j].nl).unwrap_or(self.end);
            if self.token_at(end).kind == FatArrow {
                let name = self.short(first, self.i, "e");
                let place = Span::new(self.before(1).span().hi, self.token_at(end - 1).hi);
                self.mention_habit(scope, "a type beside a pattern".into(), Diag::error(CONTROL, self.span(), format!("the pattern of an arm has no type beside it: `{name} => ..`")).replace(place, ""));
                self.seek(end + 1);
                return Ok(());
            }
        }
        if matches!(self.peek(), Colon | Arrow | Eq) {
            let s = self.bump().span();
            let d = Diag::error(CONTROL, s, "an arm is written `pattern => value`");
            let d = if owned(start) == "default" { d.replace(start.span(), "_") } else { d };
            self.mention_once(scope, d.replace(s, if self.prev.lo > self.toks[self.i - 2].hi { "=>" } else { " =>" }));
            return Ok(());
        }
        if self.eat(FatArrow) { Ok(()) } else { self.unexpected("`=>`") }
    }
    #[cold]
    pub(crate) fn saturating_product(&mut self) {
        let s = self.prev.to(self.bump().span());
        self.mention(Diag::error("E0010", s, "there is no `*|`; only `+|` and `-|` stop at the largest and smallest number").note("`*%` wraps, and `a.checked_mul(b) else { .. }` says what to take when the product does not fit"));
    }
    #[cold]
    pub(crate) fn missing_body(&mut self) -> R<()> {
        while !self.at(LBrace) {
            let s = self.span();
            if self.at(Colon) || self.at(Ident) && self.cur.sym().as_str() == "then" {
                let found = self.short(self.i, self.i + 1, ":");
                self.mention(Diag::error(CONTROL, s, format!("the body goes in `{{ }}`, not after `{found}`")));
                return Err(());
            }
            match self.stray(self.i) {
                Some(r) => r?,
                None if self.cx.head => {
                    self.report(Diag::error("E0010", s, format!("expected `{{` and the body, found {}", Self::describe(self.cur))));
                    return Err(());
                }
                None => return self.unexpected("`{`"),
            }
        }
        Ok(())
    }

    #[cold]
    pub(crate) fn stray(&mut self, start: usize) -> Option<R<()>> {
        let c = self.cur;
        let p = self.before(1);
        let (cs, ps) = (c.span(), p.span());
        let alone = self.i == start + 1;
        let word = owned(p);
        let same_line = !c.nl;
        if !same_line || self.i == 0 {
            return None;
        }
        if c.kind == Ident && matches!(c.sym().as_str(), "and" | "or") {
            let better = if c.sym().as_str() == "and" { "&&" } else { "||" };
            self.bump();
            self.mention(Diag::error(WORD, cs, format!("`{}` is written `{better}`", c.sym())).replace(cs, better));
            return Some(self.prec(0).map(|_| ()));
        }
        if word == "not" && self.i >= 2 && self.before(2).kind == KwIs && begins_operand(c) {
            let is = self.i - 2;
            let first = self.expression_start(is);
            let from = self.i;
            if self.pattern().is_err() {
                return Some(Err(()));
            }
            let (value, pattern) = (self.short(first, is, "x"), self.short(from, self.i, "None"));
            self.mention(Diag::error(WORD, ps, format!("the opposite of `is` is written `!({value} is {pattern})`")).insert_before(self.toks[first].span(), "!(").replace(Span::new(ps.lo, c.lo), "").insert_after(self.prev, ")"));
            return Some(Ok(()));
        }
        if let Some(f) = BEFORE_VALUES.iter().find(|f| f.words.contains(&word)).filter(|_| begins_operand(c)) {
            let is_method = self.i >= 2 && self.before(2).kind == Dot;
            if word == "spawn" && is_method && c.kind == KwMove {
                self.mention(Diag::error(WORD, cs, "a closure that starts with `move` stands in parentheses: `spawn(move || { .. })`"));
                self.sync_line();
                return Some(Err(()));
            }
            let d = Diag::error(WORD, ps, f.message);
            if word == "go" {
                let from = self.i;
                let r = self.expr().map(|_| ());
                let work = self.short(from, self.i, "work()");
                self.mention(d.note(format!("`let task = Io.spawn(move || {work})`, and `Io.wait(move task)` takes what it gives: no task is left behind")));
                return Some(r);
            }
            if word == "new" && c.kind == Ident && self.has_no_new(c.sym()) {
                self.mention(d);
                return Some(self.prec(0).map(|_| ()));
            }
            if word == "lambda" {
                let line_end = (self.i..self.end).find(|j| self.toks[*j].nl).unwrap_or(self.end);
                let colon = (self.i..line_end).find(|j| self.toks[*j].kind == Colon);
                self.mention(match colon {
                    Some(j) => d.replace(Span::new(ps.lo, c.lo), "|").replace(self.toks[j].span(), "|"),
                    None => d,
                });
                self.sync_line();
                return Some(Err(()));
            }
            let d = if matches!(f.change, Change::Write("fn" | "for" | "let" | "match")) && !alone { d } else { change(d, ps, c, &f.change) };
            self.mention(d);
            if !matches!(f.change, Change::Delete | Change::Write("!" | "fail")) {
                self.sync_line();
                return Some(Err(()));
            }
            return Some(self.prec(0).map(|_| ()));
        }
        match c.kind {
            KwIn => {
                let first = self.expression_start(if word == "not" { self.i - 1 } else { self.i });
                let last = if word == "not" { self.i - 1 } else { self.i };
                self.bump();
                let at = self.i;
                if self.prec(5).is_err() {
                    return Some(Err(()));
                }
                let (x, xs) = (self.written(first, last), self.written(at, self.i));
                let not = if word == "not" { "!" } else { "" };
                let better = format!("{not}{xs}.contains({x})");
                self.mention(Diag::error(WORD, cs, format!("membership is a method: `{better}`")).replace(self.toks[first].span().to(self.prev), better));
                Some(Ok(()))
            }
            Colon if self.nth(1).kind == Eq && touches(self.nth(1)) => {
                let x = self.short(start, self.i, "x");
                let whole = cs.to(self.nth(1).span());
                self.seek(self.i + 2);
                self.mention(Diag::error(DECLARATION, whole, format!("a name is introduced with `let {x} = ..`, or with `var` if its value changes")).insert_before(self.toks[start].span(), "let ").replace(whole, "="));
                Some(self.expr().map(|_| ()))
            }
            Colon if p.kind == Str => {
                self.mention_once(self.item_start, Diag::error(WORD, cs, "there are no map literals: start with `Map.new()` and `insert` each pair"));
                self.sync_line();
                Some(Err(()))
            }
            Colon if alone && p.kind == Ident => {
                let line_end = (self.i..self.end).find(|j| self.toks[*j].nl || self.toks[*j].kind == RBrace).unwrap_or(self.end);
                if self.toks[self.i..line_end].iter().any(|t| t.kind == Eq) {
                    self.mention(Diag::error(DECLARATION, ps, format!("a name is introduced with `let {word}: ..`, or with `var` if its value changes")).insert_before(ps, "let "));
                } else {
                    self.mention_once(self.item_start, Diag::error(WORD, ps, format!("a struct value starts with the name of its type: `Name {{ {word}: .. }}`")));
                }
                self.sync_line();
                Some(Err(()))
            }
            Question | Dot if word == "" && p.kind == Question && touches(c) => None,
            _ if p.kind == Question && begins_operand(c) => self.question_operator(),
            FatArrow | Arrow if p.kind == Ident || p.kind == RParen => {
                let mut d = Diag::error(WORD, cs, "");
                let shown;
                if p.kind == RParen {
                    let open = (0..self.i).rev().find(|j| self.toks[*j].kind == LParen && self.toks[*j].close_index() == self.i - 1).unwrap_or(self.i - 1);
                    shown = self.short(open + 1, self.i - 1, "x");
                    d = d.replace(self.toks[open].span(), "|").replace(Span::new(ps.lo, cs.hi), "|");
                } else {
                    shown = word.to_owned();
                    d = d.insert_before(ps, "|").replace(Span::new(ps.hi, cs.hi), "|");
                }
                d.msg = format!("a closure is written `|{shown}| ..`");
                self.mention(d);
                self.bump();
                Some(self.expr().map(|_| ()))
            }
            Str if touches(c) && p.kind == Str => {
                let close = self.nth(1);
                let d = Diag::error(QUOTE, ps.to(Span::new(cs.lo, cs.lo + 1)), "a string starts and ends with one `\"`, also when it spans lines").replace(ps, "");
                let triple = close.kind == Str && touches(close);
                self.mention(if triple { d.replace(close.span(), "") } else { d });
                self.seek(self.i + if triple { 2 } else { 1 });
                Some(Ok(()))
            }
            Str | StrHead if touches(c) && is_text_prefix(word) => {
                self.mention(Diag::error(QUOTE, ps, format!("every string may contain values like `{{x}}`: leave out the `{word}`")).replace(ps, ""));
                Some(self.postfix().map(|_| ()))
            }
            Ident if alone && self.nth(1).kind == Eq && p.kind == Ident => {
                self.mention(Diag::error(DECLARATION, ps, format!("the name comes first: `let {}: {word} = ..`", c.sym())).replace(ps.to(cs), format!("let {}: {word}", c.sym())));
                self.seek(self.i + 2);
                Some(self.expr().map(|_| ()))
            }
            Comma if alone && p.kind == Ident => {
                self.mention(Diag::error(DECLARATION, cs, "one statement gives one name a value: `let (a, b) = ..` takes a tuple apart"));
                self.sync_line();
                Some(Err(()))
            }
            KwIf => {
                let first = self.expression_start(self.i);
                let value = self.written(first, self.i);
                self.bump();
                let at = self.i;
                if self.in_head(|p| p.prec(0)).is_err() || !self.at(KwElse) {
                    self.mention(Diag::error(CONTROL, cs, "the condition comes first: `if condition { value } else { other }`"));
                    self.sync_line();
                    return Some(Err(()));
                }
                let condition = self.written(at, self.i);
                self.bump();
                let at = self.i;
                if self.prec(0).is_err() {
                    return Some(Err(()));
                }
                let other = self.written(at, self.i);
                self.mention(Diag::error(CONTROL, cs, "the condition comes first: `if condition { value } else { other }`").replace(self.toks[first].span().to(self.prev), format!("if {condition} {{ {value} }} else {{ {other} }}")));
                Some(Ok(()))
            }
            KwFor => {
                self.mention(Diag::error(CONTROL, cs, "a list is built from another with `xs.iter().map(|x| ..).collect()`"));
                let mut i = self.i;
                while i < self.end && !self.toks[i].kind.is_close() {
                    i = if self.toks[i].kind.is_open() { self.toks[i].close_index().saturating_add(1) } else { i + 1 };
                }
                self.seek(i);
                Some(Ok(()))
            }
            Hash => {
                self.hash();
                Some(Err(()))
            }
            Ident if p.kind == RBracket && self.toks[start..self.i].iter().any(|t| owned(*t) == "map") => {
                self.mention(Diag::error(WORD, ps.to(cs), "a map has the type `Map<str, i64>`; an empty one is `Map.new()`"));
                self.sync_line();
                Some(Err(()))
            }
            _ => None,
        }
    }
    fn question_operator(&mut self) -> Option<R<()>> {
        let q = self.i - 1;
        let coalescing = q > 0 && self.toks[q - 1].kind == Question && touches(self.toks[q]);
        let sign = if coalescing { self.toks[q - 1].span().to(self.toks[q].span()) } else { self.toks[q].span() };
        let first = self.expression_start(if coalescing { q - 1 } else { q });
        let at = self.i;
        if self.prec(0).is_err() {
            return Some(Err(()));
        }
        if coalescing {
            let other = self.short(at, self.i, "..");
            self.mention(Diag::error(WORD, sign, format!("what to use instead of a missing value is written `else {{ {other} }}`")).replace(sign, "else {").insert_after(self.prev, " }"));
            return Some(Ok(()));
        }
        if !self.at(Colon) {
            return Some(self.unexpected("a new line after this statement"));
        }
        let colon = self.bump().span();
        if self.prec(0).is_err() {
            return Some(Err(()));
        }
        let lead = if self.toks[q].ws { "" } else { " " };
        self.mention(Diag::error(CONTROL, sign, "a choice between two values is written `if condition { a } else { b }`").insert_before(self.toks[first].span(), "if ").replace(sign, format!("{lead}{{")).replace(colon, "} else {").insert_after(self.prev, " }"));
        Some(Ok(()))
    }
}

fn parts_of_call(text: &str) -> Option<Vec<&str>> {
    let bytes = text.as_bytes();
    let (mut parts, mut depth, mut from, mut i) = (vec![], 0i32, 0, 0);
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1 + (bytes[i] == b'\\') as usize;
                }
            }
            b'\'' if bytes.get(i + 1) == Some(&b'\\') => i += 3,
            b'\'' if bytes.get(i + 2) == Some(&b'\'') => i += 2,
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                parts.push(text[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if !text[from.min(text.len())..].trim().is_empty() {
        parts.push(text[from..].trim());
    }
    (depth == 0).then_some(parts)
}

fn interpolated(word: &str, given: &str) -> Option<String> {
    let mut parts = parts_of_call(given)?;
    let writes = matches!(word, "write" | "writeln");
    let target = if writes && !parts.is_empty() { parts.remove(0).trim_start_matches("&mut ") } else { "" };
    let format = if parts.is_empty() { "\"\"" } else { parts.remove(0) };
    let inner = format.strip_prefix('"')?.strip_suffix('"')?;
    let mut positional = parts.iter().filter(|p| !names_argument(p));
    let (mut out, mut rest) = (String::new(), inner);
    while let Some(at) = rest.find(['{', '}']) {
        out += &rest[..at];
        rest = &rest[at..];
        if (out.len() - out.trim_end_matches('\\').len()) % 2 == 1 {
            out += &rest[..1];
            rest = &rest[1..];
            continue;
        }
        if let Some(after) = rest.strip_prefix("{{") {
            out += "\\{";
            rest = after;
            continue;
        }
        if let Some(after) = rest.strip_prefix("}}").or(rest.strip_prefix('}')) {
            out += "\\}";
            rest = after;
            continue;
        }
        let end = rest.find('}')?;
        let (value, spec) = rest[1..end].split_once(':').map_or((&rest[1..end], ""), |(v, s)| (v, s));
        let value = match value.parse::<usize>() {
            _ if value.is_empty() => positional.next()?,
            Ok(n) => parts.get(n)?,
            Err(_) => parts.iter().find_map(|p| p.split_once('=').filter(|(n, _)| names_argument(p) && n.trim() == value).map(|x| x.1.trim())).unwrap_or(value),
        };
        let value = value.trim_start_matches(['&', '*']);
        if value.contains('\n') || spec.contains('$') || spec.contains('*') {
            return None;
        }
        let spec = spec.replace("#?", "?");
        out += &if spec.is_empty() { format!("{{{value}}}") } else { format!("{{{value}:{spec}}}") };
        rest = &rest[end + 1..];
    }
    if positional.next().is_some() {
        return None;
    }
    out += rest;
    let end = if word == "writeln" { "\\n" } else { "" };
    Some(match word {
        "println" | "print" => format!("Out.{word}(\"{out}\")"),
        "eprintln" | "eprint" => format!("Err.{}(\"{out}\")", &word[1..]),
        "format" => format!("\"{out}\""),
        "write" | "writeln" => format!("{target}.write(\"{out}{end}\")"),
        _ => format!("panic(\"{}\")", if out.is_empty() { word } else { &out }),
    })
}
fn names_argument(part: &str) -> bool {
    part.split_once('=').is_some_and(|(n, v)| !v.starts_with('=') && !n.is_empty() && n.trim().chars().all(|c| c.is_alphanumeric() || c == '_'))
}
