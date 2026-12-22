use std::fmt::{self, Display, Write as _};
use std::io::Write as _;

const REGISTERS: usize = 256;
const STACK_SLOTS: usize = 65536;
const DEEPEST: u32 = 5000;

#[derive(Clone, Copy, PartialEq)]
enum Kind { Number, Fraction, Text, Word, Symbol, End }

#[derive(Clone, Copy)]
struct Token<'a> { kind: Kind, text: &'a str, line: u32 }

enum SyntaxError {
    Unexpected { line: u32, found: String, wanted: String },
    OpenText { line: u32 },
    BadNumber { line: u32, text: String },
    UnknownName { line: u32, name: String },
    UnknownFunction { name: String },
    WrongCount { line: u32, name: String, takes: usize, given: usize },
    TooBig { line: u32, what: &'static str },
}
use SyntaxError::*;

enum Fault {
    NotNumbers { line: u32 },
    NotAList { line: u32 },
    OutOfRange { line: u32, index: i64, len: usize },
    DividedByZero { line: u32 },
    TooDeep { line: u32 },
}
use Fault::*;

#[derive(Clone, Copy)]
enum Value { Nothing, Truth(bool), Whole(i64), Real(f64), Text(u32), List(u32) }
use Value::{Nothing, Truth, Whole, Real};

#[derive(Clone, Copy)]
enum Op {
    LoadNothing { to: u8 },
    LoadTruth { to: u8, value: bool },
    LoadSmall { to: u8, value: i16 },
    LoadConstant { to: u8, index: u16 },
    Copy { to: u8, from: u8 },
    Add { to: u8, a: u8, b: u8 },
    AddSmall { to: u8, a: u8, by: i16 },
    Sub { to: u8, a: u8, b: u8 },
    Mul { to: u8, a: u8, b: u8 },
    Div { to: u8, a: u8, b: u8 },
    Rem { to: u8, a: u8, b: u8 },
    Negate { to: u8, a: u8 },
    Invert { to: u8, a: u8 },
    Same { to: u8, a: u8, b: u8 },
    Less { to: u8, a: u8, b: u8 },
    AtMost { to: u8, a: u8, b: u8 },
    Jump { by: i16 },
    JumpIf { a: u8, by: i16 },
    JumpUnless { a: u8, by: i16 },
    UnlessLess { a: u8, b: u8, by: i16 },
    UnlessAtMost { a: u8, b: u8, by: i16 },
    Call { base: u8, function: u16 },
    Return { a: u8 },
    NewList { to: u8, first: u8, count: u8 },
    Repeat { to: u8, value: u8, count: u8 },
    Get { to: u8, list: u8, at: u8 },
    Set { list: u8, at: u8, value: u8 },
    Length { to: u8, a: u8 },
    Append { list: u8, value: u8 },
    ToReal { to: u8, a: u8 },
    ToWhole { to: u8, a: u8 },
    Print { first: u8, count: u8 },
}
use Op::*;

struct Function<'a> { name: &'a str, parameters: usize, code: Vec<Op>, lines: Vec<u32>, defined: bool }

fn unseen(name: &str) -> Function<'_> {
    Function { name, parameters: usize::MAX, code: vec![], lines: vec![], defined: false }
}

struct Program<'a> { functions: Vec<Function<'a>>, constants: Vec<Value>, texts: Vec<&'a str> }

struct Lexer<'a> { source: &'a str, at: usize, line: u32 }

const PAIRS: [&str; 6] = ["==", "!=", "<=", ">=", "&&", "||"];

impl<'a> Lexer<'a> {
    fn next(&mut self) -> Result<Token<'a>, SyntaxError> {
        self.skip_blanks();
        let start = self.at;
        let line = self.line;
        let bytes = self.source.as_bytes();
        if start >= bytes.len() { return Ok(Token { kind: Kind::End, text: "the end", line }); }
        let first = bytes[start];
        if first.is_ascii_digit() {
            self.skip(|b| b.is_ascii_digit());
            if self.source[self.at..].starts_with('.') {
                self.at += 1;
                self.skip(|b| b.is_ascii_digit());
                return Ok(Token { kind: Kind::Fraction, text: &self.source[start..self.at], line });
            }
            return Ok(Token { kind: Kind::Number, text: &self.source[start..self.at], line });
        }
        if first.is_ascii_alphabetic() || first == b'_' {
            self.skip(|b| b.is_ascii_alphanumeric() || b == b'_');
            return Ok(Token { kind: Kind::Word, text: &self.source[start..self.at], line });
        }
        if first == b'"' {
            self.at += 1;
            self.skip(|b| b != b'"' && b != b'\n');
            if bytes.get(self.at) != Some(&b'"') { return Err(OpenText { line }); }
            self.at += 1;
            return Ok(Token { kind: Kind::Text, text: &self.source[start + 1..self.at - 1], line });
        }
        let rest = &self.source[start..];
        self.at += if PAIRS.iter().any(|p| rest.starts_with(p)) { 2 } else { rest.chars().next().map_or(1, |c| c.len_utf8()) };
        Ok(Token { kind: Kind::Symbol, text: &self.source[start..self.at], line })
    }
    fn skip(&mut self, wanted: impl Fn(u8) -> bool) {
        let b = self.source.as_bytes();
        while self.at < b.len() && wanted(b[self.at]) { self.at += 1; }
    }
    fn skip_blanks(&mut self) {
        while self.at < self.source.len() {
            match self.source.as_bytes()[self.at] {
                b'\n' => { self.line += 1; self.at += 1; }
                b' ' | b'\t' | b'\r' => self.at += 1,
                b'#' => self.skip(|b| b != b'\n'),
                _ => return,
            }
        }
    }
}

struct Local<'a> { name: &'a str, register: u8 }

struct Compiler<'a> {
    lexer: Lexer<'a>,
    token: Token<'a>,
    last: Token<'a>,
    functions: Vec<Function<'a>>,
    constants: Vec<Value>,
    texts: Vec<&'a str>,
    current: usize,
    locals: Vec<Local<'a>>,
    next: usize,
}

type Syntax<T> = Result<T, SyntaxError>;

fn compile(source: &str) -> Syntax<Program<'_>> {
    let none = Token { kind: Kind::End, text: "", line: 1 };
    let mut c = Compiler {
        lexer: Lexer { source, at: 0, line: 1 }, token: none, last: none, functions: vec![],
        constants: vec![], texts: vec![], current: 0, locals: vec![], next: 0,
    };
    c.advance()?;
    c.functions.push(Function { name: "main", parameters: 0, code: vec![], lines: vec![], defined: true });
    while c.token.kind != Kind::End { c.statement()?; }
    c.finish()?;
    for f in &c.functions {
        if !f.defined { return Err(UnknownFunction { name: f.name.to_string() }); }
    }
    Ok(Program { functions: c.functions, constants: c.constants, texts: c.texts })
}

impl<'a> Compiler<'a> {
    fn advance(&mut self) -> Syntax<Token<'a>> {
        self.last = self.token;
        self.token = self.lexer.next()?;
        Ok(self.last)
    }
    fn at(&self, text: &str) -> bool { self.token.text == text && self.token.kind != Kind::Text }
    fn eat(&mut self, text: &str) -> Syntax<bool> {
        if !self.at(text) { return Ok(false); }
        self.advance()?;
        Ok(true)
    }
    fn wanted<T>(&self, what: &str) -> Syntax<T> {
        Err(Unexpected { line: self.token.line, found: self.token.text.to_string(), wanted: what.to_string() })
    }
    fn need(&mut self, text: &str) -> Syntax<()> {
        if !self.eat(text)? { return self.wanted(text); }
        Ok(())
    }
    fn name(&mut self) -> Syntax<&'a str> {
        if self.token.kind != Kind::Word { return self.wanted("a name"); }
        Ok(self.advance()?.text)
    }
    fn emit(&mut self, op: Op) -> usize {
        let line = self.token.line;
        let f = &mut self.functions[self.current];
        f.code.push(op);
        f.lines.push(line);
        f.code.len() - 1
    }
    fn here(&self) -> usize { self.functions[self.current].code.len() }
    fn land(&mut self, jump: usize) -> Syntax<()> {
        let by = self.distance(jump, self.here())?;
        let code = &mut self.functions[self.current].code[jump];
        *code = match *code {
            Jump { .. } => Jump { by },
            JumpIf { a, .. } => JumpIf { a, by },
            JumpUnless { a, .. } => JumpUnless { a, by },
            UnlessLess { a, b, .. } => UnlessLess { a, b, by },
            UnlessAtMost { a, b, .. } => UnlessAtMost { a, b, by },
            other => other,
        };
        Ok(())
    }
    fn distance(&self, from: usize, to: usize) -> Syntax<i16> {
        let by = to as i64 - from as i64 - 1;
        i16::try_from(by).map_err(|_| TooBig { line: self.token.line, what: "a jump" })
    }
    fn register(&mut self) -> Syntax<u8> {
        if self.next >= REGISTERS { return Err(TooBig { line: self.token.line, what: "a function" }); }
        self.next += 1;
        Ok((self.next - 1) as u8)
    }
    fn target(&mut self, into: Option<u8>) -> Syntax<u8> {
        match into { Some(r) => Ok(r), None => self.register() }
    }
    fn find(&self, name: &str) -> Option<u8> {
        self.locals.iter().rev().find(|l| l.name == name).map(|l| l.register)
    }
    fn finish(&mut self) -> Syntax<()> {
        let r = self.register()?;
        self.emit(LoadNothing { to: r });
        self.emit(Return { a: r });
        Ok(())
    }
    fn constant(&mut self, value: Value) -> Syntax<u16> {
        if self.constants.len() > 65535 { return Err(TooBig { line: self.token.line, what: "the program" }); }
        self.constants.push(value);
        Ok((self.constants.len() - 1) as u16)
    }
    fn block(&mut self) -> Syntax<()> {
        self.need("{")?;
        let visible = self.locals.len();
        let next = self.next;
        while !self.eat("}")? {
            if self.token.kind == Kind::End { return self.wanted("}"); }
            self.statement()?;
        }
        self.locals.truncate(visible);
        self.next = next;
        Ok(())
    }
    fn statement(&mut self) -> Syntax<()> {
        let mark = self.next;
        if self.token.kind == Kind::Word {
            match self.token.text {
                "fn" => return self.function(),
                "let" => {
                    self.advance()?;
                    let name = self.name()?;
                    self.need("=")?;
                    let register = self.register()?;
                    self.expression(0, Some(register))?;
                    self.locals.push(Local { name, register });
                    return Ok(());
                }
                "if" => return self.condition(),
                "while" => return self.repeat(),
                "return" => {
                    self.advance()?;
                    let a = self.expression(0, None)?;
                    self.emit(Return { a });
                    self.next = mark;
                    return Ok(());
                }
                "print" => {
                    self.advance()?;
                    let (first, count) = self.arguments()?;
                    self.emit(Print { first, count: count as u8 });
                    self.next = mark;
                    return Ok(());
                }
                _ => {}
            }
        }
        let start = self.here();
        let left = self.expression(0, None)?;
        if self.eat("=")? { self.assign(left, start)?; }
        self.next = mark;
        Ok(())
    }
    fn assign(&mut self, left: u8, start: usize) -> Syntax<()> {
        if self.here() == start {
            self.expression(0, Some(left))?;
            return Ok(());
        }
        let f = &mut self.functions[self.current];
        let last = f.code.pop();
        f.lines.pop();
        if let Some(Get { list, at, .. }) = last {
            let value = self.expression(0, None)?;
            self.emit(Set { list, at, value });
            Ok(())
        } else {
            self.wanted("a variable or a list element before `=`")
        }
    }
    fn function(&mut self) -> Syntax<()> {
        self.advance()?;
        let line = self.token.line;
        let name = self.name()?;
        let id = self.function_named(name);
        if self.functions[id].defined {
            return Err(Unexpected { line, found: name.to_string(), wanted: "a new function name".to_string() });
        }
        let outer = (self.current, self.next);
        let outer_locals = std::mem::take(&mut self.locals);
        self.current = id;
        self.next = 0;
        self.need("(")?;
        while !self.eat(")")? {
            let parameter = self.name()?;
            let register = self.register()?;
            self.locals.push(Local { name: parameter, register });
            if !self.at(")") { self.need(",")?; }
        }
        let given = self.functions[id].parameters;
        if given != usize::MAX && given != self.locals.len() {
            return Err(WrongCount { line, name: name.to_string(), takes: self.locals.len(), given });
        }
        self.functions[id].parameters = self.locals.len();
        self.functions[id].defined = true;
        self.block()?;
        self.finish()?;
        self.current = outer.0;
        self.next = outer.1;
        self.locals = outer_locals;
        Ok(())
    }
    fn function_named(&mut self, name: &'a str) -> usize {
        self.functions.iter().position(|f| f.name == name).unwrap_or_else(|| {
            self.functions.push(unseen(name));
            self.functions.len() - 1
        })
    }
    fn branch(&mut self) -> Syntax<usize> {
        let mark = self.next;
        let a = self.expression(0, None)?;
        self.next = mark;
        let fused = match self.functions[self.current].code.last() {
            Some(&Less { to, a: x, b }) if to == a && to as usize >= mark => Some(UnlessLess { a: x, b, by: 0 }),
            Some(&AtMost { to, a: x, b }) if to == a && to as usize >= mark => Some(UnlessAtMost { a: x, b, by: 0 }),
            _ => None,
        };
        if let Some(op) = fused {
            let at = self.here() - 1;
            self.functions[self.current].code[at] = op;
            return Ok(at);
        }
        Ok(self.emit(JumpUnless { a, by: 0 }))
    }
    fn condition(&mut self) -> Syntax<()> {
        self.advance()?;
        let skip = self.branch()?;
        self.block()?;
        if self.eat("else")? {
            let over = self.emit(Jump { by: 0 });
            self.land(skip)?;
            if self.at("if") { self.condition()?; } else { self.block()?; }
            self.land(over)
        } else {
            self.land(skip)
        }
    }
    fn repeat(&mut self) -> Syntax<()> {
        self.advance()?;
        let top = self.here();
        let leave = self.branch()?;
        self.block()?;
        let by = self.distance(self.here(), top)?;
        self.emit(Jump { by });
        self.land(leave)
    }
    fn arguments(&mut self) -> Syntax<(u8, usize)> {
        self.need("(")?;
        let first = self.next;
        let mut count = 0;
        while !self.eat(")")? {
            let r = self.register()?;
            self.expression(0, Some(r))?;
            count += 1;
            if !self.at(")") { self.need(",")?; }
        }
        Ok((first.min(REGISTERS - 1) as u8, count))
    }
    fn expression(&mut self, lowest: u8, into: Option<u8>) -> Syntax<u8> {
        let mark = self.next;
        let mut left = self.operand(None)?;
        loop {
            let level = strength(self.token);
            if level == 0 || level <= lowest { break; }
            let op = self.advance()?.text;
            left = if op == "&&" || op == "||" { self.shortcut(left, op, level, mark)? } else { self.binary(left, op, level, mark)? };
        }
        self.settle(left, into, mark)
    }
    fn settle(&mut self, from: u8, into: Option<u8>, mark: usize) -> Syntax<u8> {
        let Some(to) = into else {
            if from as usize >= mark { self.next = from as usize + 1; }
            return Ok(from);
        };
        self.next = mark;
        if from == to { return Ok(to); }
        if from as usize >= mark {
            if let Some(last) = self.functions[self.current].code.last_mut() {
                if let Some(op) = retarget(*last, from, to) {
                    *last = op;
                    return Ok(to);
                }
            }
        }
        self.emit(Copy { to, from });
        Ok(to)
    }
    fn shortcut(&mut self, left: u8, op: &str, level: u8, mark: usize) -> Syntax<u8> {
        self.next = mark;
        let to = self.register()?;
        if left != to { self.emit(Copy { to, from: left }); }
        let skip = self.emit(if op == "&&" { JumpUnless { a: to, by: 0 } } else { JumpIf { a: to, by: 0 } });
        let right = self.expression(level, None)?;
        if right != to { self.emit(Copy { to, from: right }); }
        self.land(skip)?;
        self.next = mark + 1;
        Ok(to)
    }
    fn binary(&mut self, a: u8, op: &str, level: u8, mark: usize) -> Syntax<u8> {
        let b = self.expression(level, None)?;
        self.next = mark;
        let to = self.register()?;
        if (op == "+" || op == "-") && b as usize >= mark {
            let f = &mut self.functions[self.current];
            if let Some(&LoadSmall { to: r, value }) = f.code.last() {
                if r == b && value > -32768 {
                    f.code.pop();
                    f.lines.pop();
                    self.emit(AddSmall { to, a, by: if op == "+" { value } else { -value } });
                    return Ok(to);
                }
            }
        }
        self.emit(match op {
            "+" => Add { to, a, b },
            "-" => Sub { to, a, b },
            "*" => Mul { to, a, b },
            "/" => Div { to, a, b },
            "%" => Rem { to, a, b },
            "<" => Less { to, a, b },
            ">" => Less { to, a: b, b: a },
            "<=" => AtMost { to, a, b },
            ">=" => AtMost { to, a: b, b: a },
            _ => Same { to, a, b },
        });
        if op == "!=" { self.emit(Invert { to, a: to }); }
        Ok(to)
    }
    fn operand(&mut self, into: Option<u8>) -> Syntax<u8> {
        let mut value = self.primary(into)?;
        while self.eat("[")? {
            let at = self.expression(0, None)?;
            self.need("]")?;
            let to = self.register()?;
            self.emit(Get { to, list: value, at });
            value = to;
        }
        Ok(value)
    }
    fn primary(&mut self, into: Option<u8>) -> Syntax<u8> {
        let token = self.advance()?;
        let line = token.line;
        match token.kind {
            Kind::Number => {
                let value: i64 = token.text.parse().map_err(|_| BadNumber { line, text: token.text.to_string() })?;
                let to = self.target(into)?;
                if value <= 32767 {
                    self.emit(LoadSmall { to, value: value as i16 });
                } else {
                    let index = self.constant(Whole(value))?;
                    self.emit(LoadConstant { to, index });
                }
                Ok(to)
            }
            Kind::Fraction => {
                let value: f64 = token.text.parse().map_err(|_| BadNumber { line, text: token.text.to_string() })?;
                let index = self.constant(Real(value))?;
                let to = self.target(into)?;
                self.emit(LoadConstant { to, index });
                Ok(to)
            }
            Kind::Text => {
                self.texts.push(token.text);
                let index = self.constant(Value::Text((self.texts.len() - 1) as u32))?;
                let to = self.target(into)?;
                self.emit(LoadConstant { to, index });
                Ok(to)
            }
            Kind::Word => self.word(into),
            Kind::Symbol => match token.text {
                "(" => {
                    let value = self.expression(0, into)?;
                    self.need(")")?;
                    Ok(value)
                }
                "-" => {
                    let a = self.operand(None)?;
                    let to = self.target(into)?;
                    self.emit(Negate { to, a });
                    Ok(to)
                }
                "!" => {
                    let a = self.operand(None)?;
                    let to = self.target(into)?;
                    self.emit(Invert { to, a });
                    Ok(to)
                }
                "[" => self.list(into),
                found => Err(Unexpected { line, found: found.to_string(), wanted: "a value".to_string() }),
            },
            Kind::End => Err(Unexpected { line, found: token.text.to_string(), wanted: "a value".to_string() }),
        }
    }
    fn list(&mut self, into: Option<u8>) -> Syntax<u8> {
        let to = self.target(into)?;
        let mark = self.next;
        let first = self.next;
        let mut count = 0;
        while !self.eat("]")? {
            let r = self.register()?;
            self.expression(0, Some(r))?;
            count += 1;
            if count == 1 && self.eat(";")? {
                let times = self.expression(0, None)?;
                self.need("]")?;
                self.emit(Repeat { to, value: r, count: times });
                self.next = mark;
                return Ok(to);
            }
            if !self.at("]") { self.need(",")?; }
        }
        self.emit(NewList { to, first: first.min(REGISTERS - 1) as u8, count: count as u8 });
        self.next = mark;
        Ok(to)
    }
    fn word(&mut self, into: Option<u8>) -> Syntax<u8> {
        let name = self.last.text;
        let line = self.last.line;
        if self.at("(") {
            let mark = self.next;
            let (base, count) = self.arguments()?;
            self.next = mark;
            let to = self.register()?;
            let simple = |wanted: usize, op: Op| {
                if count != wanted { return Err(WrongCount { line, name: name.to_string(), takes: wanted, given: count }); }
                Ok(op)
            };
            let op = match name {
                "len" => simple(1, Length { to, a: base })?,
                "real" => simple(1, ToReal { to, a: base })?,
                "whole" => simple(1, ToWhole { to, a: base })?,
                "push" => simple(2, Append { list: base, value: (base as usize + 1) as u8 })?,
                _ => {
                    let id = self.function_named(name);
                    let takes = self.functions[id].parameters;
                    if takes == usize::MAX { self.functions[id].parameters = count; }
                    if takes != usize::MAX && takes != count {
                        return Err(WrongCount { line, name: name.to_string(), takes, given: count });
                    }
                    if id > 65535 { return Err(TooBig { line, what: "the program" }); }
                    Call { base, function: id as u16 }
                }
            };
            self.emit(op);
            return Ok(to);
        }
        if let Some(register) = self.find(name) { return Ok(register); }
        let to = self.target(into)?;
        self.emit(match name {
            "true" => LoadTruth { to, value: true },
            "false" => LoadTruth { to, value: false },
            "nothing" => LoadNothing { to },
            _ => return Err(UnknownName { line, name: name.to_string() }),
        });
        Ok(to)
    }
}

fn strength(token: Token) -> u8 {
    if token.kind != Kind::Symbol { return 0; }
    match token.text {
        "||" => 1,
        "&&" => 2,
        "==" | "!=" => 3,
        "<" | ">" | "<=" | ">=" => 4,
        "+" | "-" => 5,
        "*" | "/" | "%" => 6,
        _ => 0,
    }
}

fn retarget(op: Op, from: u8, into: u8) -> Option<Op> {
    match op {
        LoadNothing { to } if to == from => Some(LoadNothing { to: into }),
        LoadTruth { to, value } if to == from => Some(LoadTruth { to: into, value }),
        LoadSmall { to, value } if to == from => Some(LoadSmall { to: into, value }),
        LoadConstant { to, index } if to == from => Some(LoadConstant { to: into, index }),
        Add { to, a, b } if to == from => Some(Add { to: into, a, b }),
        AddSmall { to, a, by } if to == from => Some(AddSmall { to: into, a, by }),
        Sub { to, a, b } if to == from => Some(Sub { to: into, a, b }),
        Mul { to, a, b } if to == from => Some(Mul { to: into, a, b }),
        Div { to, a, b } if to == from => Some(Div { to: into, a, b }),
        Rem { to, a, b } if to == from => Some(Rem { to: into, a, b }),
        Get { to, list, at } if to == from => Some(Get { to: into, list, at }),
        _ => None,
    }
}

struct Machine<'a> { program: Program<'a>, lists: Vec<Vec<Value>>, texts: Vec<String>, depth: u32, out: std::io::StdoutLock<'static> }

#[derive(Clone, Copy)]
enum Arithmetic { Plus, Minus, Times, Over, Modulo }
use Arithmetic::*;

type Run<T> = Result<T, Fault>;

fn calculate(how: Arithmetic, a: Value, b: Value, line: u32) -> Run<Value> {
    Ok(match (a, b) {
        (Whole(x), Whole(y)) => match how {
            Plus => Whole(x.wrapping_add(y)),
            Minus => Whole(x.wrapping_sub(y)),
            Times => Whole(x.wrapping_mul(y)),
            Over | Modulo if y == 0 => return Err(DividedByZero { line }),
            Over => Whole(x.wrapping_div(y)),
            Modulo => Whole(x.wrapping_rem(y)),
        },
        _ => {
            let x = to_real(a).ok_or(NotNumbers { line })?;
            let y = to_real(b).ok_or(NotNumbers { line })?;
            match how {
                Plus => Real(x + y),
                Minus => Real(x - y),
                Times => Real(x * y),
                Over => Real(x / y),
                Modulo => return Err(NotNumbers { line }),
            }
        }
    })
}

fn to_real(v: Value) -> Option<f64> {
    match v { Whole(x) => Some(x as f64), Real(x) => Some(x), _ => None }
}

#[inline]
fn is_true(v: Value) -> bool {
    match v { Nothing => false, Truth(b) => b, _ => true }
}

#[inline]
fn less(a: Value, b: Value, line: u32) -> Run<bool> {
    if let (Whole(x), Whole(y)) = (a, b) { return Ok(x < y); }
    Ok(to_real(a).ok_or(NotNumbers { line })? < to_real(b).ok_or(NotNumbers { line })?)
}

#[inline]
fn at_most(a: Value, b: Value, line: u32) -> Run<bool> {
    if let (Whole(x), Whole(y)) = (a, b) { return Ok(x <= y); }
    Ok(to_real(a).ok_or(NotNumbers { line })? <= to_real(b).ok_or(NotNumbers { line })?)
}

#[inline]
fn target_of(pc: usize, by: i16) -> usize { (pc as i64 + by as i64) as usize }

impl<'a> Machine<'a> {
    fn new(program: Program<'a>) -> Machine<'a> {
        let texts = program.texts.iter().map(|t| t.to_string()).collect();
        Machine { program, lists: vec![], texts, depth: 0, out: std::io::stdout().lock() }
    }
    fn start(&mut self) -> Run<()> {
        let mut stack = vec![Nothing; STACK_SLOTS];
        self.run(0, &mut stack).map(|_| ())
    }
    fn run(&mut self, id: usize, slots: &mut [Value]) -> Run<Value> {
        assert!(slots.len() >= REGISTERS);
        let mut pc = 0;
        loop {
            let op = self.program.functions[id].code[pc];
            pc += 1;
            match op {
                LoadNothing { to } => slots[to as usize] = Nothing,
                LoadTruth { to, value } => slots[to as usize] = Truth(value),
                LoadSmall { to, value } => slots[to as usize] = Whole(value as i64),
                LoadConstant { to, index } => slots[to as usize] = self.program.constants[index as usize],
                Copy { to, from } => slots[to as usize] = slots[from as usize],
                Add { to, a, b } => {
                    let x = slots[a as usize];
                    let y = slots[b as usize];
                    slots[to as usize] = if let (Whole(i), Whole(j)) = (x, y) { Whole(i.wrapping_add(j)) } else { self.add(x, y, self.line(id, pc))? };
                }
                AddSmall { to, a, by } => {
                    let x = slots[a as usize];
                    slots[to as usize] = if let Whole(i) = x { Whole(i.wrapping_add(by as i64)) } else { self.add(x, Whole(by as i64), self.line(id, pc))? };
                }
                Sub { to, a, b } => slots[to as usize] = calculate(Minus, slots[a as usize], slots[b as usize], self.line(id, pc))?,
                Mul { to, a, b } => slots[to as usize] = calculate(Times, slots[a as usize], slots[b as usize], self.line(id, pc))?,
                Div { to, a, b } => slots[to as usize] = calculate(Over, slots[a as usize], slots[b as usize], self.line(id, pc))?,
                Rem { to, a, b } => slots[to as usize] = calculate(Modulo, slots[a as usize], slots[b as usize], self.line(id, pc))?,
                Negate { to, a } => slots[to as usize] = calculate(Minus, Whole(0), slots[a as usize], self.line(id, pc))?,
                Invert { to, a } => slots[to as usize] = Truth(!is_true(slots[a as usize])),
                Same { to, a, b } => slots[to as usize] = Truth(self.same(slots[a as usize], slots[b as usize])),
                Less { to, a, b } => slots[to as usize] = Truth(less(slots[a as usize], slots[b as usize], self.line(id, pc))?),
                AtMost { to, a, b } => slots[to as usize] = Truth(at_most(slots[a as usize], slots[b as usize], self.line(id, pc))?),
                Jump { by } => pc = target_of(pc, by),
                JumpIf { a, by } => if is_true(slots[a as usize]) { pc = target_of(pc, by); },
                JumpUnless { a, by } => if !is_true(slots[a as usize]) { pc = target_of(pc, by); },
                UnlessLess { a, b, by } => if !less(slots[a as usize], slots[b as usize], self.line(id, pc))? { pc = target_of(pc, by); },
                UnlessAtMost { a, b, by } => if !at_most(slots[a as usize], slots[b as usize], self.line(id, pc))? { pc = target_of(pc, by); },
                Call { base, function } => {
                    let rest = slots.len() - base as usize;
                    if self.depth >= DEEPEST || rest < REGISTERS { return Err(TooDeep { line: self.line(id, pc) }); }
                    self.depth += 1;
                    let value = self.run(function as usize, &mut slots[base as usize..])?;
                    self.depth -= 1;
                    slots[base as usize] = value;
                }
                Return { a } => return Ok(slots[a as usize]),
                NewList { to, first, count } => {
                    let from = first as usize;
                    self.lists.push(slots[from..(from + count as usize).min(REGISTERS)].to_vec());
                    slots[to as usize] = Value::List((self.lists.len() - 1) as u32);
                }
                Repeat { to, value, count } => {
                    let line = self.line(id, pc);
                    let Whole(n) = slots[count as usize] else { return Err(NotNumbers { line }) };
                    if n < 0 { return Err(OutOfRange { line, index: n, len: 0 }); }
                    self.lists.push(vec![slots[value as usize]; n as usize]);
                    slots[to as usize] = Value::List((self.lists.len() - 1) as u32);
                }
                Get { to, list, at } => {
                    let (l, i) = self.element(slots[list as usize], slots[at as usize], self.line(id, pc))?;
                    slots[to as usize] = self.lists[l][i];
                }
                Set { list, at, value } => {
                    let (l, i) = self.element(slots[list as usize], slots[at as usize], self.line(id, pc))?;
                    self.lists[l][i] = slots[value as usize];
                }
                Length { to, a } => slots[to as usize] = match slots[a as usize] {
                    Value::List(l) => Whole(self.lists[l as usize].len() as i64),
                    Value::Text(t) => Whole(self.texts[t as usize].len() as i64),
                    _ => return Err(NotAList { line: self.line(id, pc) }),
                },
                Append { list, value } => {
                    let Value::List(l) = slots[list as usize] else { return Err(NotAList { line: self.line(id, pc) }) };
                    self.lists[l as usize].push(slots[value as usize]);
                }
                ToReal { to, a } => slots[to as usize] = Real(to_real(slots[a as usize]).ok_or(NotNumbers { line: self.line(id, pc) })?),
                ToWhole { to, a } => slots[to as usize] = Whole(to_real(slots[a as usize]).ok_or(NotNumbers { line: self.line(id, pc) })? as i64),
                Print { first, count } => {
                    let mut line = String::new();
                    for k in 0..count as usize {
                        if k > 0 { line.push(' '); }
                        let at = first as usize + k;
                        if at < REGISTERS { self.show(slots[at], &mut line, 0); }
                    }
                    let _ = writeln!(self.out, "{line}");
                }
            }
        }
    }
    fn line(&self, id: usize, pc: usize) -> u32 { self.program.functions[id].lines[pc - 1] }
    fn add(&mut self, a: Value, b: Value, line: u32) -> Run<Value> {
        if matches!(a, Value::Text(_)) || matches!(b, Value::Text(_)) {
            let mut joined = String::new();
            self.show(a, &mut joined, 0);
            self.show(b, &mut joined, 0);
            self.texts.push(joined);
            return Ok(Value::Text((self.texts.len() - 1) as u32));
        }
        calculate(Plus, a, b, line)
    }
    #[inline]
    fn element(&self, list: Value, at: Value, line: u32) -> Run<(usize, usize)> {
        let Value::List(l) = list else { return Err(NotAList { line }) };
        let Whole(i) = at else { return Err(NotNumbers { line }) };
        let len = self.lists[l as usize].len();
        if i < 0 || i as usize >= len { return Err(OutOfRange { line, index: i, len }); }
        Ok((l as usize, i as usize))
    }
    fn same(&self, a: Value, b: Value) -> bool {
        match (a, b) {
            (Nothing, Nothing) => true,
            (Truth(x), Truth(y)) => x == y,
            (Value::Text(x), Value::Text(y)) => self.texts[x as usize] == self.texts[y as usize],
            (Value::List(x), Value::List(y)) => x == y,
            _ => if let (Some(x), Some(y)) = (to_real(a), to_real(b)) { x == y } else { false },
        }
    }
    fn show(&self, value: Value, out: &mut String, depth: u32) {
        match value {
            Nothing => out.push_str("nothing"),
            Truth(b) => { let _ = write!(out, "{b}"); }
            Whole(x) => { let _ = write!(out, "{x}"); }
            Real(x) => { let _ = write!(out, "{x}"); }
            Value::Text(t) => out.push_str(&self.texts[t as usize]),
            Value::List(_) if depth > 4 => out.push_str("[..]"),
            Value::List(l) => {
                out.push('[');
                for (i, x) in self.lists[l as usize].iter().enumerate() {
                    if i > 0 { out.push_str(", "); }
                    self.show(*x, out, depth + 1);
                }
                out.push(']');
            }
        }
    }
}

impl Display for SyntaxError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Unexpected { line, found, wanted } => write!(f, "line {line}: found `{found}` instead of {wanted}"),
            OpenText { line } => write!(f, "line {line}: the text does not end"),
            BadNumber { line, text } => write!(f, "line {line}: `{text}` is too large"),
            UnknownName { line, name } => write!(f, "line {line}: there is no variable `{name}`"),
            UnknownFunction { name } => write!(f, "there is no function `{name}`"),
            WrongCount { line, name, takes, given } => write!(f, "line {line}: `{name}` takes {takes} arguments, not {given}"),
            TooBig { line, what } => write!(f, "line {line}: {what} is too big"),
        }
    }
}

impl Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            NotNumbers { line } => write!(f, "line {line}: this needs numbers"),
            NotAList { line } => write!(f, "line {line}: this needs a list"),
            OutOfRange { line, index, len } => write!(f, "line {line}: index {index} in a list of {len}"),
            DividedByZero { line } => write!(f, "line {line}: division by zero"),
            TooDeep { line } => write!(f, "line {line}: calls are nested too deeply"),
        }
    }
}

fn execute(source: &str) -> Result<(), String> {
    let program = compile(source).map_err(|e| e.to_string())?;
    Machine::new(program).start().map_err(|e| e.to_string())
}

fn main() {
    let path = std::env::args().nth(1).expect("a path");
    let source = std::fs::read_to_string(&path).expect("a file");
    if let Err(e) = execute(&source) { println!("{path}: {e}"); }
}
