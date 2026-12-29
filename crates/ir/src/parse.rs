
use crate::*;
use dream_base::FxHashMap;

#[derive(Clone, PartialEq, Debug)]
enum Tok {
    Id(String),
    Func(String),
    Global(String),
    Int(i64),
    Hex(Vec<u8>),
    P(char),
    Arrow,
    Eof,
}

pub struct ParseError {
    pub line: usize,
    pub msg: String,
}
impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}
impl std::fmt::Debug for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}
type R<T> = Result<T, ParseError>;

fn lex(s: &str) -> R<Vec<(Tok, usize)>> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut line = 1;
    let mut out = vec![];
    let idc = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'.' || c == b'$';
    while i < b.len() {
        let c = b[i];
        match c {
            b'\n' => {
                line += 1;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => i += 1,
            b';' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'-' if b.get(i + 1) == Some(&b'>') => {
                out.push((Tok::Arrow, line));
                i += 2;
            }
            b'@' | b'$' => {
                i += 1;
                let n = if b.get(i) == Some(&b'"') {
                    let st = i + 1;
                    i += 1;
                    while i < b.len() && b[i] != b'"' {
                        i += if b[i] == b'\\' { 2 } else { 1 };
                    }
                    i += 1;
                    s[st..i - 1].replace("\\\"", "\"").replace("\\\\", "\\")
                } else {
                    let st = i;
                    while i < b.len() && idc(b[i]) {
                        i += 1;
                    }
                    s[st..i].into()
                };
                out.push((if c == b'@' { Tok::Func(n) } else { Tok::Global(n) }, line));
            }
            b'-' | b'0'..=b'9' => {
                let st = i;
                i += 1;
                let hexn = c == b'0' && b.get(i) == Some(&b'x');
                if hexn {
                    i += 1;
                }
                while i < b.len() && (b[i].is_ascii_digit() || hexn && b[i].is_ascii_hexdigit()) {
                    i += 1;
                }
                let t = &s[st..i];
                let v = if hexn { u64::from_str_radix(&t[2..], 16).map(|v| v as i64).ok() } else { t.parse().ok().or_else(|| t.parse::<u64>().ok().map(|v| v as i64)) };
                out.push((Tok::Int(v.ok_or_else(|| ParseError { line, msg: format!("bad number `{t}`") })?), line));
            }
            _ if idc(c) => {
                let st = i;
                while i < b.len() && idc(b[i]) {
                    i += 1;
                }
                let t = &s[st..i];
                let is_hex = t.starts_with('x') && t.len() % 2 == 1 && t[1..].bytes().all(|c| c.is_ascii_hexdigit());
                out.push(if is_hex {
                    (Tok::Hex((1..t.len()).step_by(2).map(|k| u8::from_str_radix(&t[k..k + 2], 16).unwrap()).collect()), line)
                } else {
                    (Tok::Id(t.into()), line)
                });
            }
            _ => {
                out.push((Tok::P(c as char), line));
                i += 1;
            }
        }
    }
    out.push((Tok::Eof, line));
    Ok(out)
}

struct P {
    t: Vec<(Tok, usize)>,
    i: usize,
    m: Module,
    funcs: FxHashMap<String, FuncId>,
    globals: FxHashMap<String, GlobalId>,
    vals: FxHashMap<String, Value>,
    blocks: FxHashMap<String, Block>,
}

pub fn parse_module(s: &str) -> R<Module> {
    let mut p = P { t: lex(s)?, i: 0, m: Module::default(), funcs: Default::default(), globals: Default::default(), vals: Default::default(), blocks: Default::default() };
    p.m.narrow = p.peek() == &Tok::Id("narrow".into());
    for k in 0..p.t.len() {
        match (&p.t[k].0, p.t.get(k + 1).map(|t| t.0.clone())) {
            (Tok::Id(w), Some(Tok::Func(n))) if w == "func" || w == "declare" => {
                if p.funcs.contains_key(&n) {
                    return Err(ParseError { line: p.t[k].1, msg: format!("duplicate function @{n}") });
                }
                let id = p.m.declare(n.clone(), Sig::default(), FuncAttrs::default());
                p.funcs.insert(n, id);
            }
            (Tok::Id(w), Some(Tok::Global(n))) if w == "global" && (k == 0 || p.t[k - 1].0 != Tok::P('=')) => {
                let id = p.m.globals.push(Global { name: n.clone(), ..Default::default() });
                p.globals.insert(n, id);
            }
            _ => {}
        }
    }
    let mut bodies = vec![];
    while p.peek() != &Tok::Eof {
        let w = p.id()?;
        match w.as_str() {
            "narrow" if p.i == 1 => {}
            "sig" => {
                p.int()?;
                let s = p.sig(None)?;
                p.m.sigs.push(s);
            }
            "global" => p.global()?,
            "func" | "declare" => {
                let n = p.func_name()?;
                let id = p.funcs[&n];
                let mut names = vec![];
                let sig = p.sig(if w == "func" { Some(&mut names) } else { None })?;
                let attrs = p.attrs()?;
                p.m.decls[id].sig = sig;
                p.m.decls[id].attrs = FuncAttrs { narrow: p.m.narrow, ..attrs };
                if w == "func" {
                    p.expect('{')?;
                    bodies.push((id, names, p.i));
                    while p.peek() != &Tok::P('}') {
                        if p.peek() == &Tok::Eof {
                            return p.err("unclosed function");
                        }
                        p.i += 1;
                    }
                    p.i += 1;
                }
            }
            "entry" => {
                let n = p.func_name()?;
                p.m.entry = Some(p.lookup_func(&n)?);
            }
            _ => return p.err(format!("unexpected `{w}`")),
        }
    }
    for (id, names, at) in bodies {
        p.i = at;
        let f = p.body(id, names)?;
        p.m.bodies[id] = Some(f);
    }
    Ok(p.m)
}

impl P {
    fn peek(&self) -> &Tok {
        &self.t[self.i].0
    }
    fn next(&mut self) -> Tok {
        let t = self.t[self.i].0.clone();
        if self.i + 1 < self.t.len() {
            self.i += 1;
        }
        t
    }
    fn err<T>(&self, m: impl Into<String>) -> R<T> {
        Err(ParseError { line: self.t[self.i.min(self.t.len() - 1)].1, msg: m.into() })
    }
    fn expect(&mut self, c: char) -> R<()> {
        if self.eat(c) { Ok(()) } else { self.err(format!("expected `{c}`, found {:?}", self.peek())) }
    }
    fn eat(&mut self, c: char) -> bool {
        let y = self.peek() == &Tok::P(c);
        if y {
            self.i += 1;
        }
        y
    }
    fn eat_id(&mut self, w: &str) -> bool {
        let y = matches!(self.peek(), Tok::Id(x) if x == w);
        if y {
            self.i += 1;
        }
        y
    }
    fn id(&mut self) -> R<String> {
        match self.next() {
            Tok::Id(s) => Ok(s),
            t => {
                self.i -= 1;
                self.err(format!("expected a word, found {t:?}"))
            }
        }
    }
    fn int(&mut self) -> R<i64> {
        match self.next() {
            Tok::Int(v) => Ok(v),
            t => {
                self.i -= 1;
                self.err(format!("expected a number, found {t:?}"))
            }
        }
    }
    fn hex(&mut self) -> R<Vec<u8>> {
        match self.next() {
            Tok::Hex(v) => Ok(v),
            Tok::Id(x) if x == "x" => Ok(vec![]),
            t => {
                self.i -= 1;
                self.err(format!("expected hex data, found {t:?}"))
            }
        }
    }
    fn func_name(&mut self) -> R<String> {
        match self.next() {
            Tok::Func(s) => Ok(s),
            _ => self.err("expected @name"),
        }
    }
    fn lookup_func(&self, n: &str) -> R<FuncId> {
        self.funcs.get(n).copied().map_or_else(|| self.err(format!("unknown function @{n}")), Ok)
    }
    fn parse_ty(&self, s: &str) -> R<Type> {
        let (b, lanes) = match s.split_once('x') {
            Some((b, n)) => (b, n.parse::<u32>().ok().filter(|n| n.is_power_of_two() && *n <= 64)),
            None => (s, Some(1)),
        };
        let k = Type::NAMES.iter().position(|x| *x == b);
        match (k, lanes) {
            (Some(k), Some(l)) => Ok(Type(k as u8).vec(l)),
            _ => self.err(format!("unknown type `{s}`")),
        }
    }
    fn ty(&mut self) -> R<Type> {
        let s = self.id()?;
        self.parse_ty(&s)
    }
    fn tys(&mut self) -> R<Vec<Type>> {
        if self.eat('(') {
            self.expect(')')?;
            return Ok(vec![]);
        }
        let mut v = vec![self.ty()?];
        while self.eat(',') {
            v.push(self.ty()?);
        }
        Ok(v)
    }
    fn align(&mut self) -> R<u8> {
        let v = self.int()?;
        if v > 0 && (v as u64).is_power_of_two() { Ok(v.trailing_zeros() as u8) } else { self.err("alignment must be a power of two") }
    }
    fn sig(&mut self, mut names: Option<&mut Vec<String>>) -> R<Sig> {
        let mut s = Sig::default();
        self.expect('(')?;
        while !self.eat(')') {
            if let Some(n) = names.as_deref_mut() {
                n.push(self.id()?);
                self.expect(':')?;
            }
            let mut p = Param::new(self.ty()?);
            loop {
                p.flags |= if self.eat_id("noalias") {
                    Param::NOALIAS
                } else if self.eat_id("readonly") {
                    Param::READONLY
                } else if self.eat_id("nonnull") {
                    Param::NONNULL
                } else if self.eat_id("ctx") {
                    Param::CTX
                } else if self.eat_id("unshared") {
                    Param::UNSHARED
                } else if self.eat_id("onstack") {
                    Param::ON_STACK
                } else if self.eat_id("resultaddress") {
                    Param::RESULT_ADDRESS
                } else if self.eat_id("vectorcount") {
                    Param::VECTOR_COUNT
                } else if self.eat_id("deref") {
                    p.deref = self.int()? as u32;
                    0
                } else if self.eat_id("floats") {
                    p.floats = self.int()? as u32;
                    0
                } else if self.eat_id("align") {
                    p.align_log2 = self.align()?;
                    0
                } else {
                    break;
                };
            }
            s.params.push(p);
            if !self.eat(',') {
                self.expect(')')?;
                break;
            }
        }
        if let Some(conv) = Conv::ALL.iter().find(|c| self.eat_id(c.name())) {
            s.conv = *conv;
        }
        if self.peek() == &Tok::Arrow {
            self.i += 1;
            s.rets = self.tys()?;
        }
        if self.eat_id("fails") {
            s.errs = Some(self.tys()?);
        }
        Ok(s)
    }
    fn attrs(&mut self) -> R<FuncAttrs> {
        let mut a = FuncAttrs::default();
        loop {
            if self.eat_id("inline") {
                a.inline = Inline::Always
            } else if self.eat_id("noinline") {
                a.inline = Inline::Never
            } else if self.eat_id("pure") {
                a.pure_ = true
            } else if self.eat_id("insists") {
                a.insists = true
            } else if self.eat_id("cold") {
                a.cold = true
            } else if self.eat_id("task") {
                a.task_entry = true
            } else if self.eat_id("ownstack") {
                a.own_stack = true
            } else if self.eat_id("newer") {
                a.newer = true
            } else if self.eat_id("scalar") {
                a.scalar = true
            } else if self.eat_id("small") {
                a.small = true
            } else if self.eat_id("export") {
                a.export = true
            } else if self.eat_id("apart") {
                a.is_told_apart = true
            } else if self.eat_id("block") {
                let Some(op) = BlockOp::ALL.iter().find(|o| self.eat_id(o.name())) else { return self.err("expected a block operation") };
                a.block = Some(*op)
            } else if self.eat_id("align") {
                a.align_log2 = self.align()?
            } else if self.eat_id("grows") {
                a.grows = self.int()? as u32
            } else if self.eat_id("law") {
                self.law(&mut a.laws)?
            } else {
                return Ok(a);
            }
        }
    }
    fn law(&mut self, l: &mut Laws) -> R<()> {
        if self.eat_id("identity") {
            let mut all = vec![];
            while matches!(self.peek(), Tok::Int(_) | Tok::P('-')) {
                all.push(self.int()?);
            }
            l.identity = Box::leak(all.into_boxed_slice());
            return Ok(());
        }
        if self.eat_id("name") {
            l.name = self.int()? as u32;
            return Ok(());
        }
        let Some((b, _)) = Laws::NAMES.into_iter().find(|n| self.eat_id(n.1)) else { return self.err("unknown law") };
        l.hold |= b;
        if self.eat_id("alike") {
            l.defined_alike |= b;
        }
        if b == Laws::UNDOES {
            l.undoes = self.int()? as u32;
        }
        Ok(())
    }
    fn global(&mut self) -> R<()> {
        let Tok::Global(n) = self.next() else { return self.err("expected $name") };
        let id = self.globals[&n];
        let mut g = Global { name: n, ..Default::default() };
        if self.eat_id("align") {
            g.align_log2 = self.align()?;
        }
        g.writable = self.eat_id("writable");
        g.data = self.hex()?;
        if self.eat_id("zero") {
            g.zeroed = self.int()? as u64;
        }
        while self.eat_id("reloc") {
            let off = self.int()? as u32;
            let s = match self.next() {
                Tok::Func(n) => Sym::Func(self.lookup_func(&n)?),
                Tok::Global(n) => match self.globals.get(&n) {
                    Some(g) => Sym::Global(*g),
                    None => return self.err(format!("unknown global ${n}")),
                },
                _ => return self.err("expected a symbol"),
            };
            self.expect('+')?;
            g.relocs.push((off, s, self.int()?));
        }
        self.m.globals[id] = g;
        Ok(())
    }

    fn body(&mut self, id: FuncId, names: Vec<String>) -> R<Function> {
        let mut f = Function { sig: self.m.decls[id].sig.clone(), attrs: self.m.decls[id].attrs, ..Default::default() };
        self.vals.clear();
        self.blocks.clear();
        let start = self.i;
        while self.peek() != &Tok::P('}') {
            if let Tok::Id(w) = self.peek().clone()
                && let Some(d) = w.strip_prefix('b')
                && !d.is_empty()
                && d.bytes().all(|c| c.is_ascii_digit())
                && self.is_label()
            {
                let b = f.add_block();
                if self.blocks.insert(w.clone(), b).is_some() {
                    return self.err(format!("duplicate block {w}"));
                }
            }
            self.i += 1;
        }
        self.i = start;
        if f.blocks.is_empty() {
            return self.err("function has no blocks");
        }
        for (n, p) in names.into_iter().zip(f.sig.params.clone()) {
            let v = f.add_param(Function::ENTRY, p.ty);
            self.vals.insert(n, v);
        }
        let mut slots: FxHashMap<String, Slot> = Default::default();
        loop {
            if self.eat_id("slot") {
                let n = self.id()?;
                let size = self.int()? as u32;
                let align_log2 = if self.eat_id("align") { self.align()? } else { 3 };
                let lent = self.eat_id("lent");
                let s = f.slots.push(SlotData { size, align_log2, lent });
                slots.insert(n, s);
            } else if matches!(self.peek(), Tok::Id(w) if w == "alias") {
                self.i += 1;
                self.id()?;
                if !self.eat_id("domain") {
                    return self.err("expected `domain`");
                }
                let d = self.int()? as u32;
                let a = f.add_alias(d);
                if self.eat_id("class") {
                    f.alias[a].class = self.int()? as u32;
                }
                if self.eat_id("depth") {
                    f.alias[a].depth = self.int()? as u32;
                }
                f.alias[a].owned = self.eat_id("owned");
                f.alias[a].mapped = self.eat_id("mapped");
                if self.eat_id("in") {
                    let p = self.id()?;
                    f.alias[a].parent = p.strip_prefix('a').and_then(|n| n.parse().ok()).map_or_else(|| self.err("expected aN"), |n| Ok(AliasId(n)))?;
                }
            } else {
                break;
            }
        }
        let mut cur = Block::NONE;
        let mut fix: Vec<(usize, String)> = vec![];
        while !self.eat('}') {
            if self.is_label() {
                let w = self.id()?;
                cur = self.blocks[&w];
                if self.eat('(') {
                    while !self.eat(')') {
                        let n = self.id()?;
                        self.expect(':')?;
                        let t = self.ty()?;
                        let v = f.add_param(cur, t);
                        self.vals.insert(n, v);
                        self.eat(',');
                    }
                }
                f.blocks[cur].cold = self.eat_id("cold");
                self.expect(':')?;
                continue;
            }
            if cur.is_none() {
                return self.err("instruction outside a block");
            }
            if f.blocks[cur].term != Term::None {
                return self.err("instruction after terminator");
            }
            self.stmt(&mut f, cur, &slots, &mut fix)?;
        }
        if !fix.is_empty() {
            let mut map: FxHashMap<Value, Value> = Default::default();
            for (ph, n) in &fix {
                let Some(v) = self.vals.get(n) else { return self.err(format!("undefined value {n}")) };
                map.insert(Value(*ph as u32 | 1 << 31), *v);
            }
            let sub = |v: Value| map.get(&v).copied().unwrap_or(v);
            for i in f.insts.ids() {
                f.map_operands(i, sub);
            }
            for b in f.blocks.ids() {
                f.map_term_operands(b, sub);
            }
        }
        Ok(f)
    }
    fn is_label(&self) -> bool {
        let Tok::Id(w) = self.peek() else { return false };
        if !w.starts_with('b') || self.i > 0 && matches!(&self.t[self.i - 1].0, Tok::P(',' | '(') ) {
            return false;
        }
        let mut j = self.i + 1;
        if self.t[j].0 == Tok::P('(') {
            while self.t[j].0 != Tok::P(')') {
                if self.t[j].0 == Tok::Eof {
                    return false;
                }
                j += 1;
            }
            j += 1;
        }
        if matches!(&self.t[j].0, Tok::Id(w) if w == "cold") {
            j += 1;
        }
        self.t[j].0 == Tok::P(':')
    }
    fn val(&mut self, fix: &mut Vec<(usize, String)>) -> R<Value> {
        let n = self.id()?;
        if let Some(v) = self.vals.get(&n) {
            return Ok(*v);
        }
        if !n.starts_with('v') {
            self.i -= 1;
            return self.err(format!("expected a value, found `{n}`"));
        }
        let ph = fix.len();
        fix.push((ph, n));
        Ok(Value(ph as u32 | 1 << 31))
    }
    fn val_list(&mut self, f: &mut Function, fix: &mut Vec<(usize, String)>) -> R<List<Value>> {
        self.expect('(')?;
        let mut v = vec![];
        while !self.eat(')') {
            v.push(self.val(fix)?);
            if !self.eat(',') {
                self.expect(')')?;
                break;
            }
        }
        Ok(f.vals.extend(v))
    }
    fn target(&mut self, f: &mut Function, fix: &mut Vec<(usize, String)>) -> R<Target> {
        let n = self.id()?;
        let Some(&block) = self.blocks.get(&n) else { return self.err(format!("unknown block {n}")) };
        let args = if self.peek() == &Tok::P('(') { self.val_list(f, fix)? } else { List::EMPTY };
        Ok(Target { block, args })
    }
    fn callee(&mut self, fix: &mut Vec<(usize, String)>) -> R<Callee> {
        if let Tok::Func(n) = self.peek().clone() {
            self.i += 1;
            return Ok(Callee::Func(self.lookup_func(&n)?));
        }
        let v = self.val(fix)?;
        self.expect(':')?;
        let s = self.id()?;
        match s.strip_prefix("sig").and_then(|n| n.parse().ok()) {
            Some(n) => Ok(Callee::Indirect(v, SigId(n))),
            None => self.err("expected sigN"),
        }
    }
    fn off(&mut self) -> R<i32> {
        if self.eat('+') { Ok(self.int()? as i32) } else { Ok(0) }
    }
    fn mem(&mut self, ty: Type) -> R<Mem> {
        let mut m = Mem::natural(ty);
        loop {
            if self.eat_id("align") {
                m.align_log2 = self.align()?;
            } else if self.eat_id("volatile") {
                m.flags |= Mem::VOLATILE;
            } else if self.eat_id("invariant") {
                m.flags |= Mem::INVARIANT;
            } else if self.eat_id("deref") {
                m.flags |= Mem::DEREF;
            } else if self.eat_id("nontemporal") {
                m.flags |= Mem::NONTEMPORAL;
            } else if self.eat_id("apart") {
                m.flags |= Mem::APART;
            } else if self.eat_id("ahead") {
                m.flags |= Mem::AHEAD;
            } else if self.eat_id("header") {
                m.flags |= Mem::HEADER;
            } else if self.eat_id("plain") {
                m.flags |= Mem::PLAIN;
            } else if self.eat_id("once") {
                m.flags |= Mem::ONCE;
            } else if self.eat_id("asks") {
                m.flags |= Mem::ASKS;
            } else if self.eat_id("alias") {
                let a = self.id()?;
                m.alias = a.strip_prefix('a').and_then(|n| n.parse().ok()).map_or_else(|| self.err("expected aN"), |n| Ok(AliasId(n)))?;
            } else {
                return Ok(m);
            }
        }
    }
    fn opt_align(&mut self) -> R<u8> {
        if self.eat_id("align") { self.align() } else { Ok(0) }
    }

    fn stmt(&mut self, f: &mut Function, b: Block, slots: &FxHashMap<String, Slot>, fix: &mut Vec<(usize, String)>) -> R<()> {
        let mut res = vec![];
        let save = self.i;
        while let Tok::Id(w) = self.peek().clone() {
            self.i += 1;
            res.push(w);
            if self.eat('=') {
                break;
            }
            if !self.eat(',') {
                res.clear();
                break;
            }
        }
        if res.is_empty() || self.t[self.i - 1].0 != Tok::P('=') {
            self.i = save;
            res.clear();
        }
        let op = self.id()?;
        if self.term(f, b, &op, fix)? {
            return Ok(());
        }
        let (h, t) = op.split_once('.').unwrap_or((&op, ""));
        macro_rules! v {
            () => {
                self.val(fix)?
            };
            (,) => {{
                self.expect(',')?;
                self.val(fix)?
            }};
        }
        macro_rules! sub {
            ($t:ty) => {
                match <$t>::from_name(t) {
                    Some(x) => x,
                    None => return self.err(format!("unknown mnemonic `{op}`")),
                }
            };
        }
        macro_rules! ord {
            () => {{
                let w = self.id()?;
                match Order::from_name(&w) {
                    Some(x) => x,
                    None => return self.err("expected a memory order"),
                }
            }};
        }
        use Inst::*;
        let inst = match h {
            "iconst" => {
                let ty = self.parse_ty(t)?;
                let v = self.int()?;
                let v = match ty.scalar_bits() {
                    1 => v & 1,
                    64 => v,
                    n => v << (64 - n) >> (64 - n),
                };
                Iconst(ty, v)
            }
            "fconst" => Fconst(self.parse_ty(t)?, self.int()? as u64),
            "vconst" => {
                let ty = self.parse_ty(t)?;
                let d = self.hex()?;
                if d.len() != ty.bytes() as usize {
                    return self.err("vconst size mismatch");
                }
                Vconst(ty, f.consts.push(d.into()))
            }
            "global" => {
                let Tok::Global(n) = self.next() else { return self.err("expected $name") };
                let Some(&g) = self.globals.get(&n) else { return self.err(format!("unknown global ${n}")) };
                GlobalAddr(g, self.off()?)
            }
            "funcaddr" => {
                let n = self.func_name()?;
                FuncAddr(self.lookup_func(&n)?)
            }
            "slotaddr" => {
                let n = self.id()?;
                let Some(&s) = slots.get(&n) else { return self.err(format!("unknown slot {n}")) };
                SlotAddr(s, self.off()?)
            }
            "threadptr" => ThreadPtr,
            "cmp" => Cmp(sub!(Cc), v!(), v!(,)),
            "fcmp" => Fcmp(sub!(Fcc), v!(), v!(,)),
            "select" => Select(v!(), v!(,), v!(,)),
            "fma" => Fma(v!(), v!(,), v!(,)),
            "ck" => Ck(sub!(CkOp), v!(), v!(,)),
            "ovf" => Ovf(sub!(CkOp), v!(), v!(,)),
            "mulwide" => MulWide(t == "s", v!(), v!(,)),
            "carry" => Carry(t == "sub", v!(), v!(,), v!(,)),
            "check" => {
                let c = sub!(TrapCode);
                Check(v!(), c)
            }
            "assume" => Assume(v!()),
            "valid" => {
                let (p, n) = (v!(), v!(,));
                let size = if self.eat('*') { self.int()? as u32 } else { 1 };
                Valid(p, n, size)
            }
            "addr" => {
                let base = v!();
                self.expect('+')?;
                if let Tok::Int(d) = *self.peek() {
                    self.i += 1;
                    Addr { base, index: Value::NONE, scale: 1, disp: d as i32 }
                } else {
                    let index = v!();
                    let scale = if self.eat('*') { self.int()? as u32 } else { 1 };
                    Addr { base, index, scale, disp: self.off()? }
                }
            }
            "load" => {
                let ty = self.parse_ty(t)?;
                Load(ty, v!(), self.off()?, self.mem(ty)?)
            }
            "store" => {
                let v = v!();
                let p = v!(,);
                let o = self.off()?;
                let ty = if v.0 >> 31 == 0 { f.ty(v) } else { Type::I8 };
                Store(v, p, o, self.mem(ty)?)
            }
            "maskload" => {
                let ty = self.parse_ty(t)?;
                MaskLoad(ty, v!(), v!(,), self.off()?, self.mem(ty)?)
            }
            "maskstore" => {
                let (v, k, p) = (v!(), v!(,), v!(,));
                let o = self.off()?;
                let ty = if v.0 >> 31 == 0 { f.ty(v) } else { Type::I8 };
                MaskStore(v, k, p, o, self.mem(ty)?)
            }
            "memcopy" => MemCopy(v!(), v!(,), v!(,), self.opt_align()?),
            "memmove" => MemMove(v!(), v!(,), v!(,), self.opt_align()?),
            "memset" => MemSet(v!(), v!(,), v!(,), self.opt_align()?),
            "memeq" => MemEq(v!(), v!(,), v!(,)),
            "memcmp" => MemCmp(v!(), v!(,), v!(,)),
            "call" => {
                let c = self.callee(fix)?;
                let a = self.val_list(f, fix)?;
                Call(c, a)
            }
            "splat" => Splat(self.parse_ty(t)?, v!()),
            "extract" => {
                let a = v!();
                self.expect(',')?;
                Extract(a, self.int()? as u8)
            }
            "insert" => {
                let (a, x) = (v!(), v!(,));
                self.expect(',')?;
                Insert(a, x, self.int()? as u8)
            }
            "shuffle" => {
                let (a, x) = (v!(), v!(,));
                self.expect(',')?;
                let m = self.hex()?;
                Shuffle(a, x, f.consts.push(m.into()))
            }
            "shufbytes" => ShuffleBytes(v!(), v!(,)),
            "reduce" => Reduce(sub!(RedOp), v!()),
            "digest" => Digest(sub!(DigestOp), v!(), v!(,)),
            "sha" => Sha(sub!(ShaOp), v!(), v!(,), v!(,)),
            "aload" => AtomicLoad(self.parse_ty(t)?, v!(), ord!()),
            "astore" => AtomicStore(v!(), v!(,), ord!()),
            "armw" => AtomicRmw(sub!(RmwOp), v!(), v!(,), ord!()),
            "cmpxchg" => CmpXchg(v!(), v!(,), v!(,), ord!()),
            "fence" => Fence(ord!()),
            "syscall" => Syscall(self.val_list(f, fix)?),
            "privileged" => {
                let op = sub!(PrivilegedOp);
                let n = self.int()?;
                Privileged(op, n as u32, v!(,), v!(,))
            }
            "prefetch" => Prefetch(v!()),
            "cyclecount" => CycleCount,
            "pause" => Pause,
            "blackbox" => BlackBox(v!()),
            "switchstack" => SwitchStack { save: v!(), to: v!(,), arg: v!(,), block: Value::NONE },
            "switchtask" => SwitchStack { save: v!(), to: v!(,), arg: v!(,), block: v!(,) },
            _ => {
                if let Some(o) = BinOp::from_name(&op) {
                    Bin(o, v!(), v!(,))
                } else if let Some(o) = UnOp::from_name(&op) {
                    Un(o, v!())
                } else if let Some(o) = CastOp::from_name(h) {
                    Cast(o, self.parse_ty(t)?, v!())
                } else {
                    self.i -= 1;
                    return self.err(format!("unknown instruction `{op}`"));
                }
            }
        };
        let mut fwd = false;
        f.operands(&inst, |v| fwd |= v.0 >> 31 == 1);
        let tys: Vec<Type> = match inst {
            Call(c, _) => {
                let s = self.m.callee_sig(c);
                if s.errs.is_some() {
                    return self.err("fallible callee needs `invoke`");
                }
                s.rets.clone()
            }
            Load(..) | MaskLoad(..) | MaskStore(..) | Cast(..) | Splat(..) | Addr { .. } | Store(..) => f.result_types(&inst).unwrap().as_slice().to_vec(),
            _ if fwd => return self.err("operand must be defined textually earlier (print blocks in RPO)"),
            _ => f.result_types(&inst).unwrap().as_slice().to_vec(),
        };
        if tys.len() != res.len() {
            return self.err(format!("`{op}` has {} results, {} named", tys.len(), res.len()));
        }
        let i = f.make_inst(inst, &tys, Span::NONE);
        f.blocks[b].insts.push(i);
        for (n, v) in res.into_iter().zip(f.insts[i].results()) {
            if self.vals.insert(n.clone(), v).is_some() {
                return self.err(format!("{n} defined twice"));
            }
        }
        Ok(())
    }
    fn term(&mut self, f: &mut Function, b: Block, op: &str, fix: &mut Vec<(usize, String)>) -> R<bool> {
        let t = match op {
            "jump" => Term::Jump(self.target(f, fix)?),
            "br" => {
                let cond = self.val(fix)?;
                self.expect(',')?;
                let then = self.target(f, fix)?;
                self.expect(',')?;
                let els = self.target(f, fix)?;
                let hint = if self.eat_id("likely") {
                    Hint::Likely
                } else if self.eat_id("unlikely") {
                    Hint::Unlikely
                } else {
                    Hint::None
                };
                Term::Br { cond, then, els, hint }
            }
            "switch" => {
                let val = self.val(fix)?;
                self.expect('[')?;
                let mut c = vec![];
                while !self.eat_id("else") {
                    let k = self.int()?;
                    self.expect(':')?;
                    c.push((k, self.target(f, fix)?));
                    self.expect(',')?;
                }
                let default = self.target(f, fix)?;
                self.expect(']')?;
                Term::Switch { val, cases: f.cases.extend(c), default }
            }
            "ret" | "fail" => {
                let mut v = vec![];
                if matches!(self.peek(), Tok::Id(w) if w.starts_with('v')) && !self.is_label() {
                    v.push(self.val(fix)?);
                    while self.eat(',') {
                        v.push(self.val(fix)?);
                    }
                }
                let l = f.vals.extend(v);
                if op == "ret" { Term::Ret(l) } else { Term::Fail(l) }
            }
            "invoke" => {
                let callee = self.callee(fix)?;
                let args = self.val_list(f, fix)?;
                if !self.eat_id("ok") {
                    return self.err("expected `ok`");
                }
                let ok = self.target(f, fix)?;
                if !self.eat_id("err") {
                    return self.err("expected `err`");
                }
                Term::Invoke { callee, args, ok, err: self.target(f, fix)? }
            }
            "tailcall" => {
                let c = self.callee(fix)?;
                Term::TailCall(c, self.val_list(f, fix)?)
            }
            "unreachable" => Term::Unreachable,
            _ => match op.strip_prefix("trap.").and_then(TrapCode::from_name) {
                Some(c) => Term::Trap(c),
                None => return Ok(false),
            },
        };
        f.blocks[b].term = t;
        Ok(true)
    }
}
