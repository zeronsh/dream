use std::cmp::{max, min, Ordering};
use std::fmt;
use std::fmt::Write as _;
use std::io::Write as _;

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Whole,
    Real,
    Text,
    Day,
    Truth,
}

#[derive(Clone, Copy)]
struct Span {
    at: u32,
    len: u32,
}

const EMPTY: Span = Span { at: 0, len: 0 };

struct Texts<'a> {
    base: &'a str,
    own: String,
}

impl Texts<'_> {
    fn get(&self, s: Span) -> &str {
        let at = s.at as usize;
        if at < self.base.len() { &self.base[at..][..s.len as usize] } else { &self.own[at - self.base.len()..][..s.len as usize] }
    }
    fn add(&mut self, text: &str) -> Span {
        let at = self.base.len() + self.own.len();
        self.own.push_str(text);
        Span { at: at as u32, len: text.len() as u32 }
    }
    fn same(&self, a: Span, b: Span) -> bool {
        a.len == b.len && (a.at == b.at || self.get(a) == self.get(b))
    }
    fn is(&self, a: Span, text: &str) -> bool {
        self.get(a) == text
    }
    fn string(&self, a: Span) -> String {
        self.get(a).to_string()
    }
}

#[derive(Clone, Copy)]
enum Value {
    Null,
    Whole(i64),
    Real(f64),
    Text(Span),
    Day(i32),
    Truth(bool),
}

enum SqlError {
    Unexpected { at: usize, found: String, wanted: String },
    OpenText { at: usize },
    BadNumber { at: usize, text: String },
    BadDate { text: String },
    UnknownTable { name: String },
    UnknownColumn { name: String },
    Ambiguous { name: String },
    UnknownFunction { name: String },
    WrongKinds { what: String },
    WrongCount { what: String, takes: usize, given: usize },
    Misplaced { what: String },
    Taken { name: String },
}
use SqlError::*;

type Res<T> = Result<T, SqlError>;

fn wrong_kinds<T>(what: &str) -> Res<T> {
    Err(WrongKinds { what: what.to_string() })
}

impl fmt::Display for SqlError {
    fn fmt(&self, out: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Unexpected { at, found, wanted } => write!(out, "at {at}: expected {wanted}, found {found}"),
            OpenText { at } => write!(out, "at {at}: this text has no end"),
            BadNumber { at, text } => write!(out, "at {at}: {text} is not a number"),
            BadDate { text } => write!(out, "{text} is not a date"),
            UnknownTable { name } => write!(out, "there is no table {name}"),
            UnknownColumn { name } => write!(out, "there is no column {name}"),
            Ambiguous { name } => write!(out, "{name} is a column of several tables"),
            UnknownFunction { name } => write!(out, "there is no function {name}"),
            WrongKinds { what } => write!(out, "{what} does not fit its operands"),
            WrongCount { what, takes, given } => write!(out, "{what} takes {takes} values, {given} given"),
            Misplaced { what } => write!(out, "{what} cannot stand here"),
            Taken { name } => write!(out, "{name} exists already"),
        }
    }
}

fn day_of(year: i64, month: i64, day: i64) -> i32 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = (if y >= 0 { y } else { y - 399 }) / 400;
    let of_era = y - era * 400;
    let shifted = if month > 2 { month - 3 } else { month + 9 };
    let of_year = (153 * shifted + 2) / 5 + day - 1;
    let total = of_era * 365 + of_era / 4 - of_era / 100 + of_year;
    (era * 146097 + total - 719468) as i32
}

fn date_of(days: i32) -> (i64, i64, i64) {
    let z = days as i64 + 719468;
    let era = (if z >= 0 { z } else { z - 146096 }) / 146097;
    let of_era = z - era * 146097;
    let year = (of_era - of_era / 1460 + of_era / 36524 - of_era / 146096) / 365;
    let of_year = of_era - (365 * year + year / 4 - year / 100);
    let shifted = (5 * of_year + 2) / 153;
    let day = of_year - (153 * shifted + 2) / 5 + 1;
    let month = if shifted < 10 { shifted + 3 } else { shifted - 9 };
    (year + era * 400 + (if month <= 2 { 1 } else { 0 }), month, day)
}

fn parse_date(text: &str) -> Option<i32> {
    if text.len() != 10 {
        return None;
    }
    let (year, rest) = text.split_once('-')?;
    let (month, day) = rest.split_once('-')?;
    let (y, m, d): (i64, i64, i64) = (year.parse().ok()?, month.parse().ok()?, day.parse().ok()?);
    if !(1..=12).contains(&m) || !(1..=31).contains(&d) {
        return None;
    }
    Some(day_of(y, m, d))
}

impl Value {
    fn kind(self) -> Option<Kind> {
        match self {
            Value::Null => None,
            Value::Whole(_) => Some(Kind::Whole),
            Value::Real(_) => Some(Kind::Real),
            Value::Text(_) => Some(Kind::Text),
            Value::Day(_) => Some(Kind::Day),
            Value::Truth(_) => Some(Kind::Truth),
        }
    }
    fn is_null(self) -> bool {
        matches!(self, Value::Null)
    }
    fn real(self) -> f64 {
        match self {
            Value::Whole(x) => x as f64,
            Value::Real(x) => x,
            _ => 0.0,
        }
    }
    fn key(self) -> Option<i64> {
        match self {
            Value::Whole(x) => Some(x),
            Value::Day(x) => Some(x as i64),
            _ => None,
        }
    }
    fn rank(self) -> u32 {
        match self {
            Value::Null => 0,
            Value::Truth(_) => 1,
            Value::Whole(_) => 2,
            Value::Real(_) => 2,
            Value::Day(_) => 3,
            Value::Text(_) => 4,
        }
    }
    fn order(self, other: Value, texts: &Texts) -> Ordering {
        match (self, other) {
            (Value::Whole(a), Value::Whole(b)) => a.cmp(&b),
            (Value::Text(a), Value::Text(b)) => {
                if a.at == b.at && a.len == b.len {
                    Ordering::Equal
                } else {
                    texts.get(a).cmp(texts.get(b))
                }
            }
            (Value::Day(a), Value::Day(b)) => a.cmp(&b),
            (Value::Truth(a), Value::Truth(b)) => (a as u32).cmp(&(b as u32)),
            (a, b) if a.rank() == 2 && b.rank() == 2 => {
                let (x, y) = (a.real(), b.real());
                if x < y {
                    Ordering::Less
                } else if x > y {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            }
            (a, b) => a.rank().cmp(&b.rank()),
        }
    }
    fn same(self, other: Value, texts: &Texts) -> bool {
        self.order(other, texts) == Ordering::Equal
    }
    fn hash(self, texts: &Texts) -> u64 {
        match self {
            Value::Null => 0x9e37_79b9,
            Value::Whole(x) => mixed(x as u64),
            Value::Real(x) => {
                if x == x.floor() && x.abs() < 1e15 {
                    mixed(x as i64 as u64)
                } else {
                    mixed(x.to_bits())
                }
            }
            Value::Day(x) => mixed(x as u64 ^ 0x5555_0000_0000),
            Value::Truth(x) => mixed(x as u64 ^ 0x7777_0000_0000),
            Value::Text(x) => hash_text(texts.get(x)),
        }
    }
    fn show(self, texts: &Texts, out: &mut String) {
        match self {
            Value::Null => out.push_str("null"),
            Value::Whole(x) => _ = write!(out, "{x}"),
            Value::Real(x) => _ = write!(out, "{x:.2}"),
            Value::Text(x) => out.push_str(texts.get(x)),
            Value::Truth(x) => out.push_str(if x { "true" } else { "false" }),
            Value::Day(x) => {
                let (y, m, d) = date_of(x);
                _ = write!(out, "{y:04}-{m:02}-{d:02}");
            }
        }
    }
}

fn mixed(x: u64) -> u64 {
    let a = (x ^ (x >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    let b = (a ^ (a >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    b ^ (b >> 32)
}

fn hash_text(text: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in text.as_bytes() {
        h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3);
    }
    mixed(h)
}

const ORDER: usize = 32;
const HALF: usize = 16;

#[derive(Clone, Copy)]
struct Leaf {
    count: usize,
    next: u32,
    keys: [i64; 32],
    rows: [u32; 32],
}

#[derive(Clone, Copy)]
struct Branch {
    count: usize,
    keys: [i64; 32],
    firsts: [u32; 32],
    children: [u32; 33],
}

struct Tree {
    leaves: Vec<Leaf>,
    branches: Vec<Branch>,
    root: u32,
    depth: u32,
    len: usize,
}

fn precedes(a: i64, x: u32, b: i64, y: u32) -> bool {
    a < b || a == b && x < y
}

impl Tree {
    fn new() -> Tree {
        Tree { leaves: vec![Leaf { count: 0, next: NONE, keys: [0; 32], rows: [0; 32] }], branches: vec![], root: 0, depth: 0, len: 0 }
    }
    fn descend(&self, at: u32, key: i64, row: u32) -> usize {
        let b = &self.branches[at as usize];
        let mut k = 0usize;
        while k < b.count && !precedes(key, row, b.keys[k], b.firsts[k]) {
            k += 1;
        }
        k
    }
    fn leaf_for(&self, key: i64, row: u32) -> u32 {
        let mut at = self.root;
        for _ in 0..self.depth {
            at = self.branches[at as usize].children[self.descend(at, key, row)];
        }
        at
    }
    fn insert(&mut self, key: i64, row: u32) {
        self.len += 1;
        let (root, depth) = (self.root, self.depth);
        if let Some((k, r, right)) = self.insert_below(root, depth, key, row) {
            let mut top = Branch { count: 1, keys: [0; 32], firsts: [0; 32], children: [NONE; 33] };
            top.keys[0] = k;
            top.firsts[0] = r;
            top.children[0] = root;
            top.children[1] = right;
            self.branches.push(top);
            self.root = self.branches.len() as u32 - 1;
            self.depth += 1;
        }
    }
    fn insert_below(&mut self, at: u32, depth: u32, key: i64, row: u32) -> Option<(i64, u32, u32)> {
        if depth == 0 {
            return self.insert_in_leaf(at as usize, key, row);
        }
        let k = self.descend(at, key, row);
        let child = self.branches[at as usize].children[k];
        let (split_key, split_row, right) = self.insert_below(child, depth - 1, key, row)?;
        if self.branches[at as usize].count < ORDER {
            self.put_in_branch(at as usize, k, split_key, split_row, right);
            return None;
        }
        let old = self.branches[at as usize];
        let mut other = Branch { count: ORDER - HALF - 1, keys: [0; 32], firsts: [0; 32], children: [NONE; 33] };
        for i in 0..other.count {
            other.keys[i] = old.keys[HALF + 1 + i];
            other.firsts[i] = old.firsts[HALF + 1 + i];
        }
        for i in 0..=other.count {
            other.children[i] = old.children[HALF + 1 + i];
        }
        let (up_key, up_row) = (old.keys[HALF], old.firsts[HALF]);
        self.branches[at as usize].count = HALF;
        self.branches.push(other);
        let made = self.branches.len() - 1;
        if k <= HALF {
            self.put_in_branch(at as usize, k, split_key, split_row, right);
        } else {
            self.put_in_branch(made, k - HALF - 1, split_key, split_row, right);
        }
        Some((up_key, up_row, made as u32))
    }
    fn put_in_branch(&mut self, at: usize, k: usize, key: i64, row: u32, right: u32) {
        let b = &mut self.branches[at];
        let mut i = b.count;
        while i > k {
            b.keys[i] = b.keys[i - 1];
            b.firsts[i] = b.firsts[i - 1];
            b.children[i + 1] = b.children[i];
            i -= 1;
        }
        b.keys[k] = key;
        b.firsts[k] = row;
        b.children[k + 1] = right;
        b.count += 1;
    }
    fn insert_in_leaf(&mut self, at: usize, key: i64, row: u32) -> Option<(i64, u32, u32)> {
        if self.leaves[at].count < ORDER {
            self.put_in_leaf(at, key, row);
            return None;
        }
        let old = self.leaves[at];
        let mut other = Leaf { count: ORDER - HALF, next: old.next, keys: [0; 32], rows: [0; 32] };
        for i in 0..other.count {
            other.keys[i] = old.keys[HALF + i];
            other.rows[i] = old.rows[HALF + i];
        }
        let made = self.leaves.len();
        self.leaves[at].count = HALF;
        self.leaves[at].next = made as u32;
        let (first_key, first_row) = (other.keys[0], other.rows[0]);
        self.leaves.push(other);
        if precedes(key, row, first_key, first_row) {
            self.put_in_leaf(at, key, row);
        } else {
            self.put_in_leaf(made, key, row);
        }
        Some((self.leaves[made].keys[0], self.leaves[made].rows[0], made as u32))
    }
    fn put_in_leaf(&mut self, at: usize, key: i64, row: u32) {
        let l = &mut self.leaves[at];
        let mut i = l.count;
        while i > 0 && precedes(key, row, l.keys[i - 1], l.rows[i - 1]) {
            l.keys[i] = l.keys[i - 1];
            l.rows[i] = l.rows[i - 1];
            i -= 1;
        }
        l.keys[i] = key;
        l.rows[i] = row;
        l.count += 1;
    }
    fn remove(&mut self, key: i64, row: u32) -> bool {
        let at = self.leaf_for(key, row) as usize;
        let l = &mut self.leaves[at];
        let count = l.count;
        for i in 0..count {
            if l.keys[i] == key && l.rows[i] == row {
                for j in i + 1..count {
                    l.keys[j - 1] = l.keys[j];
                    l.rows[j - 1] = l.rows[j];
                }
                l.count -= 1;
                self.len -= 1;
                return true;
            }
        }
        false
    }
    fn range(&self, low: i64, high: i64, found: &mut Vec<u32>) {
        let mut at = self.leaf_for(low, 0);
        while at != NONE {
            let leaf = &self.leaves[at as usize];
            for i in 0..leaf.count {
                if leaf.keys[i] > high {
                    return;
                }
                if leaf.keys[i] >= low {
                    found.push(leaf.rows[i]);
                }
            }
            at = leaf.next;
        }
    }
}

struct Field {
    name: String,
    kind: Kind,
}

struct Column {
    name: Span,
    kind: Kind,
}

struct Index {
    column: usize,
    tree: Tree,
}

struct Table {
    name: String,
    columns: Vec<Field>,
    cells: Vec<Value>,
    alive: Vec<bool>,
    live: usize,
    indexes: Vec<Index>,
}

impl Table {
    fn width(&self) -> usize {
        self.columns.len()
    }
    fn row(&self, at: usize) -> &[Value] {
        &self.cells[at * self.columns.len()..][..self.columns.len()]
    }
    fn find(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c.name == name)
    }
    fn index_on(&self, column: usize) -> Option<usize> {
        self.indexes.iter().position(|i| i.column == column)
    }
    fn add(&mut self, row: &[Value]) {
        let at = self.alive.len() as u32;
        self.cells.extend_from_slice(row);
        self.alive.push(true);
        self.live += 1;
        for i in &mut self.indexes {
            if let Some(key) = row[i.column].key() {
                i.tree.insert(key, at);
            }
        }
    }
    fn drop_row(&mut self, at: usize) {
        if !self.alive[at] {
            return;
        }
        self.alive[at] = false;
        self.live -= 1;
        let width = self.columns.len();
        for i in &mut self.indexes {
            if let Some(key) = self.cells[at * width + i.column].key() {
                i.tree.remove(key, at as u32);
            }
        }
    }
    fn change(&mut self, at: usize, column: usize, value: Value) {
        let place = at * self.columns.len() + column;
        let old = self.cells[place];
        self.cells[place] = value;
        for i in &mut self.indexes {
            if i.column == column {
                if let Some(key) = old.key() {
                    i.tree.remove(key, at as u32);
                }
                if let Some(key) = value.key() {
                    i.tree.insert(key, at as u32);
                }
            }
        }
    }
    fn add_index(&mut self, column: usize) {
        let mut tree = Tree::new();
        for at in 0..self.alive.len() {
            if self.alive[at]
                && let Some(key) = self.cells[at * self.columns.len() + column].key()
            {
                tree.insert(key, at as u32);
            }
        }
        self.indexes.push(Index { column, tree });
    }
}

fn read_value(text: &str, at: Span, kind: Kind) -> Option<Value> {
    if text.is_empty() {
        return Some(Value::Null);
    }
    Some(match kind {
        Kind::Whole => Value::Whole(text.parse().ok()?),
        Kind::Real => Value::Real(text.parse().ok()?),
        Kind::Text => Value::Text(at),
        Kind::Day => Value::Day(parse_date(text)?),
        Kind::Truth => Value::Truth(text == "true"),
    })
}

fn next_field(text: &str, at: &mut usize, unquoted: &mut String) -> (usize, usize) {
    let bytes = text.as_bytes();
    let start = *at;
    let mut i = start;
    if start < bytes.len() && bytes[start] == b'"' {
        let mut plain = true;
        i += 1;
        while i < bytes.len() {
            if bytes[i] == b'"' {
                if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                    plain = false;
                    i += 1;
                } else {
                    break;
                }
            }
            i += 1;
        }
        *at = i + 1;
        if plain {
            return (start + 1, i);
        }
        let from = text.len() + unquoted.len();
        unquoted.push_str(&text[start + 1..i].replace("\"\"", "\""));
        return (from, text.len() + unquoted.len());
    }
    while i < bytes.len() && bytes[i] != b',' && bytes[i] != b'\n' {
        i += 1;
    }
    *at = i;
    (start, i)
}

fn load_csv(table: &mut Table, text: &str, base: usize, unquoted: &mut String) -> usize {
    let bytes = text.as_bytes();
    let mut at = 0usize;
    let mut row: Vec<Value> = vec![];
    let mut bad = 0usize;
    while at < text.len() {
        row.clear();
        for k in 0..table.columns.len() {
            let (from, to) = next_field(text, &mut at, unquoted);
            let field = if from < text.len() { &text[from..to] } else { &unquoted[from - text.len()..to - text.len()] };
            let value = read_value(field, Span { at: (base + from) as u32, len: (to - from) as u32 }, table.columns[k].kind).unwrap_or_else(|| {
                bad += 1;
                Value::Null
            });
            row.push(value);
            if at < text.len() && bytes[at] == b',' {
                at += 1;
            }
        }
        while at < text.len() && bytes[at] != b'\n' {
            at += 1;
        }
        at += 1;
        table.add(&row);
    }
    bad
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TokenKind {
    Word,
    Quoted,
    Number,
    Symbol,
    End,
}

#[derive(Clone, Copy)]
struct Token {
    kind: TokenKind,
    from: usize,
    to: usize,
}

fn tokenize(text: &str) -> Res<Vec<Token>> {
    let bytes = text.as_bytes();
    let mut tokens: Vec<Token> = vec![];
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        let start = i;
        if b == b' ' || b == b'\n' || b == b'\t' {
            i += 1;
        } else if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(Token { kind: TokenKind::Word, from: start, to: i });
        } else if b.is_ascii_digit() {
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
                i += 1;
            }
            tokens.push(Token { kind: TokenKind::Number, from: start, to: i });
        } else if b == b'\'' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'\'' {
                i += 1;
            }
            if i >= bytes.len() {
                return Err(OpenText { at: start });
            }
            tokens.push(Token { kind: TokenKind::Quoted, from: start + 1, to: i });
            i += 1;
        } else {
            i += 1;
            if i < bytes.len() {
                let pair = &text[start..i + 1];
                if pair == "<=" || pair == ">=" || pair == "<>" || pair == "||" || pair == "!=" {
                    i += 1;
                }
            }
            tokens.push(Token { kind: TokenKind::Symbol, from: start, to: i });
        }
    }
    tokens.push(Token { kind: TokenKind::End, from: bytes.len(), to: bytes.len() });
    Ok(tokens)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Join,
    Same,
    Differ,
    Below,
    AtMost,
    Above,
    AtLeast,
    And,
    Or,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Function {
    Upper,
    Lower,
    Length,
    Slice,
    Year,
    Month,
    Round,
    First,
    Size,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Total {
    Count,
    Sum,
    Mean,
    Low,
    High,
}

#[derive(Clone, Copy)]
enum Expr {
    Constant(Value),
    Name { table: Span, column: Span },
    Slot(u32),
    Negate(u32),
    Invert(u32),
    Binary { op: BinaryOp, a: u32, b: u32 },
    Between { a: u32, low: u32, high: u32, negated: bool },
    InList { a: u32, first: u32, count: u32, negated: bool },
    Like { a: u32, pattern: u32, negated: bool },
    IsNull { a: u32, negated: bool },
    Case { first: u32, count: u32, other: u32 },
    Call { function: Function, first: u32, count: u32 },
    Aggregate { total: Total, a: u32, distinct: bool },
}

struct Nodes {
    list: Vec<Expr>,
    parts: Vec<u32>,
}

fn like(text: &[u8], pattern: &[u8]) -> bool {
    let (mut t, mut p) = (0usize, 0usize);
    let (mut star, mut mark) = (usize::MAX, 0usize);
    while t < text.len() {
        if p < pattern.len() && pattern[p] == b'%' {
            star = p;
            mark = t;
            p += 1;
        } else if p < pattern.len() && (pattern[p] == b'_' || pattern[p] == text[t]) {
            p += 1;
            t += 1;
        } else if star != usize::MAX {
            p = star + 1;
            mark += 1;
            t = mark;
        } else {
            return false;
        }
    }
    while p < pattern.len() && pattern[p] == b'%' {
        p += 1;
    }
    p == pattern.len()
}

fn arithmetic(op: BinaryOp, a: Value, b: Value) -> Value {
    match (a, b) {
        (Value::Null, _) | (_, Value::Null) => Value::Null,
        (Value::Whole(x), Value::Whole(y)) => match op {
            BinaryOp::Add => Value::Whole(x.wrapping_add(y)),
            BinaryOp::Sub => Value::Whole(x.wrapping_sub(y)),
            BinaryOp::Mul => Value::Whole(x.wrapping_mul(y)),
            BinaryOp::Div => if y == 0 { Value::Null } else { Value::Whole(x / y) },
            _ => if y == 0 { Value::Null } else { Value::Whole(x % y) },
        },
        (Value::Day(x), Value::Whole(y)) => {
            if op == BinaryOp::Sub {
                Value::Day(x.wrapping_sub(y as i32))
            } else {
                Value::Day(x.wrapping_add(y as i32))
            }
        }
        (Value::Day(x), Value::Day(y)) => Value::Whole(x as i64 - y as i64),
        (x, y) => {
            let (p, q) = (x.real(), y.real());
            match op {
                BinaryOp::Add => Value::Real(p + q),
                BinaryOp::Sub => Value::Real(p - q),
                BinaryOp::Mul => Value::Real(p * q),
                BinaryOp::Div => if q == 0.0 { Value::Null } else { Value::Real(p / q) },
                _ => Value::Null,
            }
        }
    }
}

fn compare(op: BinaryOp, a: Value, b: Value, texts: &Texts) -> Value {
    if a.is_null() || b.is_null() {
        return Value::Null;
    }
    let order = a.order(b, texts);
    Value::Truth(match op {
        BinaryOp::Same => order.is_eq(),
        BinaryOp::Differ => order.is_ne(),
        BinaryOp::Below => order.is_lt(),
        BinaryOp::AtMost => order.is_le(),
        BinaryOp::Above => order.is_gt(),
        _ => order.is_ge(),
    })
}

impl Nodes {
    fn new() -> Nodes {
        Nodes { list: vec![], parts: vec![] }
    }
    fn add(&mut self, e: Expr) -> u32 {
        self.list.push(e);
        self.list.len() as u32 - 1
    }
    fn part(&self, first: u32, count: u32) -> &[u32] {
        &self.parts[first as usize..][..count as usize]
    }
    fn holds(&self, e: u32, row: &[Value], texts: &mut Texts) -> bool {
        matches!(self.eval(e, row, texts), Value::Truth(true))
    }
    fn eval(&self, e: u32, row: &[Value], texts: &mut Texts) -> Value {
        match self.list[e as usize] {
            Expr::Constant(v) => v,
            Expr::Slot(k) => row[k as usize],
            Expr::Name { .. } | Expr::Aggregate { .. } => Value::Null,
            Expr::Negate(a) => match self.eval(a, row, texts) {
                Value::Whole(x) => Value::Whole(0i64.wrapping_sub(x)),
                Value::Real(x) => Value::Real(-x),
                _ => Value::Null,
            },
            Expr::Invert(a) => {
                if let Value::Truth(x) = self.eval(a, row, texts) {
                    Value::Truth(!x)
                } else {
                    Value::Null
                }
            }
            Expr::Binary { op, a, b } => self.binary(op, a, b, row, texts),
            Expr::Between { a, low, high, negated } => {
                let v = self.eval(a, row, texts);
                let (l, h) = (self.eval(low, row, texts), self.eval(high, row, texts));
                if v.is_null() || l.is_null() || h.is_null() {
                    return Value::Null;
                }
                let inside = v.order(l, texts).is_ge() && v.order(h, texts).is_le();
                Value::Truth(inside != negated)
            }
            Expr::InList { a, first, count, negated } => {
                let v = self.eval(a, row, texts);
                if v.is_null() {
                    return Value::Null;
                }
                for &part in self.part(first, count) {
                    let p = self.eval(part, row, texts);
                    if p.same(v, texts) {
                        return Value::Truth(!negated);
                    }
                }
                Value::Truth(negated)
            }
            Expr::Like { a, pattern, negated } => {
                let (v, p) = (self.eval(a, row, texts), self.eval(pattern, row, texts));
                match (v, p) {
                    (Value::Text(x), Value::Text(y)) => Value::Truth(like(texts.get(x).as_bytes(), texts.get(y).as_bytes()) != negated),
                    _ => Value::Null,
                }
            }
            Expr::IsNull { a, negated } => Value::Truth(self.eval(a, row, texts).is_null() != negated),
            Expr::Case { first, count, other } => {
                for k in 0..count as usize {
                    let at = first as usize + 2 * k;
                    if self.holds(self.parts[at], row, texts) {
                        return self.eval(self.parts[at + 1], row, texts);
                    }
                }
                if other == NONE { Value::Null } else { self.eval(other, row, texts) }
            }
            Expr::Call { function, first, count } => self.call(function, self.part(first, count), row, texts),
        }
    }
    fn binary(&self, op: BinaryOp, a: u32, b: u32, row: &[Value], texts: &mut Texts) -> Value {
        match op {
            BinaryOp::And => {
                let x = self.eval(a, row, texts);
                if matches!(x, Value::Truth(false)) {
                    return x;
                }
                let y = self.eval(b, row, texts);
                if matches!(y, Value::Truth(false)) || matches!(x, Value::Truth(_)) { y } else { Value::Null }
            }
            BinaryOp::Or => {
                let x = self.eval(a, row, texts);
                if matches!(x, Value::Truth(true)) {
                    return x;
                }
                let y = self.eval(b, row, texts);
                if matches!(y, Value::Truth(true)) || matches!(x, Value::Truth(_)) { y } else { Value::Null }
            }
            BinaryOp::Join => {
                let (x, y) = (self.eval(a, row, texts), self.eval(b, row, texts));
                if x.is_null() || y.is_null() {
                    return Value::Null;
                }
                let mut text = String::new();
                x.show(texts, &mut text);
                y.show(texts, &mut text);
                Value::Text(texts.add(&text))
            }
            BinaryOp::Same | BinaryOp::Differ | BinaryOp::Below | BinaryOp::AtMost | BinaryOp::Above | BinaryOp::AtLeast => {
                let (x, y) = (self.eval(a, row, texts), self.eval(b, row, texts));
                compare(op, x, y, texts)
            }
            _ => arithmetic(op, self.eval(a, row, texts), self.eval(b, row, texts)),
        }
    }
    fn call(&self, function: Function, given: &[u32], row: &[Value], texts: &mut Texts) -> Value {
        if function == Function::First {
            for &g in given {
                let v = self.eval(g, row, texts);
                if !v.is_null() {
                    return v;
                }
            }
            return Value::Null;
        }
        let v = self.eval(given[0], row, texts);
        match (function, v) {
            (Function::Upper, Value::Text(x)) => {
                let text = texts.get(x).to_uppercase();
                Value::Text(texts.add(&text))
            }
            (Function::Lower, Value::Text(x)) => {
                let text = texts.get(x).to_lowercase();
                Value::Text(texts.add(&text))
            }
            (Function::Length, Value::Text(x)) => Value::Whole(x.len as i64),
            (Function::Slice, Value::Text(x)) => {
                let (Value::Whole(from), Value::Whole(count)) = (self.eval(given[1], row, texts), self.eval(given[2], row, texts)) else { return Value::Null };
                let start = min(max(from - 1, 0) as u32, x.len);
                let end = min(start + max(count, 0) as u32, x.len);
                Value::Text(Span { at: x.at + start, len: end - start })
            }
            (Function::Year, Value::Day(x)) => Value::Whole(date_of(x).0),
            (Function::Month, Value::Day(x)) => Value::Whole(date_of(x).1),
            (Function::Round, Value::Real(x)) => Value::Whole((x + 0.5).floor() as i64),
            (Function::Round, Value::Whole(_)) => v,
            (Function::Size, Value::Whole(x)) => Value::Whole(x.abs()),
            (Function::Size, Value::Real(x)) => Value::Real(x.abs()),
            _ => Value::Null,
        }
    }
    fn same(&self, a: u32, b: u32, texts: &Texts) -> bool {
        if a == b {
            return true;
        }
        if a == NONE || b == NONE {
            return false;
        }
        match (self.list[a as usize], self.list[b as usize]) {
            (Expr::Constant(x), Expr::Constant(y)) => x.rank() == y.rank() && x.same(y, texts),
            (Expr::Slot(x), Expr::Slot(y)) => x == y,
            (Expr::Name { table: t, column: c }, Expr::Name { table: u, column: d }) => texts.same(t, u) && texts.same(c, d),
            (Expr::Negate(x), Expr::Negate(y)) => self.same(x, y, texts),
            (Expr::Invert(x), Expr::Invert(y)) => self.same(x, y, texts),
            (Expr::Binary { op, a: x, b: y }, Expr::Binary { op: p, a: u, b: v }) => op == p && self.same(x, u, texts) && self.same(y, v, texts),
            (Expr::IsNull { a: x, negated: n }, Expr::IsNull { a: y, negated: m }) => n == m && self.same(x, y, texts),
            (Expr::Call { function: f, first: x, count: n }, Expr::Call { function: g, first: y, count: m }) => f == g && self.same_parts(x, n, y, m, texts),
            (Expr::Case { first: x, count: n, other: o }, Expr::Case { first: y, count: m, other: p }) => {
                self.same_parts(x, 2 * n, y, 2 * m, texts) && (o == p || self.same(o, p, texts))
            }
            (Expr::Aggregate { total: t, a: x, distinct: d }, Expr::Aggregate { total: u, a: y, distinct: e }) => t == u && d == e && self.same(x, y, texts),
            _ => false,
        }
    }
    fn same_parts(&self, x: u32, n: u32, y: u32, m: u32, texts: &Texts) -> bool {
        n == m && (0..n as usize).all(|k| self.same(self.parts[x as usize + k], self.parts[y as usize + k], texts))
    }
    fn children(&self, e: u32, out: &mut Vec<u32>) {
        match self.list[e as usize] {
            Expr::Constant(_) | Expr::Name { .. } | Expr::Slot(_) => {}
            Expr::Negate(a) | Expr::Invert(a) | Expr::IsNull { a, .. } => out.push(a),
            Expr::Binary { a, b, .. } => out.extend([a, b]),
            Expr::Between { a, low, high, .. } => out.extend([a, low, high]),
            Expr::Like { a, pattern, .. } => out.extend([a, pattern]),
            Expr::InList { a, first, count, .. } => {
                out.push(a);
                out.extend(self.part(first, count));
            }
            Expr::Case { first, count, other } => {
                out.extend(self.part(first, 2 * count));
                if other != NONE {
                    out.push(other);
                }
            }
            Expr::Call { first, count, .. } => out.extend(self.part(first, count)),
            Expr::Aggregate { a, .. } => {
                if a != NONE {
                    out.push(a);
                }
            }
        }
    }
    fn has_aggregate(&self, e: u32) -> bool {
        if let Expr::Aggregate { .. } = self.list[e as usize] {
            return true;
        }
        let mut below = vec![];
        self.children(e, &mut below);
        below.iter().any(|c| self.has_aggregate(*c))
    }
    fn highest_slot(&self, e: u32) -> i64 {
        if let Expr::Slot(k) = self.list[e as usize] {
            return k as i64;
        }
        let mut below = vec![];
        self.children(e, &mut below);
        let mut top = -1;
        for c in below {
            top = max(top, self.highest_slot(c));
        }
        top
    }
    fn lowest_slot(&self, e: u32) -> i64 {
        if let Expr::Slot(k) = self.list[e as usize] {
            return k as i64;
        }
        let mut below = vec![];
        self.children(e, &mut below);
        let mut bottom = i64::MAX;
        for c in below {
            bottom = min(bottom, self.lowest_slot(c));
        }
        bottom
    }
    fn show(&self, e: u32, texts: &Texts, out: &mut String) {
        match self.list[e as usize] {
            Expr::Constant(Value::Text(x)) => _ = write!(out, "'{}'", texts.get(x)),
            Expr::Constant(v) => v.show(texts, out),
            Expr::Name { table, column } => {
                if table.len > 0 {
                    _ = write!(out, "{}.", texts.get(table));
                }
                out.push_str(texts.get(column));
            }
            Expr::Slot(k) => _ = write!(out, "#{k}"),
            Expr::Negate(a) => {
                out.push('-');
                self.show(a, texts, out);
            }
            Expr::Invert(a) => {
                out.push_str("not ");
                self.show(a, texts, out);
            }
            Expr::Binary { op, a, b } => {
                out.push('(');
                self.show(a, texts, out);
                out.push_str(match op {
                    BinaryOp::Add => " + ",
                    BinaryOp::Sub => " - ",
                    BinaryOp::Mul => " * ",
                    BinaryOp::Div => " / ",
                    BinaryOp::Rem => " % ",
                    BinaryOp::Join => " || ",
                    BinaryOp::Same => " = ",
                    BinaryOp::Differ => " <> ",
                    BinaryOp::Below => " < ",
                    BinaryOp::AtMost => " <= ",
                    BinaryOp::Above => " > ",
                    BinaryOp::AtLeast => " >= ",
                    BinaryOp::And => " and ",
                    BinaryOp::Or => " or ",
                });
                self.show(b, texts, out);
                out.push(')');
            }
            Expr::Between { a, low, high, negated } => {
                self.show(a, texts, out);
                out.push_str(if negated { " not between " } else { " between " });
                self.show(low, texts, out);
                out.push_str(" and ");
                self.show(high, texts, out);
            }
            Expr::Like { a, pattern, negated } => {
                self.show(a, texts, out);
                out.push_str(if negated { " not like " } else { " like " });
                self.show(pattern, texts, out);
            }
            Expr::InList { a, first, count, negated } => {
                self.show(a, texts, out);
                out.push_str(if negated { " not in (" } else { " in (" });
                self.show_parts(first, count, texts, out);
                out.push(')');
            }
            Expr::IsNull { a, negated } => {
                self.show(a, texts, out);
                out.push_str(if negated { " is not null" } else { " is null" });
            }
            Expr::Case { first, count, other } => {
                out.push_str("case");
                for k in 0..count as usize {
                    out.push_str(" when ");
                    self.show(self.parts[first as usize + 2 * k], texts, out);
                    out.push_str(" then ");
                    self.show(self.parts[first as usize + 2 * k + 1], texts, out);
                }
                if other != NONE {
                    out.push_str(" else ");
                    self.show(other, texts, out);
                }
                out.push_str(" end");
            }
            Expr::Call { function, first, count } => {
                out.push_str(match function {
                    Function::Upper => "upper(",
                    Function::Lower => "lower(",
                    Function::Length => "length(",
                    Function::Slice => "substr(",
                    Function::Year => "year(",
                    Function::Month => "month(",
                    Function::Round => "round(",
                    Function::First => "coalesce(",
                    Function::Size => "abs(",
                });
                self.show_parts(first, count, texts, out);
                out.push(')');
            }
            Expr::Aggregate { total, a, distinct } => {
                out.push_str(match total {
                    Total::Count => "count(",
                    Total::Sum => "sum(",
                    Total::Mean => "avg(",
                    Total::Low => "min(",
                    Total::High => "max(",
                });
                if distinct {
                    out.push_str("distinct ");
                }
                if a == NONE {
                    out.push('*');
                } else {
                    self.show(a, texts, out);
                }
                out.push(')');
            }
        }
    }
    fn show_parts(&self, first: u32, count: u32, texts: &Texts, out: &mut String) {
        for k in 0..count as usize {
            if k > 0 {
                out.push_str(", ");
            }
            self.show(self.parts[first as usize + k], texts, out);
        }
    }
}

struct Item {
    expr: u32,
    label: Span,
}

struct Source {
    table: Span,
    alias: Span,
    on: u32,
}

struct Key {
    expr: u32,
    down: bool,
}

struct Select {
    items: Vec<Item>,
    star: bool,
    distinct: bool,
    sources: Vec<Source>,
    filter: u32,
    groups: Vec<u32>,
    having: u32,
    order: Vec<Key>,
    limit: usize,
    offset: usize,
}

struct Setting {
    column: Span,
    value: u32,
}

enum Statement {
    Query { select: Select, explain: bool },
    CreateTable { name: Span, columns: Vec<Column> },
    CreateIndex { table: Span, column: Span },
    Insert { table: Span, values: Vec<u32>, rows: usize },
    Update { table: Span, settings: Vec<Setting>, filter: u32 },
    Delete { table: Span, filter: u32 },
}

const KEYWORDS: [&str; 22] = [
    "from", "where", "group", "having", "order", "limit", "offset", "join", "inner", "on", "and", "or", "not", "in", "like", "between", "is", "as", "asc", "desc", "then", "set",
];

fn is_keyword(text: &str) -> bool {
    KEYWORDS.iter().any(|k| k.eq_ignore_ascii_case(text))
}

struct Parser<'a> {
    source: &'a str,
    base: usize,
    tokens: Vec<Token>,
    at: usize,
    nodes: Nodes,
}

impl<'a> Parser<'a> {
    fn token(&self) -> Token {
        self.tokens[self.at]
    }
    fn text(&self, t: Token) -> &'a str {
        &self.source[t.from..t.to]
    }
    fn span(&self, t: Token) -> Span {
        Span { at: (self.base + t.from) as u32, len: (t.to - t.from) as u32 }
    }
    fn advance(&mut self) -> Token {
        let t = self.tokens[self.at];
        if self.at + 1 < self.tokens.len() {
            self.at += 1;
        }
        t
    }
    fn is_word(&self, word: &str) -> bool {
        let t = self.token();
        t.kind == TokenKind::Word && self.text(t).eq_ignore_ascii_case(word)
    }
    fn take_word(&mut self, word: &str) -> bool {
        let found = self.is_word(word);
        if found {
            self.advance();
        }
        found
    }
    fn take_symbol(&mut self, symbol: &str) -> bool {
        let t = self.token();
        let found = t.kind == TokenKind::Symbol && self.text(t) == symbol;
        if found {
            self.advance();
        }
        found
    }
    fn wrong(&self, wanted: &str) -> SqlError {
        let t = self.token();
        Unexpected { at: t.from, found: (if t.kind == TokenKind::End { "the end" } else { self.text(t) }).to_string(), wanted: wanted.to_string() }
    }
    fn expect_word(&mut self, word: &str) -> Res<()> {
        if self.take_word(word) { Ok(()) } else { Err(self.wrong(word)) }
    }
    fn expect_symbol(&mut self, symbol: &str) -> Res<()> {
        if self.take_symbol(symbol) { Ok(()) } else { Err(self.wrong(symbol)) }
    }
    fn name(&mut self) -> Res<Span> {
        let t = self.token();
        if t.kind != TokenKind::Word || is_keyword(self.text(t)) {
            return Err(self.wrong("a name"));
        }
        self.advance();
        Ok(self.span(t))
    }
    fn count(&mut self) -> Res<usize> {
        let t = self.token();
        let Ok(n) = self.text(t).parse() else { return Err(self.wrong("a number")) };
        self.advance();
        Ok(n)
    }
    fn statement(&mut self) -> Res<Statement> {
        let explain = self.take_word("explain");
        if self.is_word("select") {
            return Ok(Statement::Query { select: self.select()?, explain });
        }
        if self.take_word("create") {
            if self.take_word("index") {
                self.expect_word("on")?;
                let table = self.name()?;
                self.expect_symbol("(")?;
                let column = self.name()?;
                self.expect_symbol(")")?;
                return Ok(Statement::CreateIndex { table, column });
            }
            self.expect_word("table")?;
            let name = self.name()?;
            self.expect_symbol("(")?;
            let mut columns = vec![];
            loop {
                let column = self.name()?;
                columns.push(Column { name: column, kind: self.kind()? });
                if !self.take_symbol(",") {
                    break;
                }
            }
            self.expect_symbol(")")?;
            return Ok(Statement::CreateTable { name, columns });
        }
        if self.take_word("insert") {
            self.expect_word("into")?;
            let table = self.name()?;
            self.expect_word("values")?;
            let mut values = vec![];
            let mut rows = 0usize;
            loop {
                self.expect_symbol("(")?;
                loop {
                    values.push(self.expression()?);
                    if !self.take_symbol(",") {
                        break;
                    }
                }
                self.expect_symbol(")")?;
                rows += 1;
                if !self.take_symbol(",") {
                    break;
                }
            }
            return Ok(Statement::Insert { table, values, rows });
        }
        if self.take_word("update") {
            let table = self.name()?;
            self.expect_word("set")?;
            let mut settings = vec![];
            loop {
                let column = self.name()?;
                self.expect_symbol("=")?;
                settings.push(Setting { column, value: self.expression()? });
                if !self.take_symbol(",") {
                    break;
                }
            }
            let filter = if self.take_word("where") { self.expression()? } else { NONE };
            return Ok(Statement::Update { table, settings, filter });
        }
        self.expect_word("delete")?;
        self.expect_word("from")?;
        let table = self.name()?;
        let filter = if self.take_word("where") { self.expression()? } else { NONE };
        Ok(Statement::Delete { table, filter })
    }
    fn kind(&mut self) -> Res<Kind> {
        let t = self.token();
        let kind = match self.text(t) {
            "integer" => Kind::Whole,
            "real" => Kind::Real,
            "text" => Kind::Text,
            "date" => Kind::Day,
            "boolean" => Kind::Truth,
            _ => return Err(self.wrong("a type")),
        };
        self.advance();
        Ok(kind)
    }
    fn select(&mut self) -> Res<Select> {
        self.expect_word("select")?;
        let mut s = Select { items: vec![], star: false, distinct: false, sources: vec![], filter: NONE, groups: vec![], having: NONE, order: vec![], limit: usize::MAX, offset: 0 };
        s.distinct = self.take_word("distinct");
        if self.take_symbol("*") {
            s.star = true;
        } else {
            loop {
                let expr = self.expression()?;
                let mut label = EMPTY;
                if self.take_word("as") || self.token().kind == TokenKind::Word && !is_keyword(self.text(self.token())) {
                    label = self.name()?;
                }
                s.items.push(Item { expr, label });
                if !self.take_symbol(",") {
                    break;
                }
            }
        }
        self.expect_word("from")?;
        s.sources.push(self.source()?);
        loop {
            if self.take_symbol(",") {
                s.sources.push(self.source()?);
                continue;
            }
            let inner = self.take_word("inner");
            if !self.take_word("join") {
                if inner {
                    return Err(self.wrong("join"));
                }
                break;
            }
            let mut source = self.source()?;
            self.expect_word("on")?;
            source.on = self.expression()?;
            s.sources.push(source);
        }
        if self.take_word("where") {
            s.filter = self.expression()?;
        }
        if self.take_word("group") {
            self.expect_word("by")?;
            loop {
                s.groups.push(self.expression()?);
                if !self.take_symbol(",") {
                    break;
                }
            }
        }
        if self.take_word("having") {
            s.having = self.expression()?;
        }
        if self.take_word("order") {
            self.expect_word("by")?;
            loop {
                let expr = self.expression()?;
                let down = self.take_word("desc");
                if !down {
                    self.take_word("asc");
                }
                s.order.push(Key { expr, down });
                if !self.take_symbol(",") {
                    break;
                }
            }
        }
        if self.take_word("limit") {
            s.limit = self.count()?;
        }
        if self.take_word("offset") {
            s.offset = self.count()?;
        }
        Ok(s)
    }
    fn source(&mut self) -> Res<Source> {
        let table = self.name()?;
        self.take_word("as");
        let t = self.token();
        let alias = if t.kind == TokenKind::Word && !is_keyword(self.text(t)) { self.name()? } else { table };
        Ok(Source { table, alias, on: NONE })
    }
    fn end(&self) -> Res<()> {
        if self.token().kind != TokenKind::End { Err(self.wrong("the end")) } else { Ok(()) }
    }
    fn expression(&mut self) -> Res<u32> {
        let mut a = self.conjunction()?;
        while self.take_word("or") {
            let b = self.conjunction()?;
            a = self.nodes.add(Expr::Binary { op: BinaryOp::Or, a, b });
        }
        Ok(a)
    }
    fn conjunction(&mut self) -> Res<u32> {
        let mut a = self.negation()?;
        while self.take_word("and") {
            let b = self.negation()?;
            a = self.nodes.add(Expr::Binary { op: BinaryOp::And, a, b });
        }
        Ok(a)
    }
    fn negation(&mut self) -> Res<u32> {
        if self.take_word("not") {
            let a = self.negation()?;
            return Ok(self.nodes.add(Expr::Invert(a)));
        }
        self.comparison()
    }
    fn comparison(&mut self) -> Res<u32> {
        let a = self.sum()?;
        if self.take_word("is") {
            let negated = self.take_word("not");
            self.expect_word("null")?;
            return Ok(self.nodes.add(Expr::IsNull { a, negated }));
        }
        let negated = self.take_word("not");
        if self.take_word("between") {
            let low = self.sum()?;
            self.expect_word("and")?;
            let high = self.sum()?;
            return Ok(self.nodes.add(Expr::Between { a, low, high, negated }));
        }
        if self.take_word("like") {
            let pattern = self.sum()?;
            return Ok(self.nodes.add(Expr::Like { a, pattern, negated }));
        }
        if self.take_word("in") {
            self.expect_symbol("(")?;
            let (first, count) = self.list()?;
            return Ok(self.nodes.add(Expr::InList { a, first, count, negated }));
        }
        if negated {
            return Err(self.wrong("between, like or in"));
        }
        let t = self.token();
        if t.kind != TokenKind::Symbol {
            return Ok(a);
        }
        let op = match self.text(t) {
            "=" => BinaryOp::Same,
            "<>" | "!=" => BinaryOp::Differ,
            "<" => BinaryOp::Below,
            "<=" => BinaryOp::AtMost,
            ">" => BinaryOp::Above,
            ">=" => BinaryOp::AtLeast,
            _ => return Ok(a),
        };
        self.advance();
        let b = self.sum()?;
        Ok(self.nodes.add(Expr::Binary { op, a, b }))
    }
    fn list(&mut self) -> Res<(u32, u32)> {
        let mut parts = vec![];
        if !self.take_symbol(")") {
            loop {
                parts.push(self.expression()?);
                if !self.take_symbol(",") {
                    break;
                }
            }
            self.expect_symbol(")")?;
        }
        let first = self.nodes.parts.len() as u32;
        self.nodes.parts.extend_from_slice(&parts);
        Ok((first, parts.len() as u32))
    }
    fn sum(&mut self) -> Res<u32> {
        let mut a = self.product()?;
        loop {
            let op = if self.take_symbol("+") {
                BinaryOp::Add
            } else if self.take_symbol("-") {
                BinaryOp::Sub
            } else if self.take_symbol("||") {
                BinaryOp::Join
            } else {
                return Ok(a);
            };
            let b = self.product()?;
            a = self.nodes.add(Expr::Binary { op, a, b });
        }
    }
    fn product(&mut self) -> Res<u32> {
        let mut a = self.factor()?;
        loop {
            let op = if self.take_symbol("*") {
                BinaryOp::Mul
            } else if self.take_symbol("/") {
                BinaryOp::Div
            } else if self.take_symbol("%") {
                BinaryOp::Rem
            } else {
                return Ok(a);
            };
            let b = self.factor()?;
            a = self.nodes.add(Expr::Binary { op, a, b });
        }
    }
    fn factor(&mut self) -> Res<u32> {
        let t = self.token();
        match t.kind {
            TokenKind::Number => {
                self.advance();
                let text = self.text(t);
                if text.contains('.') {
                    let Ok(x) = text.parse() else { return Err(BadNumber { at: t.from, text: text.to_string() }) };
                    return Ok(self.nodes.add(Expr::Constant(Value::Real(x))));
                }
                let Ok(x) = text.parse() else { return Err(BadNumber { at: t.from, text: text.to_string() }) };
                Ok(self.nodes.add(Expr::Constant(Value::Whole(x))))
            }
            TokenKind::Quoted => {
                self.advance();
                Ok(self.nodes.add(Expr::Constant(Value::Text(self.span(t)))))
            }
            TokenKind::Symbol => {
                if self.take_symbol("-") {
                    let a = self.factor()?;
                    return Ok(self.nodes.add(Expr::Negate(a)));
                }
                self.expect_symbol("(")?;
                let a = self.expression()?;
                self.expect_symbol(")")?;
                Ok(a)
            }
            TokenKind::Word => self.word(),
            TokenKind::End => Err(self.wrong("an expression")),
        }
    }
    fn word(&mut self) -> Res<u32> {
        if self.take_word("null") {
            return Ok(self.nodes.add(Expr::Constant(Value::Null)));
        }
        if self.take_word("true") {
            return Ok(self.nodes.add(Expr::Constant(Value::Truth(true))));
        }
        if self.take_word("false") {
            return Ok(self.nodes.add(Expr::Constant(Value::Truth(false))));
        }
        if self.take_word("case") {
            return self.choice();
        }
        if self.is_word("date") && self.tokens[self.at + 1].kind == TokenKind::Quoted {
            self.advance();
            let t = self.advance();
            let Some(day) = parse_date(self.text(t)) else { return Err(BadDate { text: self.text(t).to_string() }) };
            return Ok(self.nodes.add(Expr::Constant(Value::Day(day))));
        }
        let name = self.name()?;
        if self.take_symbol("(") {
            return self.call(name);
        }
        if self.take_symbol(".") {
            let column = self.name()?;
            return Ok(self.nodes.add(Expr::Name { table: name, column }));
        }
        Ok(self.nodes.add(Expr::Name { table: EMPTY, column: name }))
    }
    fn choice(&mut self) -> Res<u32> {
        let mut parts = vec![];
        while self.take_word("when") {
            parts.push(self.expression()?);
            self.expect_word("then")?;
            parts.push(self.expression()?);
        }
        let other = if self.take_word("else") { self.expression()? } else { NONE };
        self.expect_word("end")?;
        let first = self.nodes.parts.len() as u32;
        self.nodes.parts.extend_from_slice(&parts);
        Ok(self.nodes.add(Expr::Case { first, count: parts.len() as u32 / 2, other }))
    }
    fn call(&mut self, called: Span) -> Res<u32> {
        let name = &self.source[called.at as usize - self.base..][..called.len as usize];
        let total = match name {
            "count" => Some(Total::Count),
            "sum" => Some(Total::Sum),
            "avg" => Some(Total::Mean),
            "min" => Some(Total::Low),
            "max" => Some(Total::High),
            _ => None,
        };
        if let Some(total) = total {
            if self.take_symbol("*") {
                self.expect_symbol(")")?;
                return Ok(self.nodes.add(Expr::Aggregate { total, a: NONE, distinct: false }));
            }
            let distinct = self.take_word("distinct");
            let a = self.expression()?;
            self.expect_symbol(")")?;
            return Ok(self.nodes.add(Expr::Aggregate { total, a, distinct }));
        }
        let (function, takes) = match name {
            "upper" => (Function::Upper, 1),
            "lower" => (Function::Lower, 1),
            "length" => (Function::Length, 1),
            "substr" => (Function::Slice, 3),
            "year" => (Function::Year, 1),
            "month" => (Function::Month, 1),
            "round" => (Function::Round, 1),
            "coalesce" => (Function::First, 0),
            "abs" => (Function::Size, 1),
            _ => return Err(UnknownFunction { name: name.to_string() }),
        };
        let (first, count) = self.list()?;
        if takes != 0 && takes != count as usize || count == 0 {
            return Err(WrongCount { what: name.to_string(), takes: max(takes, 1), given: count as usize });
        }
        Ok(self.nodes.add(Expr::Call { function, first, count }))
    }
}

struct Slot {
    alias: Span,
    column: Span,
    kind: Kind,
}

#[derive(Clone, Copy)]
enum Access {
    Scan,
    Range { index: usize, low: i64, high: i64 },
    Hash { own: u32, other: u32 },
    Lookup { index: usize, key: u32 },
}

struct Step {
    table: usize,
    base: usize,
    width: usize,
    access: Access,
    filters: Vec<u32>,
}

struct Plan {
    steps: Vec<Step>,
    grouped: bool,
    groups: Vec<u32>,
    totals: Vec<u32>,
    having: u32,
    items: Vec<Item>,
    order: Vec<Key>,
    distinct: bool,
    limit: usize,
    offset: usize,
}

struct Planner<'a> {
    texts: Texts<'a>,
    nodes: Nodes,
    slots: Vec<Slot>,
}

fn fits(a: Option<Kind>, b: Option<Kind>) -> bool {
    match (a, b) {
        (None, _) | (_, None) => true,
        (Some(x), Some(y)) => x == y || is_number(x) && is_number(y),
    }
}
fn is_number(k: Kind) -> bool {
    k == Kind::Whole || k == Kind::Real
}

impl Planner<'_> {
    fn add_slots(&mut self, table: &Table, alias: Span) {
        for c in &table.columns {
            let column = self.texts.add(&c.name);
            self.slots.push(Slot { alias, column, kind: c.kind });
        }
    }
    fn resolve(&mut self, e: u32) -> Res<()> {
        if let Expr::Name { table, column } = self.nodes.list[e as usize] {
            let mut found = NONE;
            for (k, s) in self.slots.iter().enumerate() {
                if self.texts.same(s.column, column) && (table.len == 0 || self.texts.same(s.alias, table)) {
                    if found != NONE {
                        return Err(Ambiguous { name: self.texts.string(column) });
                    }
                    found = k as u32;
                }
            }
            if found == NONE {
                return Err(UnknownColumn { name: self.texts.string(column) });
            }
            self.nodes.list[e as usize] = Expr::Slot(found);
            return Ok(());
        }
        let mut below = vec![];
        self.nodes.children(e, &mut below);
        for c in below {
            self.resolve(c)?;
        }
        Ok(())
    }
    fn kind_of(&self, e: u32) -> Res<Option<Kind>> {
        Ok(match self.nodes.list[e as usize] {
            Expr::Constant(v) => v.kind(),
            Expr::Slot(k) => Some(self.slots[k as usize].kind),
            Expr::Name { column, .. } => return Err(UnknownColumn { name: self.texts.string(column) }),
            Expr::Negate(a) => {
                let k = self.kind_of(a)?;
                if k.is_some_and(|x| !is_number(x)) {
                    return wrong_kinds("-");
                }
                k
            }
            Expr::Invert(a) => {
                self.truth(a)?;
                Some(Kind::Truth)
            }
            Expr::Binary { op, a, b } => {
                let (x, y) = (self.kind_of(a)?, self.kind_of(b)?);
                match op {
                    BinaryOp::And | BinaryOp::Or => {
                        self.truth(a)?;
                        self.truth(b)?;
                        Some(Kind::Truth)
                    }
                    BinaryOp::Join => Some(Kind::Text),
                    BinaryOp::Same | BinaryOp::Differ | BinaryOp::Below | BinaryOp::AtMost | BinaryOp::Above | BinaryOp::AtLeast => {
                        if !fits(x, y) {
                            return wrong_kinds("a comparison");
                        }
                        Some(Kind::Truth)
                    }
                    _ => match (x, y) {
                        (Some(Kind::Day), Some(Kind::Whole)) => Some(Kind::Day),
                        (Some(Kind::Day), Some(Kind::Day)) => Some(Kind::Whole),
                        (Some(p), Some(q)) => {
                            if !is_number(p) || !is_number(q) {
                                return wrong_kinds("arithmetic");
                            }
                            if p == Kind::Whole && q == Kind::Whole { Some(Kind::Whole) } else { Some(Kind::Real) }
                        }
                        (p, None) => p,
                        (None, q) => q,
                    },
                }
            }
            Expr::Between { a, low, high, .. } => {
                let k = self.kind_of(a)?;
                if !fits(k, self.kind_of(low)?) || !fits(k, self.kind_of(high)?) {
                    return wrong_kinds("between");
                }
                Some(Kind::Truth)
            }
            Expr::InList { a, first, count, .. } => {
                let k = self.kind_of(a)?;
                for &part in self.nodes.part(first, count) {
                    if !fits(k, self.kind_of(part)?) {
                        return wrong_kinds("in");
                    }
                }
                Some(Kind::Truth)
            }
            Expr::Like { a, pattern, .. } => {
                if !fits(self.kind_of(a)?, Some(Kind::Text)) || !fits(self.kind_of(pattern)?, Some(Kind::Text)) {
                    return wrong_kinds("like");
                }
                Some(Kind::Truth)
            }
            Expr::IsNull { a, .. } => {
                self.kind_of(a)?;
                Some(Kind::Truth)
            }
            Expr::Case { first, count, other } => {
                let mut k = if other == NONE { None } else { self.kind_of(other)? };
                for i in 0..count as usize {
                    self.truth(self.nodes.parts[first as usize + 2 * i])?;
                    let v = self.kind_of(self.nodes.parts[first as usize + 2 * i + 1])?;
                    if !fits(k, v) {
                        return wrong_kinds("case");
                    }
                    if k.is_none() {
                        k = v;
                    }
                }
                k
            }
            Expr::Call { function, first, count } => {
                let k = self.kind_of(self.nodes.parts[first as usize])?;
                for &part in &self.nodes.part(first, count)[1..] {
                    self.kind_of(part)?;
                }
                match function {
                    Function::Upper | Function::Lower | Function::Slice => {
                        if !fits(k, Some(Kind::Text)) {
                            return wrong_kinds("a function of text");
                        }
                        Some(Kind::Text)
                    }
                    Function::Length => {
                        if !fits(k, Some(Kind::Text)) {
                            return wrong_kinds("length");
                        }
                        Some(Kind::Whole)
                    }
                    Function::Year | Function::Month => {
                        if !fits(k, Some(Kind::Day)) {
                            return wrong_kinds("a function of dates");
                        }
                        Some(Kind::Whole)
                    }
                    Function::Round => Some(Kind::Whole),
                    Function::First | Function::Size => k,
                }
            }
            Expr::Aggregate { total, a, .. } => {
                let k = if a == NONE { None } else { self.kind_of(a)? };
                match total {
                    Total::Count => Some(Kind::Whole),
                    Total::Sum => {
                        if k.is_some_and(|x| !is_number(x)) {
                            return wrong_kinds("sum");
                        }
                        k
                    }
                    Total::Mean => Some(Kind::Real),
                    Total::Low | Total::High => k,
                }
            }
        })
    }
    fn truth(&self, e: u32) -> Res<()> {
        if !fits(self.kind_of(e)?, Some(Kind::Truth)) {
            return wrong_kinds("a condition");
        }
        Ok(())
    }
    fn fold(&mut self, e: u32) {
        let mut below = vec![];
        self.nodes.children(e, &mut below);
        for &c in &below {
            self.fold(c);
        }
        if below.is_empty() || matches!(self.nodes.list[e as usize], Expr::Aggregate { .. }) {
            return;
        }
        if below.iter().all(|c| matches!(self.nodes.list[*c as usize], Expr::Constant(_))) {
            let v = self.nodes.eval(e, &[], &mut self.texts);
            self.nodes.list[e as usize] = Expr::Constant(v);
        }
    }
    fn prepare(&mut self, e: u32) -> Res<()> {
        self.resolve(e)?;
        self.kind_of(e)?;
        self.fold(e);
        Ok(())
    }
    fn split(&self, e: u32, out: &mut Vec<u32>) {
        if let Expr::Binary { op: BinaryOp::And, a, b } = self.nodes.list[e as usize] {
            self.split(a, out);
            self.split(b, out);
        } else {
            out.push(e);
        }
    }
    fn replace_groups(&mut self, e: u32, groups: &[u32], totals: &mut Vec<u32>) -> Res<u32> {
        for (k, g) in groups.iter().enumerate() {
            if self.nodes.same(e, *g, &self.texts) {
                return Ok(self.nodes.add(Expr::Slot(k as u32)));
            }
        }
        if let Expr::Aggregate { a, .. } = self.nodes.list[e as usize] {
            if a != NONE && self.nodes.has_aggregate(a) {
                return Err(Misplaced { what: "an aggregate".to_string() });
            }
            for (k, t) in totals.iter().enumerate() {
                if self.nodes.same(e, *t, &self.texts) {
                    return Ok(self.nodes.add(Expr::Slot((groups.len() + k) as u32)));
                }
            }
            totals.push(e);
            return Ok(self.nodes.add(Expr::Slot((groups.len() + totals.len() - 1) as u32)));
        }
        let made = match self.nodes.list[e as usize] {
            Expr::Constant(_) | Expr::Aggregate { .. } => return Ok(e),
            Expr::Slot(k) => return Err(Misplaced { what: self.texts.string(self.slots[k as usize].column) }),
            Expr::Name { column, .. } => return Err(UnknownColumn { name: self.texts.string(column) }),
            Expr::Negate(a) => Expr::Negate(self.replace_groups(a, groups, totals)?),
            Expr::Invert(a) => Expr::Invert(self.replace_groups(a, groups, totals)?),
            Expr::Binary { op, a, b } => Expr::Binary { op, a: self.replace_groups(a, groups, totals)?, b: self.replace_groups(b, groups, totals)? },
            Expr::Between { a, low, high, negated } => {
                Expr::Between { a: self.replace_groups(a, groups, totals)?, low: self.replace_groups(low, groups, totals)?, high: self.replace_groups(high, groups, totals)?, negated }
            }
            Expr::Like { a, pattern, negated } => Expr::Like { a: self.replace_groups(a, groups, totals)?, pattern, negated },
            Expr::IsNull { a, negated } => Expr::IsNull { a: self.replace_groups(a, groups, totals)?, negated },
            Expr::InList { a, first, count, negated } => {
                let a = self.replace_groups(a, groups, totals)?;
                Expr::InList { a, first: self.replace_parts(first, count, groups, totals)?, count, negated }
            }
            Expr::Case { first, count, other } => {
                let first = self.replace_parts(first, 2 * count, groups, totals)?;
                Expr::Case { first, count, other: if other == NONE { NONE } else { self.replace_groups(other, groups, totals)? } }
            }
            Expr::Call { function, first, count } => Expr::Call { function, first: self.replace_parts(first, count, groups, totals)?, count },
        };
        Ok(self.nodes.add(made))
    }
    fn replace_parts(&mut self, first: u32, count: u32, groups: &[u32], totals: &mut Vec<u32>) -> Res<u32> {
        let mut made = vec![];
        for k in 0..count as usize {
            made.push(self.replace_groups(self.nodes.parts[first as usize + k], groups, totals)?);
        }
        let at = self.nodes.parts.len() as u32;
        self.nodes.parts.extend_from_slice(&made);
        Ok(at)
    }
    fn bounds(&self, e: u32, slot: usize) -> Option<(i64, i64)> {
        match self.nodes.list[e as usize] {
            Expr::Between { a, low, high, negated: false } => {
                let Expr::Slot(k) = self.nodes.list[a as usize] else { return None };
                if k as usize != slot {
                    return None;
                }
                Some((self.constant(low)?, self.constant(high)?))
            }
            Expr::Binary { op, a, b } => {
                let Expr::Slot(k) = self.nodes.list[a as usize] else { return None };
                if k as usize != slot {
                    return None;
                }
                let x = self.constant(b)?;
                match op {
                    BinaryOp::Same => Some((x, x)),
                    BinaryOp::Below => Some((i64::MIN, x - 1)),
                    BinaryOp::AtMost => Some((i64::MIN, x)),
                    BinaryOp::Above => Some((x + 1, i64::MAX)),
                    BinaryOp::AtLeast => Some((x, i64::MAX)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn constant(&self, e: u32) -> Option<i64> {
        if let Expr::Constant(v) = self.nodes.list[e as usize] { v.key() } else { None }
    }
    fn access(&self, table: &Table, base: usize, filters: &[u32]) -> Access {
        let end = (base + table.width()) as i64;
        if base > 0 {
            let mut hashed = Access::Scan;
            for &f in filters {
                if let Expr::Binary { op: BinaryOp::Same, a, b } = self.nodes.list[f as usize] {
                    let (low, high) = (self.nodes.lowest_slot(a), self.nodes.highest_slot(a));
                    let a_is_own = low >= base as i64 && high < end;
                    let b_is_own = self.nodes.lowest_slot(b) >= base as i64 && self.nodes.highest_slot(b) < end;
                    if a_is_own == b_is_own {
                        continue;
                    }
                    let (own, other) = if a_is_own { (a, b) } else { (b, a) };
                    if self.nodes.highest_slot(other) >= base as i64 || self.nodes.highest_slot(own) < 0 {
                        continue;
                    }
                    if let Expr::Slot(k) = self.nodes.list[own as usize]
                        && let Some(index) = table.index_on(k as usize - base)
                    {
                        return Access::Lookup { index, key: other };
                    }
                    if let Access::Scan = hashed {
                        hashed = Access::Hash { own, other };
                    }
                }
            }
            if !matches!(hashed, Access::Scan) {
                return hashed;
            }
        }
        for (k, index) in table.indexes.iter().enumerate() {
            let (mut low, mut high) = (i64::MIN, i64::MAX);
            for &f in filters {
                if let Some((l, h)) = self.bounds(f, base + index.column) {
                    low = max(low, l);
                    high = min(high, h);
                }
            }
            if low != i64::MIN || high != i64::MAX {
                return Access::Range { index: k, low, high };
            }
        }
        Access::Scan
    }
    fn plan(&mut self, s: Select, tables: &[Table]) -> Res<Plan> {
        let mut steps: Vec<Step> = vec![];
        let mut conditions: Vec<u32> = vec![];
        for source in &s.sources {
            let Some(table) = tables.iter().position(|t| self.texts.is(source.table, &t.name)) else { return Err(UnknownTable { name: self.texts.string(source.table) }) };
            if self.slots.iter().any(|x| self.texts.same(x.alias, source.alias)) {
                return Err(Taken { name: self.texts.string(source.alias) });
            }
            steps.push(Step { table, base: self.slots.len(), width: tables[table].width(), access: Access::Scan, filters: vec![] });
            self.add_slots(&tables[table], source.alias);
            if source.on != NONE {
                self.prepare(source.on)?;
                self.truth(source.on)?;
                self.split(source.on, &mut conditions);
            }
        }
        if s.filter != NONE {
            self.prepare(s.filter)?;
            self.truth(s.filter)?;
            if self.nodes.has_aggregate(s.filter) {
                return Err(Misplaced { what: "an aggregate".to_string() });
            }
            self.split(s.filter, &mut conditions);
        }
        for &c in &conditions {
            let top = self.nodes.highest_slot(c);
            let mut k = 0usize;
            while k + 1 < steps.len() && top >= (steps[k].base + steps[k].width) as i64 {
                k += 1;
            }
            steps[k].filters.push(c);
        }
        for step in &mut steps {
            step.access = self.access(&tables[step.table], step.base, &step.filters);
        }
        let mut items = s.items;
        if s.star {
            for k in 0..self.slots.len() {
                let expr = self.nodes.add(Expr::Slot(k as u32));
                items.push(Item { expr, label: self.slots[k].column });
            }
        }
        for item in &mut items {
            if item.label.len == 0 {
                let mut text = String::new();
                self.nodes.show(item.expr, &self.texts, &mut text);
                item.label = self.texts.add(&text);
            }
            if !s.star {
                self.prepare(item.expr)?;
            }
        }
        let mut groups = s.groups;
        for g in &mut groups {
            if let Expr::Name { table, column } = self.nodes.list[*g as usize]
                && table.len == 0
                && let Some(k) = items.iter().position(|i| self.texts.same(i.label, column))
            {
                *g = items[k].expr;
            } else {
                self.prepare(*g)?;
            }
        }
        let mut order = s.order;
        for key in &mut order {
            let e = self.nodes.list[key.expr as usize];
            if let Expr::Constant(Value::Whole(n)) = e {
                if n < 1 || n as usize > items.len() {
                    return Err(WrongCount { what: "order by".to_string(), takes: items.len(), given: n as usize });
                }
                key.expr = items[n as usize - 1].expr;
            } else if let Expr::Name { table, column } = e
                && table.len == 0
                && let Some(k) = items.iter().position(|i| self.texts.same(i.label, column))
            {
                key.expr = items[k].expr;
            } else {
                self.prepare(key.expr)?;
            }
        }
        let mut having = s.having;
        if having != NONE {
            self.prepare(having)?;
        }
        let grouped = !groups.is_empty() || having != NONE || items.iter().any(|i| self.nodes.has_aggregate(i.expr));
        let mut totals: Vec<u32> = vec![];
        if grouped {
            for item in &mut items {
                item.expr = self.replace_groups(item.expr, &groups, &mut totals)?;
            }
            for key in &mut order {
                key.expr = self.replace_groups(key.expr, &groups, &mut totals)?;
            }
            if having != NONE {
                having = self.replace_groups(having, &groups, &mut totals)?;
            }
        }
        Ok(Plan { steps, grouped, groups, totals, having, items, order, distinct: s.distinct, limit: s.limit, offset: s.offset })
    }
}

struct Rows {
    width: usize,
    cells: Vec<Value>,
    hashes: Vec<u64>,
    buckets: Vec<u32>,
    next: Vec<u32>,
}

impl Rows {
    fn new(width: usize) -> Rows {
        Rows { width, cells: vec![], hashes: vec![], buckets: vec![NONE; 64], next: vec![] }
    }
    fn len(&self) -> usize {
        self.hashes.len()
    }
    fn find(&self, row: &[Value], hash: u64, texts: &Texts) -> u32 {
        let mut at = self.buckets[hash as usize & (self.buckets.len() - 1)];
        while at != NONE {
            if self.hashes[at as usize] == hash {
                let other = &self.cells[at as usize * self.width..][..self.width];
                if row.len() == other.len() && (0..row.len()).all(|k| row[k].same(other[k], texts)) {
                    return at;
                }
            }
            at = self.next[at as usize];
        }
        NONE
    }
    fn place(&mut self, row: &[Value], texts: &Texts) -> (u32, bool) {
        let mut hash = 0u64;
        for v in row {
            hash = mixed(hash.wrapping_mul(31).wrapping_add(v.hash(texts)));
        }
        let found = self.find(row, hash, texts);
        if found != NONE {
            return (found, false);
        }
        if self.hashes.len() >= self.buckets.len() {
            self.widen();
        }
        let at = self.hashes.len() as u32;
        let bucket = hash as usize & (self.buckets.len() - 1);
        self.cells.extend_from_slice(row);
        self.hashes.push(hash);
        self.next.push(self.buckets[bucket]);
        self.buckets[bucket] = at;
        (at, true)
    }
    fn widen(&mut self) {
        let count = self.buckets.len() * 2;
        self.buckets = vec![NONE; count];
        for k in 0..self.hashes.len() {
            let bucket = self.hashes[k] as usize & (count - 1);
            self.next[k] = self.buckets[bucket];
            self.buckets[bucket] = k as u32;
        }
    }
}

struct Built {
    keys: Vec<Value>,
    hashes: Vec<u64>,
    rows: Vec<u32>,
    buckets: Vec<u32>,
    next: Vec<u32>,
}

fn build_side(step: &Step, table: &Table, nodes: &Nodes, slots: usize, texts: &mut Texts) -> Built {
    let mut b = Built { keys: vec![], hashes: vec![], rows: vec![], buckets: vec![], next: vec![] };
    let Access::Hash { own, .. } = step.access else { return b };
    let mut row = vec![Value::Null; slots];
    for at in 0..table.alive.len() {
        if !table.alive[at] {
            continue;
        }
        row[step.base..][..step.width].copy_from_slice(table.row(at));
        let key = nodes.eval(own, &row, texts);
        if key.is_null() {
            continue;
        }
        b.keys.push(key);
        b.hashes.push(key.hash(texts));
        b.rows.push(at as u32);
    }
    let count = max(b.rows.len(), 16).next_power_of_two();
    b.buckets = vec![NONE; count];
    b.next = vec![NONE; b.rows.len()];
    for k in (0..b.rows.len()).rev() {
        let bucket = b.hashes[k] as usize & (count - 1);
        b.next[k] = b.buckets[bucket];
        b.buckets[bucket] = k as u32;
    }
    b
}

#[derive(Clone, Copy)]
struct State {
    count: i64,
    whole: i64,
    real: f64,
    low: Value,
    high: Value,
}

const FRESH: State = State { count: 0, whole: 0, real: 0.0, low: Value::Null, high: Value::Null };

struct Sink {
    grouped: Rows,
    seen: Rows,
    states: Vec<State>,
    key: Vec<Value>,
    rows: Vec<Value>,
    visited: usize,
}

struct Job<'a> {
    plan: &'a Plan,
    nodes: &'a Nodes,
    tables: &'a [Table],
    built: &'a [Built],
}

fn collect(job: &Job, row: &[Value], sink: &mut Sink, texts: &mut Texts) {
    let plan = job.plan;
    if !plan.grouped {
        for item in &plan.items {
            sink.rows.push(job.nodes.eval(item.expr, row, texts));
        }
        for key in &plan.order {
            sink.rows.push(job.nodes.eval(key.expr, row, texts));
        }
        return;
    }
    sink.key.clear();
    for &g in &plan.groups {
        sink.key.push(job.nodes.eval(g, row, texts));
    }
    let (at, fresh) = sink.grouped.place(&sink.key, texts);
    if fresh {
        for _ in &plan.totals {
            sink.states.push(FRESH);
        }
    }
    for (k, &t) in plan.totals.iter().enumerate() {
        let Expr::Aggregate { total, a, distinct } = job.nodes.list[t as usize] else { continue };
        let v = if a == NONE { Value::Whole(1) } else { job.nodes.eval(a, row, texts) };
        if v.is_null() {
            continue;
        }
        if distinct && !sink.seen.place(&[Value::Whole(at as i64), Value::Whole(k as i64), v], texts).1 {
            continue;
        }
        let state = &mut sink.states[at as usize * plan.totals.len() + k];
        state.count += 1;
        match total {
            Total::Count => {}
            Total::Sum | Total::Mean => match v {
                Value::Whole(x) => state.whole = state.whole.checked_add(x).expect("overflow"),
                Value::Real(x) => state.real += x,
                _ => {}
            },
            Total::Low => {
                if state.low.is_null() || v.order(state.low, texts).is_lt() {
                    state.low = v;
                }
            }
            Total::High => {
                if state.high.is_null() || v.order(state.high, texts).is_gt() {
                    state.high = v;
                }
            }
        }
    }
}

fn offer(job: &Job, k: usize, at: usize, row: &mut [Value], sink: &mut Sink, texts: &mut Texts) {
    let step = &job.plan.steps[k];
    let table = &job.tables[step.table];
    if !table.alive[at] {
        return;
    }
    sink.visited += 1;
    row[step.base..][..step.width].copy_from_slice(table.row(at));
    for &f in &step.filters {
        if !job.nodes.holds(f, row, texts) {
            return;
        }
    }
    if k + 1 == job.plan.steps.len() {
        collect(job, row, sink, texts);
    } else {
        run_step(job, k + 1, row, sink, texts);
    }
}

fn run_step(job: &Job, k: usize, row: &mut [Value], sink: &mut Sink, texts: &mut Texts) {
    let step = &job.plan.steps[k];
    let table = &job.tables[step.table];
    match step.access {
        Access::Scan => {
            for at in 0..table.alive.len() {
                offer(job, k, at, row, sink, texts);
            }
        }
        Access::Range { index, low, high } => {
            let mut found = vec![];
            table.indexes[index].tree.range(low, high, &mut found);
            for at in found {
                offer(job, k, at as usize, row, sink, texts);
            }
        }
        Access::Lookup { index, key } => {
            let Some(x) = job.nodes.eval(key, row, texts).key() else { return };
            let mut found = vec![];
            table.indexes[index].tree.range(x, x, &mut found);
            for at in found {
                offer(job, k, at as usize, row, sink, texts);
            }
        }
        Access::Hash { other, .. } => {
            let v = job.nodes.eval(other, row, texts);
            if v.is_null() {
                return;
            }
            let hash = v.hash(texts);
            let b = &job.built[k];
            let mut at = b.buckets[hash as usize & (b.buckets.len() - 1)];
            while at != NONE {
                let i = at as usize;
                if b.hashes[i] == hash && b.keys[i].same(v, texts) {
                    offer(job, k, b.rows[i] as usize, row, sink, texts);
                }
                at = b.next[i];
            }
        }
    }
}

struct Answer {
    labels: Vec<Span>,
    width: usize,
    cells: Vec<Value>,
    visited: usize,
}

fn finish_total(total: Total, s: State, kind: Option<Kind>) -> Value {
    match total {
        Total::Count => Value::Whole(s.count),
        Total::Sum => {
            if s.count == 0 {
                Value::Null
            } else if kind == Some(Kind::Whole) {
                Value::Whole(s.whole)
            } else {
                Value::Real(s.real + s.whole as f64)
            }
        }
        Total::Mean => if s.count == 0 { Value::Null } else { Value::Real((s.real + s.whole as f64) / s.count as f64) },
        Total::Low => s.low,
        Total::High => s.high,
    }
}

fn execute(plan: &Plan, planner: &Planner, tables: &[Table], texts: &mut Texts) -> Res<Answer> {
    let nodes = &planner.nodes;
    let slots = planner.slots.len();
    let mut built = vec![];
    for step in &plan.steps {
        built.push(build_side(step, &tables[step.table], nodes, slots, texts));
    }
    let mut sink = Sink { grouped: Rows::new(plan.groups.len()), seen: Rows::new(3), states: vec![], key: vec![], rows: vec![], visited: 0 };
    let mut row = vec![Value::Null; slots];
    let job = Job { plan, nodes, tables, built: &built };
    run_step(&job, 0, &mut row, &mut sink, texts);
    let width = plan.items.len();
    let full = width + plan.order.len();
    if plan.grouped {
        if plan.groups.is_empty() && sink.grouped.len() == 0 {
            sink.grouped.place(&[], texts);
            for _ in &plan.totals {
                sink.states.push(FRESH);
            }
        }
        let mut kinds = vec![];
        for &t in &plan.totals {
            kinds.push(planner.kind_of(t)?);
        }
        let mut group: Vec<Value> = vec![];
        for g in 0..sink.grouped.len() {
            group.clear();
            group.extend_from_slice(&sink.grouped.cells[g * plan.groups.len()..][..plan.groups.len()]);
            for (k, &t) in plan.totals.iter().enumerate() {
                let Expr::Aggregate { total, .. } = nodes.list[t as usize] else { continue };
                group.push(finish_total(total, sink.states[g * plan.totals.len() + k], kinds[k]));
            }
            if plan.having != NONE && !nodes.holds(plan.having, &group, texts) {
                continue;
            }
            for item in &plan.items {
                sink.rows.push(nodes.eval(item.expr, &group, texts));
            }
            for key in &plan.order {
                sink.rows.push(nodes.eval(key.expr, &group, texts));
            }
        }
    }
    let rows = &sink.rows[..];
    let mut chosen: Vec<u32> = vec![];
    if plan.distinct {
        let mut seen = Rows::new(width);
        for at in 0..rows.len() / full {
            if seen.place(&rows[at * full..][..width], texts).1 {
                chosen.push(at as u32);
            }
        }
    } else {
        chosen = (0..(rows.len() / full) as u32).collect();
    }
    if !plan.order.is_empty() {
        chosen.sort_by(|&a, &b| {
            let (x, y) = (&rows[a as usize * full + width..][..full - width], &rows[b as usize * full + width..][..full - width]);
            for k in 0..x.len() {
                let o = x[k].order(y[k], texts);
                if o != Ordering::Equal {
                    return if plan.order[k].down { o.reverse() } else { o };
                }
            }
            a.cmp(&b)
        });
    }
    let mut cells: Vec<Value> = vec![];
    let from = min(plan.offset, chosen.len());
    let count = min(plan.limit, chosen.len() - from);
    for &at in &chosen[from..][..count] {
        cells.extend_from_slice(&rows[at as usize * full..][..width]);
    }
    Ok(Answer { labels: plan.items.iter().map(|i| i.label).collect(), width, cells, visited: sink.visited })
}

fn explain(plan: &Plan, planner: &Planner, tables: &[Table], out: &mut String) {
    let nodes = &planner.nodes;
    for step in &plan.steps {
        let table = &tables[step.table];
        _ = write!(out, "  {}: ", table.name);
        match step.access {
            Access::Scan => _ = write!(out, "scan of {} rows", table.live),
            Access::Range { index, low, high } => {
                _ = write!(out, "index on {}", table.columns[table.indexes[index].column].name);
                if low != i64::MIN {
                    _ = write!(out, " from {low}");
                }
                if high != i64::MAX {
                    _ = write!(out, " to {high}");
                }
            }
            Access::Hash { own, other } => {
                out.push_str("hash of ");
                nodes.show(own, &planner.texts, out);
                out.push_str(" with ");
                nodes.show(other, &planner.texts, out);
            }
            Access::Lookup { index, key } => {
                _ = write!(out, "index on {} at ", table.columns[table.indexes[index].column].name);
                nodes.show(key, &planner.texts, out);
            }
        }
        for (k, &f) in step.filters.iter().enumerate() {
            out.push_str(if k == 0 { " where " } else { " and " });
            nodes.show(f, &planner.texts, out);
        }
        out.push('\n');
    }
    if plan.grouped {
        _ = writeln!(out, "  grouped by {} values into {} totals", plan.groups.len(), plan.totals.len());
    }
    if !plan.order.is_empty() {
        _ = writeln!(out, "  sorted by {} keys", plan.order.len());
    }
}

struct Database {
    tables: Vec<Table>,
    pool: String,
}

fn parse(text: &str, base: usize) -> Res<(Statement, Nodes)> {
    let mut parser = Parser { source: text, base, tokens: tokenize(text)?, at: 0, nodes: Nodes::new() };
    let statement = parser.statement()?;
    parser.end()?;
    Ok((statement, parser.nodes))
}

fn answer(tables: &[Table], pool: &str, text: &str, out: &mut String) -> Res<()> {
    let (statement, nodes) = parse(text, pool.len())?;
    let Statement::Query { select, explain: only } = statement else { return Err(Misplaced { what: "a change".to_string() }) };
    let mut planner = Planner { texts: Texts { base: pool, own: text.to_string() }, nodes, slots: vec![] };
    let plan = planner.plan(select, tables)?;
    if only {
        explain(&plan, &planner, tables, out);
        return Ok(());
    }
    let mut texts = Texts { base: pool, own: planner.texts.own.clone() };
    let found = execute(&plan, &planner, tables, &mut texts)?;
    print_answer(&found, &texts, out);
    Ok(())
}

fn matching(t: &Table, pool: &str, text: &str, nodes: Nodes, values: &[u32], filter: u32) -> Res<(Vec<u32>, Vec<Value>, String)> {
    let mut planner = Planner { texts: Texts { base: pool, own: text.to_string() }, nodes, slots: vec![] };
    planner.add_slots(t, EMPTY);
    for &v in values {
        planner.prepare(v)?;
    }
    if filter != NONE {
        planner.prepare(filter)?;
        planner.truth(filter)?;
    }
    let mut texts = Texts { base: pool, own: planner.texts.own.clone() };
    let mut rows = vec![];
    let mut made = vec![];
    for at in 0..t.alive.len() {
        if !t.alive[at] {
            continue;
        }
        if filter != NONE && !planner.nodes.holds(filter, t.row(at), &mut texts) {
            continue;
        }
        rows.push(at as u32);
        for &v in values {
            made.push(planner.nodes.eval(v, t.row(at), &mut texts));
        }
    }
    Ok((rows, made, texts.own))
}

impl Database {
    fn table(&self, name: &str) -> Res<usize> {
        self.tables.iter().position(|t| t.name == name).ok_or_else(|| UnknownTable { name: name.to_string() })
    }
    fn change(&mut self, text: &str, out: &mut String) -> Res<()> {
        let updates = text.starts_with("update") || text.starts_with("delete");
        let (statement, nodes) = parse(text, if updates { self.pool.len() } else { 0 })?;
        let base = if updates { self.pool.len() } else { 0 };
        let named = |s: Span| &text[s.at as usize - base..][..s.len as usize];
        match statement {
            Statement::Query { .. } => return Err(Misplaced { what: "a query".to_string() }),
            Statement::CreateTable { name, columns } => {
                if self.tables.iter().any(|t| t.name == named(name)) {
                    return Err(Taken { name: named(name).to_string() });
                }
                let columns = columns.iter().map(|c| Field { name: named(c.name).to_string(), kind: c.kind }).collect();
                self.tables.push(Table { name: named(name).to_string(), columns, cells: vec![], alive: vec![], live: 0, indexes: vec![] });
                _ = writeln!(out, "table {}", named(name));
            }
            Statement::CreateIndex { table, column } => {
                let t = self.table(named(table))?;
                let Some(c) = self.tables[t].find(named(column)) else { return Err(UnknownColumn { name: named(column).to_string() }) };
                self.tables[t].add_index(c);
                _ = writeln!(out, "index on {}.{}: {} keys", named(table), named(column), self.tables[t].indexes.last().unwrap().tree.len);
            }
            Statement::Insert { table, values, rows } => {
                let t = self.table(named(table))?;
                let width = self.tables[t].width();
                if values.len() != rows * width {
                    return Err(WrongCount { what: named(table).to_string(), takes: width, given: values.len() / rows });
                }
                let start = self.pool.len();
                self.pool.push_str(text);
                let mut texts = Texts { base: "", own: text.to_string() };
                let mut row = vec![];
                for r in 0..rows {
                    row.clear();
                    for k in 0..width {
                        let v = nodes.eval(values[r * width + k], &[], &mut texts);
                        if !fits(v.kind(), Some(self.tables[t].columns[k].kind)) {
                            return wrong_kinds("a value");
                        }
                        row.push(if let Value::Text(s) = v { Value::Text(Span { at: start as u32 + s.at, len: s.len }) } else { v });
                    }
                    self.tables[t].add(&row);
                }
                _ = writeln!(out, "{rows} rows added");
            }
            Statement::Update { table, settings, filter } => {
                let t = self.table(named(table))?;
                let mut columns = vec![];
                for s in &settings {
                    let Some(c) = self.tables[t].find(named(s.column)) else { return Err(UnknownColumn { name: named(s.column).to_string() }) };
                    columns.push(c);
                }
                let values: Vec<u32> = settings.iter().map(|s| s.value).collect();
                let start = self.pool.len();
                let (rows, made, own) = matching(&self.tables[t], &self.pool, text, nodes, &values, filter)?;
                self.pool.push_str(&own);
                for (k, at) in rows.iter().enumerate() {
                    for (j, c) in columns.iter().enumerate() {
                        self.tables[t].change(*at as usize, *c, made[k * columns.len() + j]);
                    }
                }
                _ = writeln!(out, "{} rows changed, {}", rows.len(), self.pool.len() - start > 0);
            }
            Statement::Delete { table, filter } => {
                let t = self.table(named(table))?;
                let (rows, _, _) = matching(&self.tables[t], &self.pool, text, nodes, &[], filter)?;
                for at in &rows {
                    self.tables[t].drop_row(*at as usize);
                }
                _ = writeln!(out, "{} rows deleted", rows.len());
            }
        }
        Ok(())
    }
}

const SHOWN: usize = 12;

fn print_answer(answer: &Answer, texts: &Texts, out: &mut String) {
    let count = answer.cells.len() / answer.width;
    let shown = min(count, SHOWN);
    let mut shows: Vec<String> = vec![];
    let mut widths: Vec<usize> = answer.labels.iter().map(|l| l.len as usize).collect();
    for at in 0..shown * answer.width {
        let mut text = String::new();
        answer.cells[at].show(texts, &mut text);
        let k = at % answer.width;
        widths[k] = max(widths[k], text.len());
        shows.push(text);
    }
    for (k, label) in answer.labels.iter().enumerate() {
        if k > 0 {
            out.push_str(" | ");
        }
        pad(texts.get(*label), widths[k], false, out);
    }
    out.push('\n');
    for (k, w) in widths.iter().enumerate() {
        if k > 0 {
            out.push_str("-+-");
        }
        for _ in 0..*w {
            out.push('-');
        }
    }
    out.push('\n');
    for (at, show) in shows.iter().enumerate() {
        let k = at % answer.width;
        if k > 0 {
            out.push_str(" | ");
        }
        let numeric = matches!(answer.cells[at], Value::Whole(_) | Value::Real(_));
        pad(show, widths[k], numeric, out);
        if k + 1 == answer.width {
            out.push('\n');
        }
    }
    let mut sum = 0u64;
    let mut text = String::new();
    for v in &answer.cells {
        text.clear();
        v.show(texts, &mut text);
        sum = sum.wrapping_mul(31).wrapping_add(hash_text(&text));
    }
    _ = writeln!(out, "{count} rows, {} visited, sum {sum:016x}", answer.visited);
}

fn pad(text: &str, width: usize, right: bool, out: &mut String) {
    if right {
        for _ in text.len()..width {
            out.push(' ');
        }
    }
    out.push_str(text);
    if !right {
        for _ in text.len()..width {
            out.push(' ');
        }
    }
}

struct Dice {
    state: u64,
}

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % sides
    }
}

const FIRST_NAMES: [&str; 12] = [
    "Ada", "Alan", "Barbara", "Claude", "Donald", "Edsger", "Frances", "Grace", "John", "Leslie",
    "Niklaus", "Tony"
];

const LAST_NAMES: [&str; 10] = [
    "Allen", "Backus", "Dijkstra", "Hoare", "Hopper", "Knuth", "Lamport", "Liskov", "Shannon",
    "Wirth"
];

const CITIES: [&str; 8] = [
    "Amsterdam",
    "Berlin",
    "Cambridge",
    "Geneva",
    "\"Den Haag, Centrum\"",
    "Paris",
    "Stockholm",
    "Zurich"
];

const COUNTRIES: [&str; 8] = ["NL", "DE", "UK", "CH", "NL", "FR", "SE", "CH"];
const GROUPS: [&str; 6] = ["books", "garden", "kitchen", "music", "tools", "toys"];

const ADJECTIVES: [&str; 7] = [
    "blue",
    "folding",
    "heavy",
    "quiet",
    "small",
    "\"so-called \"\"smart\"\"\"",
    "wooden"
];

const THINGS: [&str; 9] = [
    "chair", "drum", "hammer", "kettle", "lamp", "novel", "puzzle", "spade", "whistle"
];

const STATES: [&str; 4] = ["open", "paid", "sent", "returned"];

const SETUP: [&str; 4] = [
    "create table customers (id integer, name text, city text, country text, joined date, credit real)",
    "create table products (id integer, name text, category text, price real, stock integer)",
    "create table orders (id integer, customer integer, placed date, state text, gift boolean)",
    "create table lines (ordered integer, product integer, quantity integer, discount real)"
];

const INDEXES: [&str; 4] = [
    "create index on customers (id)",
    "create index on orders (placed)",
    "create index on lines (ordered)",
    "create index on orders (customer)"
];

const QUERIES: [&str; 26] = [
    "select count(*), min(joined), max(joined), avg(credit), sum(credit) from customers",
    "select country, count(*) as people, count(credit) as known, round(avg(credit)) as mean from customers group by country order by people desc, country",
    "select * from products where category = 'tools' and price < 30 order by price, id limit 10",
    "select category, count(*), min(price), max(price), sum(stock) from products group by category order by category",
    "select year(placed) as y, month(placed) as m, count(*) as n from orders group by y, m having count(*) > 700 order by y, m",
    "select state, gift, count(*) from orders group by state, gift order by 1, 2",
    "select c.name, count(*) as n from customers c join orders o on o.customer = c.id where c.country in ('CH', 'SE') and o.state <> 'returned' group by c.name order by n desc, c.name limit 8",
    "select p.category, sum(l.quantity * p.price * (1.0 - l.discount)) as revenue from lines l join products p on p.id = l.product group by p.category order by revenue desc",
    "select c.country, p.category, sum(l.quantity) as units from orders o join customers c on c.id = o.customer join lines l on l.ordered = o.id join products p on p.id = l.product where o.placed between date '2020-01-01' and date '2020-12-31' group by c.country, p.category order by units desc, c.country, p.category limit 12",
    "select o.id, c.name, sum(l.quantity * p.price) as total from orders o join customers c on c.id = o.customer join lines l on l.ordered = o.id join products p on p.id = l.product where o.placed >= date '2023-01-01' and o.state = 'open' group by o.id, c.name order by total desc, o.id limit 10",
    "select name, length(name) as size, upper(substr(name, 1, 4)) as short from products where name like '%smart%' and stock > 250 order by size desc, name, stock limit 9",
    "select distinct city, country from customers where name like 'A% %a%' order by city",
    "select case when price < 20 then 'cheap' when price < 100 then 'usual' else 'dear' end as class, count(*), avg(stock) from products group by class order by 2 desc",
    "select customer, count(distinct state) as states, count(distinct placed) as days, max(placed) - min(placed) as span from orders group by customer having count(*) >= 30 order by span desc, customer limit 10",
    "select count(*) from orders a, products b where a.id <= 40 and b.price * 2 > a.id * 9.5",
    "select id, coalesce(credit, -1.0), joined + 30 from customers where credit is null and joined < date '2011-06-01' order by id limit 8",
    "select lower(country) || '-' || city as place, count(*) from customers where not (credit > 100 and credit < 4000) group by place order by 2 desc, 1",
    "select l.product, sum(l.quantity) from lines l where l.discount = 0 group by l.product order by sum(l.quantity) desc, l.product limit 5",
    "select o.state, avg(l.quantity * 1.0), max(l.discount) from orders o join lines l on l.ordered = o.id where o.id % 7 = 3 group by o.state order by o.state",
    "select a.name, b.name, a.city from customers a join customers b on a.credit = b.credit where a.id < b.id order by a.id, b.id limit 10",
    "explain select c.name, p.name from customers c join orders o on o.customer = c.id join lines l on l.ordered = o.id join products p on l.product = p.id where o.placed = date '2021-03-04' and c.credit > 10 * 40 + 1 and p.price > 5",
    "explain select state, count(*) from orders where placed > date '2022-01-01' and placed <= date '2022-01-31' and not gift group by state order by 2",
    "select nothing from customers",
    "select sum(name) from customers",
    "select c.name from customers c join products c on c.id = c.id",
    "select id from customers where credit > 5 group by country"
];

const CHANGES: [&str; 7] = [
    "insert into customers values (100001, 'Konrad Zuse', 'Berlin', 'DE', date '2021-05-12', 1941.0), (100002, 'Emmy Noether', 'Erlangen', 'DE', date '2022-03-23', null)",
    "update orders set state = 'paid', placed = placed + 1 where state = 'open' and placed < date '2020-02-01'",
    "delete from lines where discount > 0.27",
    "update products set price = price * 1.05, stock = stock + 10 where category = 'music' or stock < 5",
    "delete from orders where state = 'returned' and gift",
    "insert into products values (1, 2)",
    "delete from nowhere"
];


fn customers(count: usize, dice: &mut Dice) -> String {
    let mut text = String::new();
    for id in 1..=count {
        let (first, last) = (FIRST_NAMES[dice.roll(12) as usize], LAST_NAMES[dice.roll(10) as usize]);
        let place = dice.roll(8) as usize;
        let (y, m, d) = date_of(15000 + dice.roll(3000) as i32);
        _ = write!(text, "{id},{first} {last},{},{},{y:04}-{m:02}-{d:02},", CITIES[place], COUNTRIES[place]);
        if dice.roll(10) != 0 {
            _ = write!(text, "{}.{:02}", dice.roll(5000), dice.roll(100));
        }
        text.push('\n');
    }
    text
}

fn products(count: usize, dice: &mut Dice) -> String {
    let mut text = String::new();
    for id in 1..=count {
        let thing = THINGS[dice.roll(9) as usize];
        let adjective = ADJECTIVES[dice.roll(7) as usize];
        let group = GROUPS[dice.roll(6) as usize];
        if adjective.ends_with('"') {
            _ = write!(text, "{id},{} {thing}\",{group},", &adjective[..adjective.len() - 1]);
        } else {
            _ = write!(text, "{id},{adjective} {thing},{group},");
        }
        _ = writeln!(text, "{}.{:02},{}", dice.roll(200), dice.roll(100), dice.roll(500));
    }
    text
}

fn orders(count: usize, customers: usize, dice: &mut Dice) -> String {
    let mut text = String::new();
    for id in 1..=count {
        let (y, m, d) = date_of(18000 + dice.roll(1500) as i32);
        _ = writeln!(text, "{id},{},{y:04}-{m:02}-{d:02},{},{}", 1 + dice.roll(customers as u64), STATES[dice.roll(4) as usize], dice.roll(3) == 0);
    }
    text
}

fn lines(count: usize, orders: usize, products: usize, dice: &mut Dice) -> String {
    let mut text = String::new();
    for _ in 0..count {
        _ = writeln!(text, "{},{},{},0.{:02}", 1 + dice.roll(orders as u64), 1 + dice.roll(products as u64), 1 + dice.roll(9), dice.roll(30));
    }
    text
}

fn main() {
    let scale = std::env::args().nth(1).map_or(4, |a| a.parse().unwrap_or(1));
    let mut dice = Dice { state: 7 };
    let mut db = Database { tables: vec![], pool: String::new() };
    let mut out = String::new();
    let stdout = std::io::stdout();
    let mut stdout = std::io::BufWriter::new(stdout.lock());
    for text in SETUP {
        db.change(text, &mut out).unwrap_or_else(|e| _ = writeln!(out, "error: {e}"));
    }
    let (people, things, bought) = (1000 * scale, 250 * scale, 12000 * scale);
    let sources = [customers(people, &mut dice), products(things, &mut dice), orders(bought, people, &mut dice), lines(3 * bought, bought, things, &mut dice)];
    for (k, text) in sources.iter().enumerate() {
        let mut unquoted = String::new();
        let bad = load_csv(&mut db.tables[k], text, db.pool.len(), &mut unquoted);
        db.pool.push_str(text);
        db.pool.push_str(&unquoted);
        _ = writeln!(out, "{}: {} rows, {bad} bad fields", db.tables[k].name, db.tables[k].live);
    }
    for round in 0..3 {
        if round == 1 {
            for text in INDEXES {
                db.change(text, &mut out).unwrap_or_else(|e| _ = writeln!(out, "error: {e}"));
            }
        }
        if round == 2 {
            for text in CHANGES {
                db.change(text, &mut out).unwrap_or_else(|e| _ = writeln!(out, "error: {e}"));
            }
        }
        _ = writeln!(stdout, "{out}");
        out.clear();
        for text in QUERIES {
            let mut shown = String::new();
            answer(&db.tables, &db.pool, text, &mut shown).unwrap_or_else(|e| _ = writeln!(shown, "error: {e}"));
            _ = write!(stdout, "> {text}\n{shown}");
        }
    }
}
