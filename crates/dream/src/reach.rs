use crate::closure::Scanned;
use dream_ast::attribute::{FOR_ALL, FOR_STD, is_of_the_language};
use dream_ast::{Token, TokenKind};
use dream_base::packages::{Packages, Reach};
use dream_base::par::{par_map, par_map_large};
use dream_base::unread::{Hint, Hints, NotChecked, Sort, Unread};
use dream_base::{FxHashMap, FxHashSet, StableHasher, Symbol, Text, sym};
use dream_parse::glance::{Glance, Kind, Leaf, Piece, Word, word};
use dream_parse::lexer;
use std::ops::Range;
use std::sync::LazyLock;

const ASKED_FOR_BY_THE_LANGUAGE: [&str; 8] = ["iter", "iter_mut", "into_iter", "from_iter", "from_chars", "new", "unbox", "next"];
const KEPT_BY: [Symbol; 9] = [sym::LANG, sym::GIVES_BACK, sym::SYMBOL, sym::WEAK, sym::SECTION, sym::THREAD, sym::AT_LOAD, sym::AT_UNLOAD, sym::NATIVE];

const SHAPING: [&str; 3] = ["c", "cores", "jni"];

struct Attributes {
    known: FxHashSet<Word>,
    keeping: FxHashSet<Word>,
    root: Word,
    std: Word,
    shaping: [Word; 3],
}

static ATTRIBUTES: LazyLock<Attributes> = LazyLock::new(|| Attributes {
    known: FOR_ALL.iter().chain(&FOR_STD).chain([&sym::DERIVE, &sym::TRUSTED, &sym::SMALL]).map(|s| s.stable_hash()).collect(),
    keeping: KEPT_BY.iter().map(|s| s.stable_hash()).collect(),
    root: sym::ROOT.stable_hash(),
    std: word("std"),
    shaping: SHAPING.map(word),
});

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Bind {
    Piece(u32),
    Leaf(u32),
    Module(u32),
}

struct File<'a> {
    scan: &'a Scanned,
    glance: &'a Glance,
    home: u32,
    pieces: u32,
    members: u32,
    leaves: u32,
}

#[derive(Default)]
struct Home<'a> {
    name: &'a str,
    files: Vec<u32>,
    scope: Vec<(Word, Bind)>,
    makes: Vec<u32>,
    is_open: bool,
}

#[derive(Clone, Copy)]
struct Waiting {
    piece: u32,
    left: u32,
}

#[derive(Clone)]
struct Ask {
    file: u32,
    range: Range<u32>,
}

#[derive(Default)]
struct Heard {
    binds: Vec<Bind>,
    names: Vec<Word>,
}

struct Program<'a> {
    packages: &'a Packages,
    files: Vec<File<'a>>,
    homes: Vec<Home<'a>>,
    by_name: FxHashMap<Word, u32>,
    pieces: Vec<(u32, u32)>,
    members: Vec<(u32, u32)>,
    leaves: Vec<(u32, u32)>,
    known: Known,
}

#[derive(Default)]
struct Known {
    is_read: Vec<bool>,
    is_member_read: Vec<bool>,
    is_leaf_read: Vec<bool>,
    names: FxHashSet<Word>,
    awaited: FxHashMap<Word, Vec<Bind>>,
    awaited_members: FxHashMap<Word, Vec<u32>>,
    waiting: Vec<Waiting>,
    waits_for: FxHashMap<u32, Vec<u32>>,
    asked: Vec<Ask>,
}

pub fn derives(name: &str) -> Word {
    word(&format!("derive_{}", dream_expand::snake(name)))
}

fn is_a_type(kind: Kind) -> bool {
    matches!(kind, Kind::Struct | Kind::Enum | Kind::Trait | Kind::Service)
}

fn is_a_name(t: &Token) -> bool {
    matches!(t.kind, TokenKind::Ident | TokenKind::KwType | TokenKind::KwMacro)
}

impl<'a> Program<'a> {
    fn new(packages: &'a Packages, found: &'a [Scanned]) -> Program<'a> {
        let mut out = Program { packages, files: vec![], homes: vec![], by_name: FxHashMap::default(), pieces: vec![], members: vec![], leaves: vec![], known: Known::default() };
        for (i, scan) in found.iter().enumerate() {
            let glance = &scan.glance;
            let home = out.home(scan.home());
            out.homes[home as usize].files.push(i as u32);
            out.files.push(File { scan, glance, home, pieces: out.pieces.len() as u32, members: out.members.len() as u32, leaves: out.leaves.len() as u32 });
            out.pieces.extend((0..glance.root.len() as u32).map(|p| (i as u32, p)));
            out.members.extend((0..glance.members.len() as u32).map(|p| (i as u32, p)));
            out.leaves.extend((0..glance.leaves.len() as u32).map(|p| (i as u32, p)));
        }
        let scopes = par_map(out.homes.len(), 32, |h| out.scope(h as u32));
        for (home, (scope, makes)) in out.homes.iter_mut().zip(scopes) {
            home.scope.extend(scope);
            home.scope.sort_unstable();
            home.makes = makes;
        }
        out.known = Known { is_read: vec![false; out.pieces.len()], is_member_read: vec![false; out.members.len()], is_leaf_read: vec![false; out.leaves.len()], ..Known::default() };
        out
    }

    fn home(&mut self, module: &'a str) -> u32 {
        let at = word(module);
        if let Some(h) = self.by_name.get(&at) {
            return *h;
        }
        let h = self.homes.len() as u32;
        self.homes.push(Home { name: module, ..Home::default() });
        self.by_name.insert(at, h);
        if let Some((parent, own)) = module.rsplit_once('.') {
            let parent = self.home(parent);
            self.homes[parent as usize].scope.push((word(own), Bind::Module(h)));
        }
        h
    }

    fn scope(&self, home: u32) -> (Vec<(Word, Bind)>, Vec<u32>) {
        let (mut scope, mut makes) = (vec![], vec![]);
        for f in &self.homes[home as usize].files {
            let file = &self.files[*f as usize];
            for (i, p) in (file.pieces..).zip(&file.glance.root) {
                match p.kind {
                    Kind::Impl | Kind::Test | Kind::Foreign | Kind::Use | Kind::Broken => {}
                    Kind::Call => makes.push(i),
                    _ => scope.push((p.name, Bind::Piece(i))),
                }
                if p.kind == Kind::Enum {
                    scope.extend(file.glance.members[p.members.start as usize..p.members.end as usize].iter().map(|v| (v.name, Bind::Piece(i))));
                }
                if p.kind != Kind::Call && file.has_a_macro(p) {
                    makes.push(i);
                }
            }
            scope.extend((file.leaves..).zip(&file.glance.leaves).map(|(i, l)| (l.name, Bind::Leaf(i))));
        }
        (scope, makes)
    }

    fn piece(&self, i: u32) -> (&File<'a>, &'a Piece) {
        let (file, at) = self.pieces[i as usize];
        let file = &self.files[file as usize];
        (file, &file.glance.root[at as usize])
    }

    fn in_scope(&self, home: u32, name: Word) -> impl Iterator<Item = Bind> {
        let scope = &self.homes[home as usize].scope;
        scope[scope.partition_point(|b| b.0 < name)..].iter().take_while(move |b| b.0 == name).map(|b| b.1)
    }

    fn first(&self, home: u32, name: &str) -> Option<u32> {
        match self.packages.reach(self.homes[home as usize].name, name) {
            Reach::Module(global) => self.by_name.get(&word(&global)).copied(),
            _ => None,
        }
    }

    fn target(&self, leaf: u32) -> Vec<Bind> {
        let (file, at) = self.leaves[leaf as usize];
        let file = &self.files[file as usize];
        let path = file.glance.path(&file.glance.leaves[at as usize]);
        let derived = file.scan.derived[at as usize];
        let first = file.scan.firsts.iter().find(|f| f.0 == path[0].word).and_then(|f| self.by_name.get(&f.1));
        let Some(mut at) = first.copied() else { return vec![] };
        let mut found = vec![Bind::Module(at)];
        for (i, part) in path.iter().enumerate().skip(1) {
            found = self.in_scope(at, part.word).collect();
            if i + 1 == path.len() && derived != 0 {
                found.extend(self.in_scope(at, derived));
            }
            match found.iter().find_map(|b| if let Bind::Module(m) = b { Some(*m) } else { None }) {
                Some(m) => at = m,
                None => return found,
            }
        }
        found
    }

    fn module_of(&self, binds: &[Bind]) -> Option<u32> {
        for b in binds {
            match b {
                Bind::Module(m) => return Some(*m),
                Bind::Leaf(l) => {
                    if let Some(m) = self.target(*l).iter().find_map(|b| if let Bind::Module(m) = b { Some(*m) } else { None }) {
                        return Some(m);
                    }
                }
                Bind::Piece(_) => {}
            }
        }
        None
    }

    fn named(&self, home: u32, words: &[(Word, bool)], is_wanted: impl Fn(&Piece) -> bool) -> Vec<u32> {
        let (mut out, mut at) = (vec![], None);
        for (w, follows_a_dot) in words {
            let from = if *follows_a_dot { at } else { Some(home) };
            let Some(from) = from else { continue };
            let binds: Vec<Bind> = self.in_scope(from, *w).collect();
            at = self.module_of(&binds);
            let mut left = binds;
            let mut seen = 0;
            while let Some(b) = left.pop() {
                seen += 1;
                match b {
                    Bind::Piece(p) if is_wanted(self.piece(p).1) => out.push(p),
                    Bind::Leaf(l) if seen < 32 => left.extend(self.target(l)),
                    _ => {}
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn read(&self, ask: &Ask) -> Heard {
        let file = &self.files[ask.file as usize];
        let lexed = lexer::lex(&file.scan.text()[ask.range.start as usize..ask.range.end as usize], 0);
        let tokens = &lexed.tokens;
        let is_open = lexed.sites.iter().any(|s| match tokens[*s as usize].kind {
            TokenKind::At => tokens.get(*s as usize + 1).is_some_and(|t| t.kind != TokenKind::Ident || t.sym() == sym::DERIVE || !is_of_the_language(t.sym())),
            _ => true,
        }) || tokens.iter().take(4).any(|t| matches!(t.kind, TokenKind::KwMacro | TokenKind::KwComptime));
        let mut out = Heard::default();
        let mut heard: FxHashSet<(u32, Word)> = FxHashSet::default();
        let mut own: Vec<(Word, u32)> = vec![];
        let mut at: Option<u32> = None;
        let mut until = 0;
        let mut i = 0;
        while i < tokens.len() {
            let t = &tokens[i];
            if t.kind == TokenKind::At {
                let open = tokens[i..].iter().position(|t| !matches!(t.kind, TokenKind::At | TokenKind::Ident | TokenKind::Dot)).map_or(tokens.len(), |n| i + n);
                until = tokens.get(open).filter(|t| t.kind == TokenKind::LParen).map_or(until, |t| t.close_index());
            }
            if t.kind == TokenKind::KwUse {
                i = self.read_import(file.home, tokens, i + 1, None, &mut own, &mut out);
                continue;
            }
            i += 1;
            let follows_a_dot = i > 1 && tokens[i - 2].kind == TokenKind::Dot;
            if !is_a_name(t) && !(t.kind.is_keyword() && (follows_a_dot || is_open)) {
                continue;
            }
            let name = t.sym();
            if follows_a_dot || is_open || i <= until {
                out.names.push(name.stable_hash());
            }
            if i <= until {
                out.binds.extend(self.in_scope(file.home, derives(name.as_str())));
            }
            let from = if follows_a_dot { at } else { Some(file.home) };
            at = None;
            let next = tokens.get(i).map(|t| t.kind);
            if next == Some(TokenKind::Colon) && !follows_a_dot && !is_open {
                continue;
            }
            let Some(from) = from else { continue };
            if !heard.insert((from, name.stable_hash())) && next != Some(TokenKind::Dot) {
                continue;
            }
            let first = out.binds.len();
            out.binds.extend(self.in_scope(from, name.stable_hash()));
            if next == Some(TokenKind::Dot) {
                let is_own = |o: &&(Word, u32)| !follows_a_dot && o.0 == name.stable_hash();
                at = own.iter().rev().find(is_own).map(|o| o.1).or_else(|| self.module_of(&out.binds[first..]));
                if at.is_none() && first == out.binds.len() && !follows_a_dot {
                    at = self.first(file.home, name.as_str());
                }
            }
        }
        out.binds.sort_unstable();
        out.binds.dedup();
        out.names.sort_unstable();
        out.names.dedup();
        out
    }

    fn read_import(&self, home: u32, tokens: &[Token], mut i: usize, mut at: Option<u32>, own: &mut Vec<(Word, u32)>, out: &mut Heard) -> usize {
        let mut is_first = at.is_none();
        let mut last = 0;
        while let Some(t) = tokens.get(i) {
            match t.kind {
                _ if is_a_name(t) => {
                    let binds: Vec<Bind> = match at {
                        None if is_first => self.first(home, t.sym().as_str()).map(Bind::Module).into_iter().collect(),
                        None => vec![],
                        Some(m) => self.in_scope(m, t.sym().stable_hash()).collect(),
                    };
                    is_first = false;
                    last = t.sym().stable_hash();
                    at = self.module_of(&binds);
                    out.binds.extend(binds);
                }
                TokenKind::Dot => {}
                TokenKind::LBrace => {
                    let end = t.close_index();
                    i += 1;
                    while i < end {
                        i = if tokens[i].kind == TokenKind::Comma { i + 1 } else { self.read_import(home, tokens, i, at, own, out).max(i + 1) };
                    }
                    return end + 1;
                }
                TokenKind::KwAs => {
                    last = tokens.get(i + 1).filter(|t| is_a_name(t)).map_or(0, |t| t.sym().stable_hash());
                    i += 2;
                    break;
                }
                _ => break,
            }
            i += 1;
            if tokens.get(i).is_some_and(|t| t.nl && t.kind != TokenKind::Dot) {
                break;
            }
        }
        own.extend(at.map(|m| (last, m)));
        i
    }

    fn open(&mut self, home: u32) {
        if !std::mem::replace(&mut self.homes[home as usize].is_open, true) {
            for p in std::mem::take(&mut self.homes[home as usize].makes) {
                self.reach(Bind::Piece(p));
            }
        }
    }

    fn reach(&mut self, b: Bind) {
        match b {
            Bind::Module(m) => self.open(m),
            Bind::Leaf(l) => {
                if !std::mem::replace(&mut self.known.is_leaf_read[l as usize], true) {
                    let home = self.files[self.leaves[l as usize].0 as usize].home;
                    self.open(home);
                    for t in self.target(l) {
                        self.reach(t);
                    }
                }
            }
            Bind::Piece(p) => {
                if std::mem::replace(&mut self.known.is_read[p as usize], true) {
                    return;
                }
                let (file, piece) = self.piece(p);
                let home = file.home;
                let range = if piece.kind == Kind::Impl && piece.name == 0 { piece.lo..piece.inside.start.max(piece.lo + 1) - 1 } else { piece.lo..piece.hi };
                self.known.asked.push(Ask { file: self.pieces[p as usize].0, range });
                self.open(home);
                for w in self.known.waits_for.remove(&p).unwrap_or_default() {
                    let waiting = &mut self.known.waiting[w as usize];
                    waiting.left -= 1;
                    if waiting.left == 0 {
                        self.is_ready(self.known.waiting[w as usize].piece);
                    }
                }
            }
        }
    }

    fn is_ready(&mut self, p: u32) {
        let (file, piece) = self.piece(p);
        if piece.kind != Kind::Impl || piece.name != 0 {
            return self.reach(Bind::Piece(p));
        }
        let glance = file.glance;
        let first = file.members;
        let is_whole = file.home == 0 || self.must_ask(file);
        for i in piece.members.clone() {
            let m = &glance.members[i as usize];
            if !is_whole && m.kind == Kind::Fn && m.attributes.is_empty() && !self.known.names.contains(&m.name) {
                self.known.awaited_members.entry(m.name).or_default().push(first + i);
            } else {
                self.reach_member(p, first + i);
            }
        }
    }

    fn reach_member(&mut self, piece: u32, m: u32) {
        if std::mem::replace(&mut self.known.is_member_read[m as usize], true) {
            return;
        }
        self.reach(Bind::Piece(piece));
        let (file, at) = self.members[m as usize];
        let member = &self.files[file as usize].glance.members[at as usize];
        self.known.asked.push(Ask { file, range: member.lo..member.hi });
    }

    fn piece_around(&self, m: u32) -> u32 {
        let (file, at) = self.members[m as usize];
        let file = &self.files[file as usize];
        let lo = file.glance.members[at as usize].lo;
        file.pieces + file.glance.root.partition_point(|p| p.lo <= lo) as u32 - 1
    }

    fn hear(&mut self, name: Word) {
        if !self.known.names.insert(name) {
            return;
        }
        for m in self.known.awaited_members.remove(&name).unwrap_or_default() {
            self.reach_member(self.piece_around(m), m);
        }
        for b in self.known.awaited.remove(&name).unwrap_or_default() {
            self.reach(b);
        }
    }

    fn must_ask(&self, file: &File) -> bool {
        self.packages.member_of(file.scan.home()).is_some_and(|m| !m.is_vouched_for && !m.is_ours)
    }

    fn begin(&mut self) {
        let needs = par_map(self.files.len(), 16, |f| {
            let file = &self.files[f];
            let mut out: Vec<(Bind, Option<Vec<u32>>)> = vec![];
            let is_whole = file.home == 0 || self.must_ask(file);
            out.extend((file.leaves..).zip(&file.glance.leaves).filter(|(_, l)| file.shapes_the_program(l)).map(|(i, _)| (Bind::Leaf(i), None)));
            for (i, p) in (file.pieces..).zip(&file.glance.root) {
                let i = Bind::Piece(i);
                let words = |r: &Range<u32>| &file.glance.words[r.start as usize..r.end as usize];
                let has = |of: &dyn Fn(&Word) -> bool| words(&p.attributes).iter().any(|w| of(&w.0));
                match p.kind {
                    Kind::Foreign | Kind::Broken => out.push((i, Some(vec![]))),
                    _ if is_whole && !matches!(p.kind, Kind::Test | Kind::Use) => out.push((i, Some(vec![]))),
                    _ if has(&|w| ATTRIBUTES.keeping.contains(w)) => out.push((i, Some(vec![]))),
                    Kind::Impl if has(&|w| *w == ATTRIBUTES.root) => {
                        let services = self.named(file.home, words(&p.of), |p| p.kind == Kind::Service);
                        out.push((i, Some(services)));
                    }
                    Kind::Impl => out.push((i, Some(self.named(file.home, words(&p.of), |p| is_a_type(p.kind))))),
                    Kind::Law => out.push((i, Some(self.named(file.home, words(&p.of), |p| p.kind == Kind::Fn)))),
                    Kind::Trait => out.push((i, None)),
                    _ => {}
                }
            }
            out
        });
        for (bind, needs) in needs.into_iter().flatten() {
            let Bind::Piece(piece) = bind else {
                if let Bind::Leaf(l) = bind {
                    self.known.is_leaf_read[l as usize] = true;
                }
                continue;
            };
            let Some(needs) = needs else {
                let (file, p) = self.piece(piece);
                let names: Vec<Word> = file.glance.members[p.members.start as usize..p.members.end as usize].iter().map(|m| m.name).collect();
                names.into_iter().for_each(|n| self.known.awaited.entry(n).or_default().push(Bind::Piece(piece)));
                continue;
            };
            let left: Vec<u32> = needs.into_iter().filter(|n| !self.known.is_read[*n as usize]).collect();
            if left.is_empty() {
                self.is_ready(piece);
                continue;
            }
            let w = self.known.waiting.len() as u32;
            self.known.waiting.push(Waiting { piece, left: left.len() as u32 });
            left.into_iter().for_each(|n| self.known.waits_for.entry(n).or_default().push(w));
        }
    }

    fn follow(&mut self) {
        while !self.known.asked.is_empty() {
            let asked = std::mem::take(&mut self.known.asked);
            let read = if asked.len() < 8 { asked.iter().map(|a| self.read(a)).collect() } else { par_map(asked.len(), 8, |i| self.read(&asked[i])) };
            for r in read {
                r.binds.into_iter().for_each(|b| self.reach(b));
                r.names.into_iter().for_each(|n| self.hear(n));
            }
        }
    }

    fn view(&self, f: u32) -> (Option<Text>, usize) {
        let file = &self.files[f as usize];
        let glance = file.glance;
        let is_present = self.homes[file.home as usize].is_open;
        let is_read = |i: usize| self.known.is_read[file.pieces as usize + i];
        let is_kept = |i: usize| self.known.is_leaf_read[file.leaves as usize + i];
        let has_any = (0..glance.root.len()).any(is_read) || (0..glance.leaves.len()).any(is_kept);
        if !has_any && !(is_present && self.homes[file.home as usize].files[0] == f) {
            return (None, glance.len as usize);
        }
        let text = file.scan.text();
        let mut left_out: Vec<Range<u32>> = vec![];
        for (i, p) in glance.root.iter().enumerate() {
            match p.kind {
                Kind::Use => {
                    let leaves = p.members.start as usize..p.members.end as usize;
                    if !leaves.clone().any(is_kept) {
                        left_out.push(p.lo..p.hi);
                        continue;
                    }
                    let first = glance.groups.partition_point(|g| g.leaves.end <= p.members.start);
                    let groups = glance.groups[first..].iter().take_while(|g| g.leaves.start < p.members.end).filter(|g| !(g.leaves.start as usize..g.leaves.end as usize).any(is_kept)).map(|g| g.lo..g.hi);
                    let single = leaves.filter(|l| !is_kept(*l)).map(|l| glance.leaves[l].lo..glance.leaves[l].hi);
                    left_out.extend(groups.chain(single).map(|r| r.start..self.past_a_comma(text, r.end)));
                }
                _ if !is_read(i) => left_out.push(p.lo..p.hi),
                Kind::Impl if p.name == 0 => left_out.extend((p.members.start as usize..p.members.end as usize).filter(|m| !self.known.is_member_read[file.members as usize + m]).map(|m| glance.members[m].lo..glance.members[m].hi)),
                _ => {}
            }
        }
        if left_out.is_empty() {
            return (Some(text.clone()), 0);
        }
        let mut out = text.as_bytes().to_vec();
        let size = left_out.iter().map(|r| r.len()).sum();
        for r in left_out {
            out[r.start as usize..r.end as usize].iter_mut().for_each(|c| *c = if *c == b'\n' { b'\n' } else { b' ' });
        }
        (String::from_utf8(out).ok().map(Into::into), size)
    }
    fn past_a_comma(&self, text: &str, end: u32) -> u32 {
        let rest = &text.as_bytes()[end as usize..];
        let blanks = rest.iter().take_while(|c| c.is_ascii_whitespace()).count();
        if rest.get(blanks) == Some(&b',') { end + blanks as u32 + 1 } else { end }
    }

    fn may_make_an_impl(&self, p: u32) -> bool {
        let mut left = vec![p];
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        while let Some(p) = left.pop() {
            let (file, piece) = self.piece(p);
            if !seen.insert(p) {
                continue;
            }
            if piece.names_impl || seen.len() > 1024 {
                return true;
            }
            let words = |r: &Range<u32>| &file.glance.words[r.start as usize..r.end as usize];
            let is_wanted = |p: &Piece| p.kind == Kind::Macro || p.kind == Kind::Fn && !p.of.is_empty();
            left.extend(self.named(file.home, words(&piece.of), is_wanted));
            left.extend(self.named(file.home, words(&piece.attributes), is_wanted));
        }
        false
    }

    fn not_checked(&self) -> NotChecked {
        let is_own = |f: &File| f.scan.home() != "std" && !f.scan.home().starts_with("std.") && self.packages.member_of(f.scan.home()).is_none_or(|m| m.is_ours);
        let left_in = |f: &File| {
            let pieces = f.glance.root.iter().zip(&self.known.is_read[f.pieces as usize..]).filter(|(p, is_read)| !**is_read && !matches!(p.kind, Kind::Use | Kind::Test | Kind::Impl)).count();
            let members = |p: &Piece| (p.members.start..p.members.end).filter(|m| !self.known.is_member_read[(f.members + m) as usize]).count();
            pieces + f.glance.root.iter().filter(|p| p.kind == Kind::Impl).map(members).sum::<usize>()
        };
        let left = self.files.iter().filter(|f| is_own(f)).map(left_in).filter(|n| *n > 0);
        left.fold(NotChecked::default(), |all, n| NotChecked { items: all.items + n as u32, files: all.files + 1 })
    }

    fn unread(&self, views: &[Option<Text>]) -> Unread {
        let mut out = Unread::of_a_part(FxHashMap::default(), self.not_checked());
        out.makes_more = self.homes.iter().flat_map(|h| &h.makes).any(|p| self.may_make_an_impl(*p));
        for (f, file) in self.files.iter().enumerate() {
            let Some(view) = &views[f] else {
                out.module(file.scan.home());
                continue;
            };
            let name = word(self.homes[file.home as usize].name);
            if !std::ptr::eq(view.as_ptr(), file.scan.text().as_ptr()) {
                out.written.insert(dream_base::system::shown(&file.scan.path).into(), file.scan.text().clone());
            }
            for (_, p) in file.glance.root.iter().enumerate().filter(|(i, p)| !self.known.is_read[file.pieces as usize + i] && !matches!(p.kind, Kind::Use | Kind::Test)) {
                if p.kind == Kind::Impl { out.has_impls(name) } else { out.name(name, p.name) }
            }
            for (i, l) in file.glance.leaves.iter().enumerate() {
                if !self.known.is_leaf_read[file.leaves as usize + i] {
                    out.name(name, l.name);
                }
            }
        }
        for m in self.known.awaited_members.values().flatten() {
            let (_, piece) = self.piece(self.piece_around(*m));
            let (file, at) = self.members[*m as usize];
            let glance = self.files[file as usize].glance;
            for (of, _) in &glance.words[piece.of.start as usize..piece.of.end as usize] {
                out.member(*of, glance.members[at as usize].name);
            }
        }
        out
    }
}

impl File<'_> {
    fn shapes_the_program(&self, leaf: &Leaf) -> bool {
        self.names_in_std(leaf, &ATTRIBUTES.shaping)
    }
    fn names_in_std(&self, leaf: &Leaf, modules: &[Word]) -> bool {
        matches!(self.glance.path(leaf), [first, second, ..] if first.word == ATTRIBUTES.std && modules.contains(&second.word))
    }
    fn has_a_macro(&self, p: &Piece) -> bool {
        self.glance.words[p.attributes.start as usize..p.attributes.end as usize].iter().any(|w| !w.1 && !ATTRIBUTES.known.contains(&w.0))
    }
}

pub struct Reached {
    pub views: Vec<Option<Text>>,
    pub left_out: usize,
    pub unread: Unread,
    pub read: Read,
}

#[derive(Default)]
pub struct Read {
    pieces: Vec<bool>,
    members: Vec<bool>,
    leaves: Vec<bool>,
}

pub struct Seen {
    pub files: Vec<Scanned>,
    pub read: Read,
}
impl Seen {
    fn any<'a>(&'a self, mut of: impl FnMut(&'a Scanned, &'a Glance, [&'a [bool]; 3])) {
        let mut left = [&self.read.pieces[..], &self.read.members, &self.read.leaves];
        for f in &self.files {
            let g = &f.glance;
            let counts = [g.root.len(), g.members.len(), g.leaves.len()];
            let here = [0, 1, 2].map(|i| left[i].split_at(counts[i]));
            left = here.map(|h| h.1);
            of(f, g, here.map(|h| h.0));
        }
    }
}
fn left_out<'a, T>(all: &'a [T], read: &'a [bool]) -> impl Iterator<Item = &'a T> {
    all.iter().zip(read).filter(|x| !x.1).map(|x| x.0)
}
impl Hints for Seen {
    fn offer(&self, hint: Hint, to: &mut dyn FnMut(&str, Symbol, Sort)) {
        let mut found: Vec<(&str, Symbol, Sort)> = vec![];
        self.any(|f, g, [pieces, members, leaves]| match hint {
            Hint::Anywhere { name } => found.extend(left_out(&g.root, pieces).filter(|p| p.is_pub && p.name == name.stable_hash()).filter_map(|p| Some((f.home(), name, sort_of(p.kind)?)))),
            Hint::Name { module } if module == word(f.home()) => {
                let (at, text) = (f.home(), f.text());
                found.extend(left_out(&g.root, pieces).filter_map(|p| Some((at, name_of(text, p), sort_of(p.kind)?))));
                found.extend(left_out(&g.leaves, leaves).filter_map(|l| g.path(l).last()).map(|r| (at, Symbol::intern(&text[r.lo as usize..r.hi as usize]), Sort::Any)));
            }
            Hint::Name { .. } => {}
            Hint::Member { of } => {
                let impls = g.root.iter().filter(|p| p.kind == Kind::Impl && p.name == 0 && g.words[p.of.start as usize..p.of.end as usize].iter().any(|w| w.0 == of.stable_hash()));
                let members = |p: &Piece| {
                    let r = p.members.start as usize..p.members.end as usize;
                    left_out(&g.members[r.clone()], &members[r])
                };
                found.extend(impls.flat_map(members).map(|m| (f.home(), name_of(f.text(), m), Sort::Value)));
            }
        });
        found.into_iter().filter(|f| f.1 != sym::EMPTY).for_each(|(at, name, sort)| to(at, name, sort));
    }
    fn fingerprint(&self) -> u64 {
        let mut out = StableHasher::default();
        self.any(|f, g, [pieces, members, leaves]| {
            out.str(f.home());
            for p in left_out(&g.root, pieces) {
                out.u64(p.name);
                out.u64(p.kind as u64 * 2 + p.is_pub as u64);
            }
            left_out(&g.members, members).for_each(|m| _ = out.u64(m.name));
            left_out(&g.leaves, leaves).for_each(|l| g.path(l).iter().for_each(|p| _ = out.u64(p.word)));
        });
        out.finish().0
    }
}
fn sort_of(kind: Kind) -> Option<Sort> {
    match kind {
        Kind::Fn | Kind::Const | Kind::Law => Some(Sort::Value),
        Kind::Struct | Kind::Alias | Kind::Enum | Kind::Trait | Kind::Service => Some(Sort::Type),
        Kind::Macro | Kind::Impl | Kind::Test | Kind::Call | Kind::Use | Kind::Foreign | Kind::Broken => None,
    }
}
fn name_of(text: &str, p: &Piece) -> Symbol {
    let lexed = lexer::lex(&text[p.lo as usize..p.hi as usize], 0);
    lexed.tokens.iter().filter(|t| is_a_name(t) || t.kind.is_keyword()).map(|t| t.sym()).find(|s| s.stable_hash() == p.name).unwrap_or(sym::EMPTY)
}

pub fn from_main(packages: &Packages, found: &[Scanned]) -> Reached {
    let mut p = Program::new(packages, found);
    let main = p.in_scope(0, sym::MAIN.stable_hash()).find(|b| matches!(b, Bind::Piece(_) | Bind::Leaf(_)));
    for name in ASKED_FOR_BY_THE_LANGUAGE {
        p.hear(word(name));
    }
    p.open(0);
    for f in p.homes[0].files.clone() {
        let file = &p.files[f as usize];
        (file.leaves..file.leaves + file.glance.leaves.len() as u32).for_each(|l| p.reach(Bind::Leaf(l)));
    }
    if let Some(main) = main {
        p.reach(main);
    }
    p.begin();
    p.follow();
    let (views, left_out): (Vec<_>, Vec<usize>) = par_map_large(p.files.len(), |f| p.view(f as u32)).into_iter().unzip();
    let unread = p.unread(&views);
    let Known { is_read: pieces, is_member_read: members, is_leaf_read: leaves, .. } = p.known;
    Reached { views, left_out: left_out.iter().sum(), unread, read: Read { pieces, members, leaves } }
}
