use crate::behaviour::Behaviour;
use crate::cases::{Bench, expected};
use crate::grow;
use crate::grow::plain;
use crate::judge::{Verdict, alone};
use crate::model::print;
use crate::model::tree::*;
use crate::model::walk::{self, Visit};
use std::time::Instant;

fn signature(v: Verdict) -> Option<String> {
    match v {
        Verdict::Rejected(f) | Verdict::Failed(f) => Some(f.signature),
        _ => None,
    }
}

pub fn text(bench: &Bench, text: &str, seed: u64, until: Instant) -> String {
    smaller(text, &|t, wanted| bench.damaged(t, seed, wanted), until)
}

pub fn valid_text(bench: &Bench, text: &str, until: Instant) -> String {
    smaller(text, &|t, wanted| bench.of_text(t, None, 0, wanted), until)
}

fn smaller(text: &str, judged: &dyn Fn(&str, Option<&str>) -> Verdict, until: Instant) -> String {
    let Some(wanted) = signature(alone(|| judged(text, None))) else { return text.to_owned() };
    let fails = |t: &str| signature(alone(|| judged(t, Some(&wanted)))).as_ref() == Some(&wanted);
    let by_line: Vec<&str> = text.split_inclusive('\n').collect();
    let text = without(&by_line, &fails, until).concat();
    let mut words = vec![];
    let mut start = 0;
    let mut last = false;
    for (i, c) in text.char_indices() {
        let word = c.is_alphanumeric() || c == '_';
        if i > start && !(word && last) {
            words.push(&text[start..i]);
            start = i;
        }
        last = word;
    }
    words.push(&text[start..]);
    without(&words, &fails, until).concat()
}

fn without<'t>(parts: &[&'t str], fails: &dyn Fn(&str) -> bool, until: Instant) -> Vec<&'t str> {
    let mut parts = parts.to_vec();
    loop {
        let before = parts.len();
        let mut size = (parts.len() / 2).max(1);
        loop {
            let mut at = 0;
            while at < parts.len() {
                if Instant::now() > until {
                    return parts;
                }
                let mut fewer = parts.clone();
                fewer.drain(at..(at + size).min(parts.len()));
                if fails(&fewer.concat()) { parts = fewer } else { at += size }
            }
            if size == 1 {
                break;
            }
            size /= 2;
        }
        if parts.len() == before {
            return parts;
        }
    }
}

struct Window {
    from: usize,
    to: usize,
    seen: usize,
}
impl Window {
    fn of(from: usize, size: usize) -> Window {
        Window { from, to: from + size, seen: 0 }
    }
    fn here(&mut self) -> bool {
        self.seen += 1;
        (self.from..self.to).contains(&(self.seen - 1))
    }
}

struct Coarse<'t> {
    window: Window,
    types: &'t [TypeDef],
}
impl Visit for Coarse<'_> {
    fn block(&mut self, b: &mut Block) {
        b.stmts.retain(|_| !self.window.here());
    }
    fn expr(&mut self, e: &mut Expr) {
        let small = matches!(e.kind, Kind::Int(..) | Kind::Unit | Kind::None | Kind::Bool(_) | Kind::Local(_) | Kind::Str(_) | Kind::Char(_) | Kind::Float(_) | Kind::Const(_)) || e.ty == Ty::Unit;
        if !small && self.window.here() && let Some(plain) = plain(self.types, &e.ty) {
            *e = plain;
        }
    }
}

fn hoisted(e: &Expr) -> Vec<Expr> {
    let blocks = |bs: Vec<&Block>| bs.into_iter().filter(|b| b.stmts.is_empty()).filter_map(|b| b.tail.as_deref().cloned()).collect::<Vec<_>>();
    let all = match &e.kind {
        Kind::If(_, a, b) => blocks(std::iter::once(a).chain(b).collect()),
        Kind::Match(_, arms) | Kind::MatchMut(_, arms) => blocks(arms.iter().map(|a| &a.body).collect()),
        Kind::Block(b) | Kind::ElseValue(_, b) => blocks(vec![b]),
        Kind::Called { held, .. } => vec![Expr { ty: e.ty.clone(), kind: Kind::Block(held.body.clone()) }],
        Kind::Binary(_, a, b) => vec![(**a).clone(), (**b).clone()],
        Kind::Unary(_, a) | Kind::Clone(a) => vec![(**a).clone()],
        Kind::Std(_, args) => args.iter().filter_map(|a| if let Arg::Read(e) = a { Some(e.clone()) } else { None }).collect(),
        _ => vec![],
    };
    all.into_iter().filter(|x| x.ty == e.ty).collect()
}

struct Fine<'t> {
    window: Window,
    types: &'t [TypeDef],
}
impl Visit for Fine<'_> {
    fn block(&mut self, b: &mut Block) {
        for i in 0..b.stmts.len() {
            let inner = match &b.stmts[i] {
                Stmt::While { body, .. } | Stmt::Loop { body, .. } | Stmt::For { body, .. } | Stmt::Scope(body) => vec![body.clone()],
                Stmt::Expr(Expr { kind: Kind::If(_, x, y), .. }) => std::iter::once(x).chain(y).cloned().collect(),
                Stmt::Expr(Expr { kind: Kind::Match(_, arms) | Kind::MatchMut(_, arms), .. }) => arms.iter().map(|a| a.body.clone()).collect(),
                Stmt::Expr(Expr { kind: Kind::Block(x), .. }) => vec![x.clone()],
                _ => continue,
            };
            for body in inner {
                if self.window.here() {
                    b.stmts.splice(i..=i, body.stmts);
                    return;
                }
            }
        }
        if let Some(Kind::Block(inner)) = b.tail.as_ref().map(|e| e.kind.clone()) && self.window.here() {
            b.stmts.extend(inner.stmts);
            b.tail = inner.tail;
        }
    }
    fn stmt(&mut self, s: &mut Stmt) {
        if let Stmt::Print(pieces) = s {
            for i in 0..pieces.len() {
                if pieces.len() > 1 && self.window.here() {
                    pieces.remove(i);
                    return;
                }
            }
        }
    }
    fn expr(&mut self, e: &mut Expr) {
        for x in hoisted(e) {
            if self.window.here() {
                *e = x;
                return;
            }
        }
        if let Kind::Local(_) = e.kind && self.window.here() && let Some(plain) = plain(self.types, &e.ty) {
            *e = plain;
            return;
        }
        if let Kind::List(es) = &mut e.kind && matches!(e.ty, Ty::Vec(_)) {
            for i in 0..es.len() {
                if self.window.here() {
                    es.remove(i);
                    return;
                }
            }
        }
    }
    fn arms(&mut self, all: &mut Vec<Arm>) {
        for i in 0..all.len() {
            if all.len() > 1 && self.window.here() {
                all.remove(i);
                return;
            }
            if all[i].guard.is_some() && self.window.here() {
                all[i].guard = None;
                return;
            }
        }
    }
    fn chain(&mut self, c: &mut Chain) {
        for i in 0..c.adapters.len() {
            if self.window.here() {
                c.adapters.remove(i);
                return;
            }
        }
    }
}

fn changed(p: &Program, coarse: bool, from: usize, size: usize) -> (Program, usize) {
    let mut p = p.clone();
    let types = p.types.clone();
    let window = Window::of(from, size);
    let seen = if coarse {
        let mut v = Coarse { window, types: &types };
        walk::program(&mut p, &mut v);
        v.window.seen
    } else {
        let mut v = Fine { window, types: &types };
        walk::program(&mut p, &mut v);
        v.window.seen
    };
    (p, seen)
}

pub fn tree(bench: &Bench, seed: u64, until: Instant) -> String {
    let mut p = grow::program(seed);
    let Some(wanted) = signature(alone(|| bench.of_tree(&p, seed))) else { return print::program(&p) };
    let same = |p: &Program| signature(alone(|| bench.tree_again(p, seed, &wanted))).as_ref() == Some(&wanted);
    p.helpers = {
        let kept: Vec<usize> = p.helpers.iter().copied().filter(|h| {
            let mut without = p.clone();
            without.helpers.retain(|x| x != h);
            !same(&without)
        }).collect();
        if same(&Program { helpers: kept.clone(), ..p.clone() }) { kept } else { p.helpers.clone() }
    };
    loop {
        let mut progress = false;
        for coarse in [true, false] {
            let total = changed(&p, coarse, usize::MAX - 1, 1).1;
            let mut size = if coarse { (total / 2).max(1) } else { 1 };
            loop {
                let mut at = 0;
                loop {
                    let (smaller, total) = changed(&p, coarse, at, size);
                    if at >= total || Instant::now() > until {
                        break;
                    }
                    if same(&smaller) {
                        p = smaller;
                        progress = true;
                    } else {
                        at += size;
                    }
                }
                if size == 1 {
                    break;
                }
                size /= 2;
            }
        }
        if !progress || Instant::now() > until {
            break;
        }
    }
    let expected = expected(&p);
    let text = print::program(&p);
    let extra = Instant::now() + std::time::Duration::from_secs(10);
    let same = |t: &str, expected: Option<Behaviour>| signature(alone(|| bench.of_text(t, expected, seed, Some(&wanted)))).as_ref() == Some(&wanted);
    let items: Vec<&str> = text.split_inclusive("\n\n").collect();
    let text = without(&items, &|t| same(t, expected.clone()), extra).concat();
    if wanted.starts_with("reference") || !same(&text, None) {
        return text;
    }
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    without(&lines, &|t| same(t, None), extra).concat()
}
