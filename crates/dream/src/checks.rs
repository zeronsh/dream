use dream_base::{SourceMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, BlockData, Callee, CastOp, Function, Global, Inst, InstId, Module, Order, RmwOp, Term, TrapCode, Type, Value};
use dream_obj::EXTERN_PREFIX;
use dream_prove::audit::{checks, code_exprs};
use dream_thir::{ExprKind, FnFlavor, Program, StmtKind, fact};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write;
use std::io::{Read, Seek};
use std::path::Path;
use std::process::ExitCode;

pub const KINDS: [(u8, &str); 5] = [(fact::IN_BOUNDS, "bounds"), (fact::NO_OVERFLOW, "overflow"), (fact::NONZERO, "zero"), (fact::SHIFT_OK, "shift"), (fact::BETWEEN_CHARS, "characters")];
const COUNTED: [TrapCode; 5] = [TrapCode::Bounds, TrapCode::Overflow, TrapCode::DivZero, TrapCode::Shift, TrapCode::Assert];
const COUNTS_FILE: i32 = 200;
const EXIT: &str = "_exit";
const WRITE: &str = "write";

fn place(sources: &SourceMap, span: Span) -> String {
    sources.loc(span.lo).map_or("?".into(), |l| format!("{}:{}:{}", l.file.path.display(), l.line, l.col))
}
fn excerpt(sources: &SourceMap, span: Span) -> String {
    if span.is_none() { String::new() } else { sources.text(span).split_whitespace().collect::<Vec<_>>().join(" ").chars().take(60).collect() }
}

pub fn unproven(p: &Program, sources: &SourceMap, all: bool) -> String {
    let mut out = String::new();
    let mut totals = [(0, 0); KINDS.len()];
    let mut asserts = (0, 0);
    for d in p.with_bodies() {
        let Some(b) = p.contract(d) else { continue };
        if p.fns.get(&d).is_none_or(|s| s.flavor != FnFlavor::Normal) || !all && p.path(d).starts_with("std.") {
            continue;
        }
        let mut open: Vec<(Span, String)> = vec![];
        for e in code_exprs(b) {
            if let ExprKind::Block { stmts, .. } = b.exprs[e].kind {
                for s in &b.stmts[stmts] {
                    if let StmtKind::Assert { cond, .. } = s.kind {
                        asserts.0 += 1;
                        if !b.has_fact(cond, fact::HOLDS) {
                            asserts.1 += 1;
                            open.push((b.exprs[cond].span, "assert".into()));
                        }
                    }
                }
            }
            let needed = checks(b, &b.exprs[e]);
            let mut names = vec![];
            for (k, (bit, name)) in KINDS.iter().enumerate() {
                if needed & bit != 0 {
                    totals[k].0 += 1;
                    if !b.has_fact(e, *bit) {
                        totals[k].1 += 1;
                        names.push(*name);
                    }
                }
            }
            if !names.is_empty() {
                open.push((b.exprs[e].span, names.join(" ")));
            }
        }
        open.sort();
        for (span, names) in open {
            let _ = writeln!(out, "{} {names}: {}", place(sources, span), excerpt(sources, span));
        }
    }
    for (name, (needed, open)) in KINDS.iter().map(|k| k.1).zip(totals).chain([("asserts", asserts)]) {
        let _ = writeln!(out, "{name:<9} {needed:>6} checks {:>6} proven {open:>6} left", needed - open);
    }
    out
}

struct Site {
    code: TrapCode,
    span: Span,
    depth: u32,
    at: (Block, Option<InstId>),
}

fn sites(f: &Function) -> Vec<Site> {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut out = vec![];
    for (b, data) in f.blocks.iter_enumerated().filter(|b| cfg.reachable(b.0)) {
        let mut add = |code, span, at| {
            if COUNTED.contains(&code) {
                out.push(Site { code, span, depth: loops.depth(b), at: (b, at) });
            }
        };
        for i in &data.insts {
            match f.insts[*i].op {
                Inst::Check(_, code) => add(code, f.spans[*i], Some(*i)),
                Inst::Ck(..) => add(TrapCode::Overflow, f.spans[*i], Some(*i)),
                _ => {}
            }
        }
        if let Term::Br { then, els, .. } = data.term {
            for t in [then, els] {
                match &f.blocks[t.block] {
                    BlockData { term: Term::Trap(code), term_span, .. } => add(*code, *term_span, None),
                    BlockData { term: Term::Unreachable, term_span, insts, cold: true, .. } => {
                        let checked = insts.iter().find_map(|i| match f.insts[*i].op {
                            Inst::Check(_, code) => Some(code),
                            Inst::Ck(..) => Some(TrapCode::Overflow),
                            _ => None,
                        });
                        if let Some(code) = checked {
                            add(code, *term_span, None);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

pub fn remaining(m: &Module, sources: &SourceMap) -> String {
    let mut by_place: BTreeMap<(Span, &str), (u32, usize)> = BTreeMap::new();
    let mut totals: BTreeMap<&str, usize> = BTreeMap::new();
    for s in m.bodies.iter().flatten().flat_map(sites) {
        let e = by_place.entry((s.span, s.code.name())).or_default();
        *e = (e.0.max(s.depth), e.1 + 1);
        *totals.entry(s.code.name()).or_default() += 1;
    }
    let mut list: Vec<_> = by_place.into_iter().collect();
    list.sort_by_key(|((span, _), (depth, n))| (std::cmp::Reverse((*depth, *n)), *span));
    let mut out = String::new();
    for ((span, code), (depth, n)) in list {
        let _ = writeln!(out, "depth {depth} {n:>4}x {} {code}: {}", place(sources, span), excerpt(sources, span));
    }
    for (code, n) in totals {
        let _ = writeln!(out, "{code:<9} {n:>6} left after optimizing");
    }
    out
}

pub struct Counters {
    sites: Vec<(TrapCode, Span)>,
}

impl Counters {
    pub fn insert(m: &mut Module) -> Counters {
        let table = m.globals.push(Global { name: "dream.check_counts".into(), align_log2: 6, writable: true, ..Global::default() });
        let mut all = vec![];
        for f in m.bodies.iter_mut().flatten() {
            for s in sites(f) {
                let before = f.blocks[s.at.0].insts.iter().position(|i| Some(*i) == s.at.1).unwrap_or(f.blocks[s.at.0].insts.len());
                let mut new = vec![];
                let address = push(f, &mut new, Inst::GlobalAddr(table, all.len() as i32 * 8));
                let one = push(f, &mut new, Inst::Iconst(Type::I64, 1));
                push(f, &mut new, Inst::AtomicRmw(RmwOp::Add, address, one, Order::Relaxed));
                f.blocks[s.at.0].insts.splice(before..before, new);
                all.push((s.code, s.span));
            }
        }
        let named = |name: &str| format!("{EXTERN_PREFIX}{name}");
        let exit = m.find(&named(EXIT));
        let write = exit.map(|exit| m.find(&named(WRITE)).unwrap_or_else(|| m.declare(named(WRITE), m.decls[exit].sig.clone(), m.decls[exit].attrs)));
        for f in m.bodies.iter_mut().flatten() {
            for b in f.blocks.ids() {
                let mut i = 0;
                while i < f.blocks[b].insts.len() {
                    let first = |f: &Function, args| f.vals[args].first().and_then(|v| f.as_iconst(*v));
                    let number = match f.insts[f.blocks[b].insts[i]].op {
                        Inst::Syscall(args) => match first(f, args) {
                            Some(60 | 231) => Some(1),
                            Some(93 | 94) => Some(64),
                            _ => None,
                        },
                        Inst::Call(Callee::Func(callee), _) if Some(callee) == exit => Some(0),
                        _ => None,
                    };
                    if let Some(number) = number {
                        let mut new = vec![];
                        let mut args = [number, COUNTS_FILE as i64, 0, all.len() as i64 * 8, 0, 0, 0].map(|n| push(f, &mut new, Inst::Iconst(Type::I64, n)));
                        let counts = push(f, &mut new, Inst::GlobalAddr(table, 0));
                        args[2] = push(f, &mut new, Inst::Cast(CastOp::PtrToInt, Type::I64, counts));
                        match write {
                            Some(write) => {
                                let args = f.vals.extend(args[1..].iter().copied());
                                new.push(f.make_inst(Inst::Call(Callee::Func(write), args), &[Type::I64], Span::NONE));
                            }
                            None => {
                                let args = f.vals.extend(args[..4].iter().copied());
                                push(f, &mut new, Inst::Syscall(args));
                            }
                        }
                        i += new.len();
                        f.blocks[b].insts.splice(i - new.len()..i - new.len(), new);
                    }
                    i += 1;
                }
            }
        }
        m.globals[table].zeroed = all.len().max(1) as u64 * 8;
        Counters { sites: all }
    }

    pub fn run(&self, program: &Path, args: &[OsString], sources: &SourceMap) -> Result<ExitCode, String> {
        let failed = |e: std::io::Error| format!("cannot count checks: {e}");
        let path = program.with_extension(format!("counts-{}", std::process::id()));
        let mut file = std::fs::File::options().read(true).write(true).create(true).truncate(true).open(&path).map_err(failed)?;
        std::fs::remove_file(&path).map_err(failed)?;
        crate::process::give_file(&file, COUNTS_FILE).map_err(failed)?;
        let status = crate::process::run_to_its_end(&mut crate::process::command(program, args)).map_err(failed)?;
        let mut data = vec![];
        file.rewind().and_then(|()| file.read_to_end(&mut data)).map_err(failed)?;
        let mut merged: BTreeMap<(Span, &str), u64> = BTreeMap::new();
        let mut total = 0;
        for ((code, span), n) in self.sites.iter().zip(data.chunks_exact(8)) {
            let n = u64::from_le_bytes(n.try_into().unwrap());
            *merged.entry((*span, code.name())).or_default() += n;
            total += n;
        }
        let mut list: Vec<_> = merged.into_iter().filter(|x| x.1 > 0).collect();
        list.sort_by_key(|((span, _), n)| (std::cmp::Reverse(*n), *span));
        for ((span, code), n) in list {
            eprintln!("{n:>12} {} {code}: {}", place(sources, span), excerpt(sources, span));
        }
        eprintln!("{total:>12} checks executed");
        Ok(crate::process::code_of(status.code().unwrap_or(1)))
    }
}

fn push(f: &mut Function, to: &mut Vec<InstId>, op: Inst) -> Value {
    let types = f.result_types(&op).expect("not a call");
    let i = f.make_inst(op, types.as_slice(), Span::NONE);
    to.push(i);
    f.insts[i].first
}
