use dream_base::{SourceMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::build::Builder;
use dream_ir::{Block, BlockData, Callee, CastOp, Cc, Function, Global, GlobalId, Inst, InstId, Module, Order, Param, RmwOp, Sig, Sym, Term, TrapCode, Type, Value};
use dream_lower::conv_of;
use dream_obj::{Arch, EXTERN_PREFIX, Target};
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
const ARE_SHARED: i64 = i64::from_le_bytes(*b"counted!");
const WORD: usize = 8;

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
    pub fn insert(m: &mut Module, target: Target) -> Counters {
        let table = m.globals.push(Global { name: "dream.check_counts".into(), align_log2: 6, writable: true, ..Global::default() });
        let place = m.globals.push(Global { name: "dream.check_counts_at".into(), data: vec![0; WORD], align_log2: 3, writable: true, relocs: vec![(0, Sym::Global(table), 0)], ..Global::default() });
        let mut all = vec![];
        for f in m.bodies.iter_mut().flatten() {
            for s in sites(f) {
                let count = |e: &mut Builder| {
                    let place = e.ins(Inst::GlobalAddr(place, 0));
                    let counts = e.load(Type::PTR, place, 0);
                    let (zero, one) = (e.i64(0), e.i64(1));
                    let count = e.addr(counts, zero, 1, bytes_of(all.len()) as i32);
                    e.ins(Inst::AtomicRmw(RmwOp::Add, count, one, Order::Relaxed));
                };
                match s.at {
                    (b, Some(i)) => Builder::before(f, b, i, count),
                    (b, None) => at_the_end(f, b, count),
                }
                all.push((s.code, s.span));
            }
        }
        m.globals[table].zeroed = bytes_of(all.len()) as u64;
        let body = share(m, target, place, all.len());
        let share = m.declare("dream.share_check_counts", body.sig.clone(), body.attrs.clone());
        m.define(share, body);
        let entry = m.entry.expect("a program that runs has an entry");
        let f = m.bodies[entry].as_mut().expect("the entry of a program has a body");
        let call = f.make_inst(Inst::Call(Callee::Func(share), Default::default()), &[], Span::NONE);
        f.blocks[Function::ENTRY].insts.insert(0, call);
        Counters { sites: all }
    }

    pub fn run(&self, program: &Path, args: &[OsString], sources: &SourceMap) -> Result<ExitCode, String> {
        let failed = |e: std::io::Error| format!("cannot count checks: {e}");
        let path = program.with_extension(format!("counts-{}", std::process::id()));
        let mut file = std::fs::File::options().read(true).write(true).create(true).truncate(true).open(&path).map_err(failed)?;
        std::fs::remove_file(&path).map_err(failed)?;
        file.set_len(bytes_of(self.sites.len()) as u64).map_err(failed)?;
        crate::process::give_file(&file, COUNTS_FILE).map_err(failed)?;
        let status = crate::process::run_to_its_end(&mut crate::process::command(program, args)).map_err(failed)?;
        let mut data = vec![];
        file.rewind().and_then(|()| file.read_to_end(&mut data)).map_err(failed)?;
        let counts = counts(&data, self.sites.len()).map_err(|why| format!("cannot count checks: {why} ({status})"))?;
        let mut merged: BTreeMap<(Span, &str), u64> = BTreeMap::new();
        let mut total = 0;
        for ((code, span), n) in self.sites.iter().zip(counts) {
            *merged.entry((*span, code.name())).or_default() += n;
            total += n;
        }
        let mut list: Vec<_> = merged.into_iter().filter(|x| x.1 > 0).collect();
        list.sort_by_key(|((span, _), n)| (std::cmp::Reverse(*n), *span));
        for ((span, code), n) in list {
            eprintln!("{n:>12} {} {code}: {}", place(sources, span), excerpt(sources, span));
        }
        let until = if status.code().is_none() { format!(" until the program was ended ({status})") } else { String::new() };
        eprintln!("{total:>12} checks executed{until}");
        Ok(crate::process::code_of(status.code().unwrap_or(1)))
    }
}

fn bytes_of(sites: usize) -> usize {
    (1 + sites) * WORD
}

fn counts(data: &[u8], sites: usize) -> Result<Vec<u64>, String> {
    if data.len() != bytes_of(sites) {
        return Err(format!("the program left {} bytes of counts and not {}", data.len(), bytes_of(sites)));
    }
    let mut words = data.as_chunks::<WORD>().0.iter().map(|w| u64::from_le_bytes(*w));
    if words.next() != Some(ARE_SHARED as u64) { Err("the program ended before it began to count".into()) } else { Ok(words.collect()) }
}

fn number(e: &mut Builder, ty: Type, n: i64) -> Value {
    if ty != Type::PTR {
        return e.iconst(ty, n);
    }
    let n = e.i64(n);
    e.cast(CastOp::IntToPtr, ty, n)
}

fn at_the_end(f: &mut Function, b: Block, make: impl FnOnce(&mut Builder)) {
    let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
    make(&mut Builder::at(f, b));
    f.blocks[b].term = term;
}

fn share(m: &mut Module, target: Target, place: GlobalId, sites: usize) -> Function {
    const READ_AND_WRITE: i64 = 3;
    const SHARED: i64 = 1;
    let told = [0, bytes_of(sites) as i64, READ_AND_WRITE, SHARED, COUNTS_FILE as i64, 0];
    let map = target.os.is_bsd().then(|| {
        let name = format!("{EXTERN_PREFIX}mmap");
        let sig = Sig { params: vec![Param::new(Type::I64); told.len()], rets: vec![Type::I64], errs: None, conv: conv_of(target) };
        m.find(&name).unwrap_or_else(|| m.declare(name, sig, Default::default()))
    });
    let mut f = Function::default();
    let mut e = Builder::start(&mut f);
    let at = match map {
        Some(map) => {
            let sig = m.decls[map].sig.clone();
            let args: Vec<_> = sig.params.iter().zip(told).map(|(p, n)| number(&mut e, p.ty, n)).collect();
            let at = e.call(Callee::Func(map), &sig.rets, &args)[0];
            if e.f.ty(at) == Type::PTR { e.cast(CastOp::PtrToInt, Type::I64, at) } else { at }
        }
        None => {
            let number = if target.arch == Arch::X64 { 9 } else { 222 };
            let args: Vec<_> = [number].into_iter().chain(told).map(|n| e.i64(n)).collect();
            let args = e.list(&args);
            e.ins(Inst::Syscall(args))
        }
    };
    let [shared, out] = [(); 2].map(|()| e.block());
    let zero = e.i64(0);
    let is_there = e.cmp(Cc::Sgt, at, zero);
    e.br(is_there, shared, &[], out, &[]);
    e.switch_to(shared);
    let to = e.cast(CastOp::IntToPtr, Type::PTR, at);
    let place = e.ins(Inst::GlobalAddr(place, 0));
    e.store(to, place, 0);
    let mark = e.i64(ARE_SHARED);
    e.store(mark, to, 0);
    e.jump(out, &[]);
    e.switch_to(out);
    e.ret(&[]);
    f
}
