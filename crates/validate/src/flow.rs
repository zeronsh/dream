use crate::Stop;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::{Sym, TrapCode};
use dream_x64::{Alu, Cond, Reg, Sz, Un1};
use dream_x64::decode::{Address, Arg, Decoded, Op, decode};
use dream_x64::obj::{Code, Reloc, RelocKind, RelocTarget};

const LONGEST_COPY: usize = 24;

#[derive(Clone, Debug)]
pub enum End {
    Jump(u32),
    Cond(Cond, u32, u32),
    Table(Table),
    Call(u32),
    Tail,
    Ret,
    Trap(Option<TrapCode>),
}

#[derive(Clone, Debug)]
pub struct Table {
    pub targets: Vec<u32>,
    pub base: Option<(Reg, u32)>,
    pub distances: Option<Distances>,
}
#[derive(Clone, Copy, Debug)]
pub struct Distances {
    pub read: u32,
    pub sum: u32,
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub insts: Vec<Decoded>,
    pub end: End,
}
impl Piece {
    fn small_exit(&self) -> bool {
        matches!(self.end, End::Ret) && self.insts.len() <= LONGEST_COPY && !self.insts.iter().any(|d| d.op == Op::Call)
    }
    fn keeps_flags(&self) -> bool {
        let n = self.insts.len();
        self.insts[..n - 1].iter().all(keeps_flags)
    }
}
pub fn keeps_flags(d: &Decoded) -> bool {
    matches!(d.op, Op::Mov | Op::MovAbs | Op::Movzx | Op::Movsx | Op::Lea | Op::Xchg | Op::Bswap | Op::Unary(Un1::Not) | Op::Set(_) | Op::Cmov(_) | Op::Push | Op::Pop | Op::Nop | Op::Vzeroupper | Op::Vec(_) | Op::VecShift(_)) && !compares(d)
}
fn compares(d: &Decoded) -> bool {
    use dream_x64::vop::*;
    matches!(d.op, Op::Vec(VUCOMISS | VUCOMISD | VCOMISS | VCOMISD | VPTEST | VTESTPS | VTESTPD | KORTESTB | KORTESTW | KORTESTD | KORTESTQ | ANDN | BZHI | BEXTR))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Shared,
    Own(u32, u32),
}
pub struct Node {
    pub at: u32,
    pub kind: Kind,
    pub after_call: Option<bool>,
    pub succs: Vec<u32>,
    pub preds: Vec<u32>,
}
pub struct Flow {
    pub pieces: FxHashMap<u32, Piece>,
    pub nodes: Vec<Node>,
    pub order: Vec<u32>,
}

pub struct ProbeLoop {
    pub end: u32,
    pub lowest: i64,
}
pub fn probe_loop(bytes: &[u8], reserve: &Decoded) -> Option<ProbeLoop> {
    let two = |d: &Decoded| if let [(a, _), (b, _)] = d.args() { Some((*a, *b)) } else { None };
    let next = |d: &Decoded| decode(bytes, d.end()).ok();
    let (Op::Alu(Alu::Sub), Sz::Q, Some((Arg::R(Reg::RSP), Arg::I(room)))) = (reserve.op, reserve.sz, two(reserve)) else { return None };
    let save = next(reserve)?;
    let start = next(&save)?;
    let touch = next(&start)?;
    let step = next(&touch)?;
    let test = next(&step)?;
    let back = next(&test)?;
    let restore = next(&back)?;
    let ((Arg::M(kept), Arg::R(counter)), (Arg::R(started), Arg::I(from))) = (two(&save)?, two(&start)?) else { return None };
    let (Arg::M(touched), Arg::R(Reg::RSP)) = two(&touch)? else { return None };
    let ((Arg::R(stepped), Arg::I(by)), (Arg::R(tested), Arg::I(last))) = (two(&step)?, two(&test)?) else { return None };
    let Arg::M(again) = two(&restore)?.1 else { return None };
    let on_stack = |m: &Address, index| m.base == Some(Reg::RSP) && m.index == index && !m.fs && !m.rip;
    let whole = [save.op, start.op, touch.op, restore.op] == [Op::Mov, Op::Mov, Op::Test, Op::Mov]
        && (step.op, test.op, back.op) == (Op::Alu(Alu::Sub), Op::Alu(Alu::Cmp), Op::Jcc(Cond::Ge))
        && [save.sz, step.sz, test.sz, restore.sz] == [Sz::Q; 4]
        && matches!(start.sz, Sz::D | Sz::Q)
        && touch.sz == Sz::D
        && on_stack(&kept, None)
        && on_stack(&again, None)
        && on_stack(&touched, Some((counter, 1)))
        && touched.disp == 0
        && kept.disp == again.disp
        && [started, stepped, tested] == [counter; 3]
        && restore.arg(0) == Arg::R(counter)
        && counter != Reg::RSP
        && back.arg(0) == Arg::Code(touch.at as i64)
        && by > 0
        && (0..=room - 8).contains(&(kept.disp as i64))
        && (last.max(0)..=room - 4).contains(&from);
    whole.then(|| ProbeLoop { end: restore.end(), lowest: last + (from - last).rem_euclid(by) })
}
fn decode_whole(bytes: &[u8], at: u32) -> Result<Decoded, String> {
    let mut d = decode(bytes, at)?;
    if let Some(p) = probe_loop(bytes, &d) {
        d.len = p.end - at;
    }
    Ok(d)
}

pub fn relocs(code: &Code) -> FxHashMap<u32, Reloc> {
    code.relocs.iter().map(|r| (r.offset, *r)).collect()
}

fn targets(code: &Code, start: u32, kind: RelocKind) -> Vec<u32> {
    let starts: Vec<u32> = code.relocs.iter().filter_map(|r| start_of_table(code, r)).collect();
    let size = if kind == RelocKind::Pc32 { 4 } else { 8 };
    let mut out = vec![];
    let mut at = start;
    while let Some(r) = code.rodata_relocs.iter().find(|r| r.offset == at) {
        let far = if kind == RelocKind::Pc32 { (at - start) as i64 } else { 0 };
        let RelocTarget::Code(to) = r.target else { break };
        if r.kind != kind || at != start && starts.contains(&at) {
            break;
        }
        out.push((to as i64 + r.addend - far) as u32);
        at += size;
    }
    out
}
fn start_of_table(code: &Code, r: &Reloc) -> Option<u32> {
    let RelocTarget::Rodata(o) = r.target else { return None };
    let past = if r.kind == RelocKind::Pc32 { 4 } else { 0 };
    let start = u32::try_from(o as i64 + r.addend + past).ok()?;
    code.rodata_relocs.iter().any(|r| r.offset == start).then_some(start)
}
pub fn starts_of_tables(code: &Code) -> Vec<u32> {
    let mut all: Vec<u32> = code.relocs.iter().filter_map(|r| start_of_table(code, r)).collect();
    all.sort();
    all.dedup();
    all
}

fn before(found: &FxHashMap<u32, Decoded>, at: u32) -> Option<Decoded> {
    (1..=15.min(at)).filter_map(|back| found.get(&(at - back))).find(|d| d.end() == at).copied()
}
fn table_near(code: &Code, relocs: &FxHashMap<u32, Reloc>, found: &FxHashMap<u32, Decoded>, d: &Decoded, base: Reg, kind: RelocKind) -> Option<u32> {
    let loads = found.values().filter(|l| l.op == Op::Lea && l.at < d.at);
    let tables = loads.filter_map(|l| {
        let (Arg::R(to), Arg::M(m)) = (l.arg(0), l.arg(1)) else { return None };
        let start = start_of_table(code, relocs.get(&m.at)?)?;
        code.rodata_relocs.iter().any(|r| r.offset == start && r.kind == kind).then_some(((to == base, l.at), start))
    });
    tables.max().map(|t| t.1)
}

pub fn table(code: &Code, relocs: &FxHashMap<u32, Reloc>, found: &FxHashMap<u32, Decoded>, d: &Decoded) -> Option<Table> {
    let whole = |m: &Address, scale| m.disp == 0 && !m.rip && !m.fs && matches!(m.index, Some((_, s)) if s == scale) && !relocs.contains_key(&m.at);
    match d.arg(0) {
        Arg::M(m) if whole(&m, 8) => {
            let start = table_near(code, relocs, found, d, m.base?, RelocKind::Abs64)?;
            Some(Table { targets: targets(code, start, RelocKind::Abs64), base: Some((m.base?, start)), distances: None })
        }
        Arg::M(m) => {
            let r = relocs.get(&m.at)?;
            let known = r.kind == RelocKind::Abs32 && m.base.is_none() && matches!(m.index, Some((_, 8)));
            let RelocTarget::Rodata(o) = r.target else { return None };
            known.then(|| Table { targets: targets(code, (o as i64 + r.addend) as u32, RelocKind::Abs64), base: None, distances: None })
        }
        Arg::R(to) => {
            let sum = before(found, d.at)?;
            let read = before(found, sum.at)?;
            let (Op::Alu(Alu::Add), Sz::Q, Arg::R(sum_to), Arg::R(base)) = (sum.op, sum.sz, sum.args().first()?.0, sum.args().get(1)?.0) else { return None };
            let (Op::Movsx, Sz::Q, Arg::R(read_to), (Arg::M(m), 4)) = (read.op, read.sz, read.args().first()?.0, *read.args().get(1)?) else { return None };
            if [sum_to, read_to] != [to; 2] || m.base != Some(base) || !whole(&m, 4) {
                return None;
            }
            let start = table_near(code, relocs, found, d, base, RelocKind::Pc32)?;
            Some(Table { targets: targets(code, start, RelocKind::Pc32), base: Some((base, start)), distances: Some(Distances { read: read.at, sum: sum.at }) })
        }
        _ => None,
    }
}

pub fn reachable(code: &Code) -> (Vec<Decoded>, FxHashSet<u32>) {
    let relocs = relocs(code);
    let mut through_tables = FxHashSet::default();
    let mut found: FxHashMap<u32, Decoded> = FxHashMap::default();
    let mut work = vec![0u32];
    while let Some(mut at) = work.pop() {
        while !found.contains_key(&at) {
            let Ok(d) = decode(&code.bytes, at) else { break };
            found.insert(at, d);
            match (d.op, d.args().first()) {
                (Op::Jcc(_) | Op::Jmp, Some((Arg::Code(to), _))) if !relocs.contains_key(&d.imm_at) => work.extend(u32::try_from(*to).ok()),
                (Op::Jmp, _) => {
                    if let Some(t) = table(code, &relocs, &found, &d) {
                        through_tables.insert(d.at);
                        work.extend(t.targets);
                    }
                }
                _ => {}
            }
            if matches!(d.op, Op::Jmp | Op::Ret | Op::Ud2 | Op::Int3) {
                break;
            }
            at = d.end();
        }
    }
    let mut all: Vec<Decoded> = found.into_values().collect();
    all.sort_by_key(|d| d.at);
    (all, through_tables)
}

pub fn build(code: &Code, fallible: &dyn Fn(&Decoded) -> bool) -> Result<Flow, Stop> {
    let relocs = relocs(code);
    let traps: FxHashMap<u32, TrapCode> = code.traps.iter().map(|t| (t.0, t.1)).collect();
    let mut decoded: FxHashMap<u32, Decoded> = FxHashMap::default();
    let mut tables: FxHashMap<u32, Table> = FxHashMap::default();
    let mut leaders: Vec<u32> = vec![0];
    let mut work = vec![0u32];
    let mut leads: FxHashMap<u32, bool> = FxHashMap::default();
    leads.insert(0, true);
    let mut owner: Vec<u32> = vec![u32::MAX; code.bytes.len()];
    let size = code.bytes.len() as u32;
    while let Some(start) = work.pop() {
        let mut at = start;
        loop {
            if at >= size {
                return Err(Stop::Bad("execution runs past the end of the code".into()));
            }
            if decoded.contains_key(&at) {
                break;
            }
            let d = decode_whole(&code.bytes, at).map_err(Stop::Bad)?;
            for p in d.at..d.end() {
                if owner[p as usize] != u32::MAX {
                    return Err(Stop::Bad(format!("a jump into the middle of an instruction at {:#x}", owner[p as usize].min(d.at))));
                }
                owner[p as usize] = d.at;
            }
            decoded.insert(at, d);
            let mut go = |to: i64| {
                if to < 0 || to >= size as i64 {
                    return Err(Stop::Bad(format!("a jump out of the function at {:#x}", d.at)));
                }
                if leads.insert(to as u32, true).is_none() {
                    leaders.push(to as u32);
                    work.push(to as u32);
                }
                Ok(())
            };
            match d.op {
                Op::Jcc(_) => {
                    let Arg::Code(to) = d.arg(0) else { unreachable!() };
                    if relocs.contains_key(&d.imm_at) {
                        return Err(Stop::Unsupported("a conditional tail call".into()));
                    }
                    go(to)?;
                    go(d.end() as i64)?;
                    break;
                }
                Op::Jmp => {
                    match d.arg(0) {
                        Arg::Code(to) if !relocs.contains_key(&d.imm_at) => go(to)?,
                        _ if let Some(t) = table(code, &relocs, &decoded, &d) => {
                            if t.targets.is_empty() {
                                return Err(Stop::Bad(format!("the jump table of {:#x} is empty", d.at)));
                            }
                            for to in &t.targets {
                                go(*to as i64)?;
                            }
                            tables.insert(d.at, t);
                        }
                        _ => {}
                    }
                    break;
                }
                Op::Ret | Op::Ud2 | Op::Int3 => break,
                Op::Call if fallible(&d) => {
                    go(d.end() as i64)?;
                    break;
                }
                _ => {}
            }
            at = d.end();
        }
    }
    for t in &code.traps {
        if code.bytes.get(t.0 as usize..t.0 as usize + 2) != Some(&[0x0f, 0x0b]) {
            return Err(Stop::Bad(format!("the trap listed at {:#x} is not a trap instruction", t.0)));
        }
    }
    for r in &code.relocs {
        let Some(&o) = owner.get(r.offset as usize).filter(|o| **o != u32::MAX) else { continue };
        let d = decoded[&o];
        let field = d.imm_at == r.offset || d.address().is_some_and(|(m, _)| m.at == r.offset);
        if !field {
            return Err(Stop::Bad(format!("the relocation at {:#x} does not fall on an operand", r.offset)));
        }
        if let (RelocTarget::Sym(Sym::Global(_)), Some((Arg::Code(_), _))) = (r.target, d.args().first()) {
            return Err(Stop::Bad(format!("a call of a global at {:#x}", r.offset)));
        }
    }
    let mut pieces: FxHashMap<u32, Piece> = FxHashMap::default();
    for &l in &leaders {
        let mut insts = vec![];
        let mut at = l;
        let end = loop {
            let d = decoded[&at];
            insts.push(d);
            let jump = |a: Arg| if let Arg::Code(to) = a { to as u32 } else { u32::MAX };
            match d.op {
                Op::Jcc(c) => break End::Cond(c, jump(d.arg(0)), d.end()),
                Op::Jmp => {
                    break match d.arg(0) {
                        Arg::Code(to) if !relocs.contains_key(&d.imm_at) => End::Jump(to as u32),
                        _ => tables.get(&d.at).map_or(End::Tail, |t| End::Table(t.clone())),
                    };
                }
                Op::Ret => break End::Ret,
                Op::Ud2 => break End::Trap(traps.get(&d.at).copied()),
                Op::Int3 => return Err(Stop::Unsupported("a breakpoint".into())),
                Op::Call if fallible(&d) => break End::Call(d.end()),
                _ => {}
            }
            at = d.end();
            if leads.contains_key(&at) {
                let mut gap = d;
                (gap.at, gap.len, gap.op) = (at, 0, Op::Nop);
                insts.push(gap);
                break End::Jump(at);
            }
        };
        pieces.insert(l, Piece { insts, end });
    }
    let mut nodes: Vec<Node> = vec![Node { at: 0, kind: Kind::Shared, after_call: None, succs: vec![], preds: vec![] }];
    let mut ids: FxHashMap<(u32, Kind), u32> = FxHashMap::default();
    ids.insert((0, Kind::Shared), 0);
    let mut k = 0;
    while k < nodes.len() {
        if nodes.len() > 20_000 {
            return Err(Stop::Unsupported("the function has too many blocks".into()));
        }
        let p = &pieces[&nodes[k].at];
        let mut targets: Vec<(u32, Option<bool>)> = match &p.end {
            End::Jump(t) => vec![(*t, None)],
            End::Cond(c, t, f) => match (nodes[k].after_call.filter(|_| p.keeps_flags()), c) {
                (Some(failed), Cond::B) => vec![(if failed { *t } else { *f }, None)],
                (Some(failed), Cond::Ae) => vec![(if failed { *f } else { *t }, None)],
                _ => vec![(*t, None), (*f, None)],
            },
            End::Table(t) => t.targets.iter().map(|t| (*t, None)).collect(),
            End::Call(next) => vec![(*next, Some(false)), (*next, Some(true))],
            End::Tail | End::Ret | End::Trap(_) => vec![],
        };
        for (edge, (at, after_call)) in targets.drain(..).enumerate() {
            let kind = if after_call.is_some() || pieces[&at].small_exit() { Kind::Own(k as u32, edge as u32) } else { Kind::Shared };
            let id = *ids.entry((at, kind)).or_insert_with(|| {
                nodes.push(Node { at, kind, after_call, succs: vec![], preds: vec![] });
                nodes.len() as u32 - 1
            });
            nodes[k].succs.push(id);
            nodes[id as usize].preds.push(k as u32);
        }
        k += 1;
    }
    let mut order = vec![];
    let mut seen = vec![false; nodes.len()];
    let mut stack = vec![(0u32, 0usize)];
    seen[0] = true;
    while let Some((n, e)) = stack.pop() {
        match nodes[n as usize].succs.get(e) {
            Some(&s) => {
                stack.push((n, e + 1));
                if !seen[s as usize] {
                    seen[s as usize] = true;
                    stack.push((s, 0));
                }
            }
            None => order.push(n),
        }
    }
    order.reverse();
    Ok(Flow { pieces, nodes, order })
}
