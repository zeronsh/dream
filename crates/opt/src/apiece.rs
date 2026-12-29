use crate::pm::{Body, Change, Pass};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const COPY_APIECE: Pass = Pass { name: "copy-apiece", run };

const MOST_BYTES: i64 = 64;
const MOST_PIECES: usize = 16;
const MOST_ABOVE: usize = 24;
const MOST_SCANNED: usize = 160;
const WORD: i64 = 8;
const WIDEST_MOVE: i64 = 32;

#[derive(Clone, Copy)]
struct Piece {
    at: i64,
    ty: Type,
}
impl Piece {
    fn end(self) -> i64 {
        self.at + self.ty.bytes() as i64
    }
}

fn run(b: &mut Body) -> Change {
    if b.cx.opts.small || b.f.attrs.is_small() {
        return Change::None;
    }
    let found: Vec<(Block, InstId)> = b.f.blocks.iter_enumerated().flat_map(|(at, x)| x.insts.iter().map(move |i| (at, *i))).filter(|(_, i)| short_copy(&b.f, *i).is_some()).collect();
    if found.is_empty() {
        return Change::None;
    }
    let widest = (b.cx.opts.cpu.vector_bytes() as i64).clamp(WORD, WIDEST_MOVE);
    let cfg = b.cfg();
    let mut changed = false;
    for (at, i) in found {
        if let Some(pieces) = pieces(&b.f, &cfg, at, i, widest) {
            cut(&mut b.f, at, i, &pieces);
            changed = true;
        }
    }
    Change::insts(changed)
}

fn spot(f: &Function, mut p: Value, off: i32) -> Option<(Slot, i64)> {
    let mut at = off as i64;
    loop {
        match f.def_inst(p)? {
            Inst::Addr { base, index, disp, .. } if index.is_none() => (p, at) = (base, at + disp as i64),
            Inst::SlotAddr(s, o) => return Some((s, at + o as i64)),
            _ => return None,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Root {
    Slot(Slot),
    At(Value),
}

fn root(f: &Function, p: Value, off: i32) -> (Root, i64) {
    if let Some((slot, at)) = spot(f, p, off) {
        return (Root::Slot(slot), at);
    }
    let (mut p, mut at) = (p, off as i64);
    while let Some(Inst::Addr { base, index, disp, .. }) = f.def_inst(p)
        && index.is_none()
    {
        (p, at) = (base, at + disp as i64);
    }
    (Root::At(p), at)
}

pub fn crosses_what_was_stored(f: &Function, cfg: &Cfg, home: Block, load: InstId, n: i64) -> bool {
    let Inst::Load(_, p, off, _) = f.insts[load].op else { return false };
    let (from, first) = root(f, p, off);
    let Some(pos) = f.blocks[home].insts.iter().position(|i| *i == load) else { return false };
    let (mut b, mut above, mut left) = (home, &f.blocks[home].insts[..pos], MOST_SCANNED);
    for _ in 0..MOST_ABOVE {
        for &i in above.iter().rev() {
            if left == 0 {
                return false;
            }
            left -= 1;
            match f.insts[i].op {
                Inst::Store(v, p, off, _) => {
                    let (to, at) = root(f, p, off);
                    let end = at + f.ty(v).bytes() as i64;
                    if to == from && at < first + n && first < end {
                        return at > first || end < first + n;
                    }
                }
                Inst::Call(..) | Inst::MemSet(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MaskStore(..) => return false,
                _ => {}
            }
        }
        let p = cfg.idom[b];
        if p.is_none() || p == b {
            return false;
        }
        (b, above) = (p, &f.blocks[p].insts);
    }
    false
}

fn short_copy(f: &Function, i: InstId) -> Option<(Slot, i64, i64)> {
    let Inst::MemCopy(_, from, n, _) = f.insts[i].op else { return None };
    let n = f.as_iconst(n).filter(|n| (2..=MOST_BYTES).contains(n))?;
    let (slot, at) = spot(f, from, 0)?;
    Some((slot, at, n))
}

fn pieces(f: &Function, cfg: &Cfg, home: Block, copy: InstId, widest: i64) -> Option<Vec<Piece>> {
    let (slot, from, n) = short_copy(f, copy)?;
    let insts = &f.blocks[home].insts;
    let pos = insts.iter().position(|i| *i == copy)?;
    if crate::held::copies_what_others_change(f, insts.get(pos + 1)) {
        return None;
    }
    let mut found: Vec<Piece> = vec![];
    let (mut b, mut above, mut left, mut covered) = (home, &insts[..pos], MOST_SCANNED, 0);
    'up: for _ in 0..MOST_ABOVE {
        for &i in above.iter().rev() {
            left = left.checked_sub(1)?;
            match f.insts[i].op {
                Inst::Store(v, p, off, m) => {
                    let Some((_, at)) = spot(f, p, off).filter(|(s, _)| *s == slot) else { continue };
                    let new = Piece { at: at - from, ty: f.ty(v) };
                    if m.has(Mem::VOLATILE) {
                        return None;
                    }
                    if new.end() <= 0 || new.at >= n || found.iter().any(|p| p.at <= new.at && new.end() <= p.end()) {
                        continue;
                    }
                    let is_apart = found.iter().all(|p| p.end() <= new.at || new.end() <= p.at);
                    if new.at < 0 || new.end() > n || !is_apart || new.ty == Type::B1 || found.len() == MOST_PIECES {
                        return None;
                    }
                    covered += new.end() - new.at;
                    found.push(new);
                    if covered == n {
                        break 'up;
                    }
                }
                Inst::Call(..) | Inst::MemSet(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MaskStore(..) => return None,
                _ => {}
            }
        }
        let p = cfg.idom[b];
        if p.is_none() || p == b {
            return None;
        }
        (b, above) = (p, &f.blocks[p].insts);
    }
    if covered != n {
        return None;
    }
    found.sort_unstable_by_key(|p| p.at);
    let step = widest.min(1 << n.ilog2());
    let is_read_at_once = |k: i64| {
        let (lo, hi) = (k * step, ((k + 1) * step).min(n));
        found.iter().any(|p| p.at <= lo && hi <= p.end())
    };
    if (0..(n + step - 1) / step).all(is_read_at_once) {
        return None;
    }
    Some(found)
}

fn cut(f: &mut Function, b: Block, copy: InstId, pieces: &[Piece]) {
    let Inst::MemCopy(to, from, _, align_log2) = f.insts[copy].op else { unreachable!() };
    let span = f.spans[copy];
    let mem = |at: i64| Mem::align(1 << (align_log2 as u32).min(if at == 0 { 6 } else { at.trailing_zeros() }));
    let loads: Vec<InstId> = pieces.iter().map(|p| f.make_inst(Inst::Load(p.ty, from, p.at as i32, mem(p.at)), &[p.ty], span)).collect();
    let stores: Vec<InstId> = pieces.iter().zip(&loads).map(|(p, l)| f.make_inst(Inst::Store(f.insts[*l].first, to, p.at as i32, mem(p.at)), &[], span)).collect();
    let insts = &mut f.blocks[b].insts;
    let pos = insts.iter().position(|i| *i == copy).unwrap();
    insts.splice(pos..=pos, loads.into_iter().chain(stores));
}
