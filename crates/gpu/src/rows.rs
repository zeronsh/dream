use crate::shader::{Home, Shader};
use crate::shapes::At;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Function, Inst, Term, UnOp, Value};
use dream_opt::limits::Limits;

pub struct Row {
    pub row: Value,
    pub width: u32,
    pub first: u32,
    pub column: Option<Value>,
}

#[derive(Default)]
pub struct Rows {
    places: FxHashSet<u32>,
    stays: FxHashMap<At, bool>,
}

fn of(at: &At, stride: u32) -> Option<Row> {
    let mut terms: Vec<_> = at.terms().collect();
    terms.sort_by_key(|t| std::cmp::Reverse(t.1));
    let column = terms.pop_if(|t| t.1 == stride).map(|t| t.0);
    let [(row, scale)] = terms[..] else { return None };
    let (width, first) = (scale / stride, u32::try_from(at.disp).ok()? / stride);
    (first < width).then_some(Row { row, width, first, column })
}

fn first_of(at: &At, stride: u32) -> At {
    At { disp: at.disp - at.disp.rem_euclid(stride as i32), ..*at }
}

fn learn(limits: &mut Limits, f: &Function, cfg: &Cfg, cond: Value, holds: bool, b: Block) {
    match f.def_inst(cond) {
        Some(Inst::Bin(BinOp::And, x, y)) if holds => [x, y].into_iter().for_each(|x| learn(limits, f, cfg, x, holds, b)),
        Some(Inst::Bin(BinOp::Or, x, y)) if !holds => [x, y].into_iter().for_each(|x| learn(limits, f, cfg, x, holds, b)),
        Some(Inst::Un(UnOp::Not, x)) => learn(limits, f, cfg, x, !holds, b),
        _ => limits.learn(f, cfg, cond, holds, b),
    }
}

impl Rows {
    pub fn find(s: &Shader) -> Rows {
        let mut rows = Rows::default();
        let f = s.f;
        let is_row = |at: &At| matches!(at.home, Home::Buffer(_)) && !s.is_shared(at.home) && s.shape(at.home).is_some_and(|x| of(at, x.stride).is_some());
        if !s.at.iter().flatten().any(is_row) {
            return rows;
        }
        let cfg = Cfg::compute(f);
        let mut limits = Limits::default();
        for &b in &cfg.rpo {
            for i in &f.blocks[b].insts {
                let (Inst::Load(_, p, ..) | Inst::Store(_, p, ..)) = f.insts[*i].op else { continue };
                let Some(at) = s.at[p].filter(is_row) else { continue };
                let Home::Buffer(place) = at.home else { continue };
                let stride = s.shape(at.home).unwrap().stride;
                let own = of(&at, stride).unwrap();
                let most = own.column.map_or(0u64, |x| limits.at_most(f, &cfg, x, b));
                let stays = most.saturating_add(own.first as u64) < own.width as u64;
                *rows.stays.entry(first_of(&at, stride)).or_insert(true) &= stays;
                if stays && own.column.is_some() {
                    rows.places.insert(place);
                }
            }
            if let Term::Br { cond, then, els, .. } = f.blocks[b].term
                && then.block != els.block
            {
                for (t, holds) in [(then.block, true), (els.block, false)] {
                    if cfg.preds[t].len() == 1 {
                        learn(&mut limits, f, &cfg, cond, holds, t);
                    }
                }
            }
        }
        rows
    }
    pub fn of(&self, at: &At, stride: u32) -> Option<Row> {
        let Home::Buffer(place) = at.home else { return None };
        (self.places.contains(&place) && self.stays.get(&first_of(at, stride)) == Some(&true)).then(|| of(at, stride)).flatten()
    }
}
