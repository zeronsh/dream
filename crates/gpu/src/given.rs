use crate::early::place;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{Function, Inst, Mem, Type, Value};
use dream_opt::loops::edit::{Emit, Subst, replace_uses};

const MOST: usize = 16;

pub fn read_first(f: &mut Function, given: usize) -> bool {
    let mut reads: Vec<(i32, Type, Value)> = vec![];
    for (b, block) in f.blocks.iter_enumerated() {
        for i in &block.insts {
            if let Inst::Load(ty @ (Type::I32 | Type::F32), p, at, _) = f.insts[*i].op
                && let Some(from) = place(f, p, given)
                && from + at >= 0
            {
                reads.push((from + at, ty, if b == Function::ENTRY { Value::NONE } else { f.insts[*i].first }));
            }
        }
    }
    let late: FxHashSet<(i32, Type)> = reads.iter().filter(|r| !r.2.is_none()).map(|r| (r.0, r.1)).collect();
    let mut first: Vec<(i32, Type)> = late.into_iter().collect();
    first.sort_by_key(|r| (r.0, r.1 == Type::F32));
    first.truncate(MOST);
    if first.is_empty() {
        return false;
    }
    let block = f.blocks[Function::ENTRY].params[given];
    let mut e = Emit::new(f, Span::NONE);
    let mut now: FxHashMap<(i32, Type), Value> = FxHashMap::default();
    for (at, ty) in first {
        let place = e.ins(Inst::Addr { base: block, index: Value::NONE, scale: 1, disp: at });
        now.insert((at, ty), e.ins(Inst::Load(ty, place, 0, Mem::natural(ty))));
    }
    let insts = e.out;
    f.blocks[Function::ENTRY].insts.splice(0..0, insts);
    let mut same = Subst::default();
    for (at, ty, v) in reads {
        if let Some(x) = now.get(&(at, ty)).filter(|_| !v.is_none()) {
            same.insert(v, *x);
        }
    }
    let blocks: Vec<_> = f.blocks.ids().collect();
    replace_uses(f, blocks, &same);
    true
}
