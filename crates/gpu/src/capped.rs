use dream_base::Span;
use dream_ir::{BinOp, CastOp, Function, Inst, Type, Value};

const MOST: i64 = 1 << 24;

pub fn cap_before_it_is_whole(f: &mut Function) {
    let mut uses = vec![0u32; f.values.len()];
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    for b in f.blocks.ids() {
        let mut k = 0;
        while let Some(&i) = f.blocks[b].insts.get(k) {
            k += 1;
            let Inst::Bin(BinOp::UMin, x, y) = f.insts[i].op else { continue };
            let Some((from, most)) = [(x, y), (y, x)].into_iter().find_map(|(whole, most)| {
                let most = f.as_iconst(most).filter(|k| (0..=MOST).contains(k))?;
                match f.def_inst(whole) {
                    Some(Inst::Cast(CastOp::FpToUi, Type::I32, from)) if uses[whole.0 as usize] == 1 && f.ty(from) == Type::F32 => Some((from, most)),
                    _ => None,
                }
            }) else {
                continue;
            };
            let mut made = vec![];
            let mut make = |op: Inst| -> Value {
                let j = f.make_inst(op, &[Type::F32], Span::NONE);
                made.push(j);
                f.insts[j].first
            };
            let zero = make(Inst::Fconst(Type::F32, 0));
            let limit = make(Inst::Fconst(Type::F32, (most as f32).to_bits() as u64));
            let positive = make(Inst::Bin(BinOp::FMax, from, zero));
            let within = make(Inst::Bin(BinOp::FMin, positive, limit));
            f.insts[i].op = Inst::Cast(CastOp::FpToUi, Type::I32, within);
            let more = made.len();
            f.blocks[b].insts.splice(k - 1..k - 1, made);
            k += more;
        }
    }
}
