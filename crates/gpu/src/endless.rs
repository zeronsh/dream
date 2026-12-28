use dream_base::{List, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Function, Hint, Inst, Target, Term, Type};

fn stays_inside(f: &Function, blocks: &[Block]) -> bool {
    let mut stays = true;
    blocks.iter().for_each(|b| f.successors(*b, |t| stays &= blocks.contains(&t.block)));
    stays
}

pub fn every_loop_has_a_way_out(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let endless: Vec<(Block, Block)> = Loops::compute(f, &cfg).loops.iter().filter(|l| stays_inside(f, &l.blocks)).map(|l| (l.header, l.latches[0])).collect();
    for (header, last) in endless {
        let mut again = None;
        let between = f.add_block();
        f.map_targets(last, |t| {
            if t.block != header || again.is_some() {
                return t;
            }
            again = Some(t);
            Target { block: between, args: List::default() }
        });
        let sure = f.make_inst(Inst::Iconst(Type::B1, 1), &[Type::B1], Span::NONE);
        let out = f.add_block();
        f.blocks[out].term = Term::Unreachable;
        f.blocks[between].insts.push(sure);
        f.blocks[between].term = Term::Br { cond: f.insts[sure].first, then: again.unwrap(), els: Target { block: out, args: List::default() }, hint: Hint::Likely };
    }
}

#[cfg(test)]
mod tests {
    use dream_ir::cfg::{Cfg, Loops};
    use dream_ir::{FuncId, parse::parse_module, verify};

    #[test]
    fn only_a_loop_without_a_way_out_gets_one() {
        let of = |body: &str| {
            let mut m = parse_module(&format!("func @main(v0: i32, v1: ptr) {{\nb0:\n  v2 = iconst.i32 1\n  v3 = cmp.ult v0, v2\n{body}b9:\n  ret\n}}\n")).unwrap_or_else(|e| panic!("{e:?}\n{body}"));
            let f = m.bodies[FuncId(0)].as_mut().unwrap();
            let before = f.blocks.len();
            super::every_loop_has_a_way_out(f);
            let more = f.blocks.len() - before;
            let loops = Loops::compute(f, &Cfg::compute(f));
            assert!(loops.loops.iter().all(|l| !super::stays_inside(f, &l.blocks)), "{body}");
            verify::function(&m, m.bodies[FuncId(0)].as_ref().unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
            more / 2
        };
        assert_eq!(of("  br v3, b1, b9\nb1:\n  jump b1\n"), 1);
        assert_eq!(of("  br v3, b1(v0), b9\nb1(v4: i32):\n  v5 = add v4, v2\n  store v5, v1 + 0 align 4\n  jump b1(v5)\n"), 1);
        assert_eq!(of("  br v3, b1(v0), b9\nb1(v4: i32):\n  v5 = add v4, v2\n  v6 = cmp.eq v5, v0\n  br v6, b1(v5), b1(v2)\n"), 1);
        assert_eq!(of("  br v3, b1(v0), b9\nb1(v4: i32):\n  v5 = add v4, v2\n  v6 = cmp.eq v5, v0\n  br v6, b1(v5), b9\n"), 0);
        assert_eq!(of("  br v3, b1, b9\nb1:\n  jump b2\nb2:\n  br v3, b2, b3\nb3:\n  jump b1\n"), 1);
        assert_eq!(of("  br v3, b1, b9\nb1:\n  br v3, b2, b9\nb2:\n  jump b2\n"), 1);
        assert_eq!(of("  jump b9\n"), 0);
    }
}
