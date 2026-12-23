use dream_ir::{CastOp, Inst, Module, Param, Sig, Type};

fn cut(ty: &mut Type) {
    if *ty == Type::PTR {
        *ty = Type::PTR32;
    }
}
fn cut_sig(sig: &mut Sig) {
    let cut_param = |p: &mut Param| cut(&mut p.ty);
    sig.params.iter_mut().for_each(cut_param);
    sig.rets.iter_mut().chain(sig.errs.iter_mut().flatten()).for_each(cut);
}

pub fn narrowed(mut m: Module) -> Module {
    m.narrow = true;
    m.sigs.iter_mut().for_each(cut_sig);
    for d in m.decls.iter_mut() {
        d.attrs.narrow = true;
        cut_sig(&mut d.sig);
    }
    for f in m.bodies.iter_mut().flatten() {
        f.attrs.narrow = true;
        cut_sig(&mut f.sig);
        for i in f.insts.ids() {
            let from = match f.insts[i].op {
                Inst::Cast(CastOp::Bitcast, _, x) => Some(f.ty(x)),
                _ => None,
            };
            match &mut f.insts[i].op {
                Inst::Cast(op, to, _) => {
                    match (from, *to) {
                        (Some(Type::PTR | Type::PTR32), Type::I64) => *op = CastOp::PtrToInt,
                        (Some(Type::I64), Type::PTR) => *op = CastOp::IntToPtr,
                        _ => {}
                    }
                    cut(to);
                }
                Inst::Iconst(ty, _) | Inst::Load(ty, ..) | Inst::AtomicLoad(ty, ..) => cut(ty),
                _ => {}
            }
        }
        f.values.iter_mut().for_each(|v| cut(&mut v.ty));
    }
    m
}

#[cfg(test)]
mod tests {
    use crate::diff::{Campaign, well_defined};
    use dream_ir::Type;

    #[test]
    fn programs_with_short_pointers_are_well_defined_as_often() {
        for all in [Campaign::new, Campaign::kernels, Campaign::edges, Campaign::native] {
            let (wide, narrow) = (all(0, 200), all(0, 200).narrow());
            let (mut before, mut after, mut pointers) = (0, 0, 0);
            for seed in 0..200 {
                let c = narrow.case(seed);
                dream_ir::verify::module(&c.module).unwrap();
                pointers += c.module.bodies.iter().flatten().flat_map(|f| f.values.iter()).filter(|v| v.ty == Type::PTR32).count();
                before += well_defined(&wide.case(seed)).is_ok() as u32;
                after += well_defined(&c).is_ok() as u32;
            }
            assert!(pointers > 1000 && after * 10 >= before * 9, "{pointers} pointers, {after} of {before} are well defined");
        }
    }
}
