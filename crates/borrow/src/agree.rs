#[path = "../tests/common/mod.rs"]
mod common;

use crate::props::{COPIED_OWNERS, GROWS, O, Props, V0, V1, VIEWS_OWNED};
use dream_base::{Symbol, sym};
use dream_sema::owned::is_owned;
use dream_thir::*;
use std::path::Path;

fn hole() -> Ty {
    Ty::param(0, Symbol::intern("T"))
}

fn arguments(p: &Program) -> Vec<Ty> {
    let adt = |name: Symbol, args: &[Ty]| Ty::adt(p.lang.items[&name], args);
    let text = adt(sym::STRING, &[]);
    let callback = |kind| Ty::func(kind, &[(Mode::Move, Ty::I64)], Ty::I64, &[], &[]);
    let mut all = vec![Ty::I64, text, Ty::STR, Ty::slice(Ty::I64), Ty::view(text), Ty::mut_ref(Ty::I64), Ty::ptr(Ty::I64), callback(FnKind::Many), callback(FnKind::Once)];
    all.extend(all.clone().iter().map(|t| adt(sym::VEC, &[*t])));
    all
}

fn shapes(p: &Program) -> Vec<Ty> {
    let t = hole();
    let around = |t: Ty| [t, Ty::view(t), Ty::slice(t), Ty::ptr(t), Ty::array(t, 2), Ty::tuple(&[Ty::BOOL, t]), Ty::adt(p.lang.items[&sym::VEC], &[t])];
    let mut all = around(t).to_vec();
    for (d, a) in p.adts.iter() {
        let kinds: Vec<_> = a.generics.params.iter().map(|g| g.kind).collect();
        for t in around(t) {
            for at in 0..kinds.len().max(1) {
                let fill = |others: Ty| {
                    let each = kinds.iter().enumerate().map(|(n, k)| match k {
                        GenericKind::Const(_) => Ty::const_int(3),
                        GenericKind::Errors => Ty::error_set(&[]),
                        _ if n == at => t,
                        _ => others,
                    });
                    Ty::adt(*d, &each.collect::<Vec<_>>())
                };
                all.extend([fill(Ty::I64), fill(t)]);
            }
        }
    }
    all.sort();
    all.dedup();
    all
}

#[test]
fn what_is_owned_holds_no_view() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::dream_files(&root.join("tests/cases"));
    files.extend(common::dream_files(&root.join("../../examples")));
    let (p, _, _, _) = common::compile(&files);
    let asks = Bound { ty: hole(), trait_: TraitRef { def: p.lang.items[&sym::OWNED], args: &[] } };
    let mut props = Props::default();
    let mut promised = props.within(vec![asks]);
    let mut owned = 0;
    for shape in shapes(&p) {
        let assumed = [props.of(&p, shape), promised.of(&p, shape)];
        for argument in arguments(&p) {
            let t = shape.subst(&[argument]);
            let bits = props.of(&p, t);
            let shown = || p.ty_str(t);
            let is = is_owned(&p, t);
            assert!(!is || bits & (V0 | V1 | VIEWS_OWNED) == 0, "`{}` is `Owned`, but the borrow checker sees a view in it", shown());
            owned += is as u32;
            let owner = if bits & COPIED_OWNERS == 0 { O } else { 0 };
            let relevant = bits & (owner | V0 | V1 | VIEWS_OWNED | GROWS);
            assert_eq!(relevant & !assumed[0], 0, "`{}` holds more than generic code assumes of `{}`", shown(), p.ty_str(shape));
            if is_owned(&p, argument) {
                assert_eq!(relevant & !assumed[1], 0, "`{}` holds more than generic code assumes of `{}` with `T: Owned`", shown(), p.ty_str(shape));
            }
        }
    }
    assert!(owned > 5000, "only {owned} types are owned");
}
