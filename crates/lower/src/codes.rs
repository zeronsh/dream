use dream_thir::{CKind, DefId, Program, Ty, TyKind};

pub enum How {
    Own,
    Numbered { first: i64, variants: u32 },
}
pub struct Codes {
    pub ty: Ty,
    pub how: How,
}

fn add(t: Ty, out: &mut Vec<Ty>) {
    match t.kind() {
        TyKind::ErrorSet(ts) => ts.iter().for_each(|t| add(*t, out)),
        _ if !out.contains(&t) => out.push(t),
        _ => {}
    }
}

pub fn has_own_numbers(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| p.adts[&d].c == Some(CKind::Number))
}

pub fn of_errors(p: &Program) -> Vec<Codes> {
    let mut exports: Vec<DefId> = p.of_c().map(|f| f.0).filter(|d| p.export(*d).is_some() && !p.is_std(*d)).collect();
    exports.sort();
    let mut all = vec![];
    exports.iter().flat_map(|d| p.sig(*d).fails.iter()).for_each(|t| add(*t, &mut all));
    all.sort_by_cached_key(|t| (t.as_adt().map(|a| a.0), p.ty_str(*t)));
    let mut next = 1;
    all.into_iter().map(|ty| {
        if has_own_numbers(p, ty) {
            return Codes { ty, how: How::Own };
        }
        let variants = ty.as_adt().map(|(d, _)| &p.adts[&d]).filter(|a| a.is_enum).map_or(0, |a| a.variants.len() as u32);
        let first = next;
        next += variants.max(1) as i64;
        Codes { ty, how: How::Numbered { first, variants } }
    }).collect()
}
