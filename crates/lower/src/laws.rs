use crate::consts;
use crate::cx::*;
use crate::layout::*;
use dream_base::FxHashMap;
use dream_ir::{Laws, Type};
use dream_thir::*;

#[derive(Default)]
pub struct Known {
    of: FxHashMap<DefId, Vec<(DefId, LawShape)>>,
    undone: Vec<DefId>,
}

impl Known {
    pub fn new(p: &Program) -> Known {
        let mut k = Known::default();
        for (law, l) in p.laws.iter().filter(|(_, l)| l.proven) {
            for s in &l.shapes {
                k.of.entry(s.of).or_default().push((*law, *s));
                if let LawKind::Undoes(g) = s.kind {
                    k.undone.push(g);
                }
            }
        }
        k
    }
    pub fn lawful(&self, d: DefId) -> bool {
        !self.of.is_empty() && (self.of.contains_key(&d) || self.undone.contains(&d))
    }
}

pub fn of(cx: &Cx, key: InstKey) -> Laws {
    let known = &cx.shared.laws;
    if !known.lawful(key.def) || !key.args.is_empty() {
        return Laws::NONE;
    }
    let sig = cx.p.sig(key.def);
    let ret = cx.layout(sig.ret);
    let given: Vec<Lay> = sig.params.iter().map(|p| cx.layout(p.ty)).collect();
    let plain = |l: &Lay| l.ssa && l.n() > 0 && l.comps.iter().all(|c| c.ty != Type::PTR) && (!cx.opts.check_facts || exact(l));
    let values = given.iter().all(plain) && plain(&ret) && sig.params.iter().all(|p| p.mode != Mode::Mut);
    if !values {
        return Laws::NONE;
    }
    let mut laws = Laws { name: key.def.0 + 1, ..Laws::NONE };
    let hold = |laws: &mut Laws, bit: u8, s: &LawShape| {
        laws.hold |= bit;
        laws.defined_alike |= if s.defined_alike { bit } else { 0 };
    };
    for (law, s) in known.of.get(&key.def).into_iter().flatten() {
        let closed = given.iter().all(|l| l.ty == ret.ty);
        let element = || {
            let data = consts::bytes_of(cx, (*law, &[], s.at.0), ret.ty)?;
            let read = |c: &Comp| {
                let mut word = [0; 8];
                let n = c.ty.bytes() as usize;
                word[..n].copy_from_slice(data.get(c.off as usize..c.off as usize + n)?);
                Some(i64::from_le_bytes(word))
            };
            Some(&*ret.comps.iter().map(read).collect::<Option<Vec<i64>>>()?.leak())
        };
        match s.kind {
            LawKind::Associative if closed => hold(&mut laws, Laws::ASSOCIATIVE, s),
            LawKind::Commutative if closed => hold(&mut laws, Laws::COMMUTATIVE, s),
            LawKind::Idempotent if closed => hold(&mut laws, Laws::IDEMPOTENT, s),
            LawKind::LeftIdentity | LawKind::RightIdentity if closed && exact(ret) => {
                let Some(e) = element() else { continue };
                if laws.identity.is_empty() || laws.identity == e {
                    laws.identity = e;
                    let bit = if s.kind == LawKind::LeftIdentity { Laws::LEFT_IDENTITY } else { Laws::RIGHT_IDENTITY };
                    laws.hold |= bit;
                    laws.defined_alike |= if s.defined_alike { bit } else { 0 };
                }
            }
            LawKind::Undoes(g) if laws.undoes == 0 => {
                laws.undoes = g.0 + 1;
                laws.hold |= Laws::UNDOES;
                laws.defined_alike |= if s.defined_alike { Laws::UNDOES } else { 0 };
            }
            _ => {}
        }
    }
    laws
}

fn exact(l: Lay) -> bool {
    match &l.kind {
        Kind::Struct(fields) => fields.iter().all(|f| exact(f.lay)),
        Kind::Array { elem, .. } => exact(elem),
        Kind::Enum { variants, .. } => variants.iter().all(|v| v.fields.is_empty()),
        _ => true,
    }
}
