use crate::card::Made;
use dream_base::Span;
use dream_ir::compact::{pack_as, unpack};
use dream_ir::describe::{Names, Numbering};
use dream_ir::{FuncId, Function, GlobalId, SigId, TrapCode};

#[derive(Default, PartialEq, Debug)]
pub struct Finished {
    pub made: Made,
    pub least: u8,
    pub otherwise: Option<(u32, Made)>,
    pub early: Option<Function>,
    pub troubles: Vec<(TrapCode, Span, Span)>,
}

struct NamesNothing;
impl Names for NamesNothing {
    fn span(&mut self, span: Span) -> Option<Span> {
        span.is_none().then_some(span)
    }
    fn func(&mut self, _: FuncId) -> Option<FuncId> {
        None
    }
    fn global(&mut self, _: GlobalId) -> Option<GlobalId> {
        None
    }
    fn sig(&mut self, _: SigId) -> Option<SigId> {
        None
    }
}

fn put(out: &mut Vec<u8>, v: u32) {
    out.extend(v.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put(out, bytes.len() as u32);
    out.extend(bytes);
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn u32(&mut self) -> Option<u32> {
        let (word, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(u32::from_le_bytes(*word))
    }
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }
    fn made(&mut self) -> Option<Made> {
        Some(Made { code: self.bytes()?.to_vec(), facts: self.bytes()?.to_vec() })
    }
}

impl Finished {
    pub fn packed(&self, spans: &Numbering<Span>) -> Option<Vec<u8>> {
        let Finished { made, least, otherwise, early, troubles } = self;
        let mut out = Vec::with_capacity(made.code.len() + 256);
        put(&mut out, *least as u32);
        put(&mut out, troubles.len() as u32);
        for (code, own, site) in troubles {
            put(&mut out, *code as u32);
            put(&mut out, *spans.index.get(own)?);
            put(&mut out, *spans.index.get(site)?);
        }
        let early = early.as_ref().map(|f| pack_as(f, &f.sig, &f.attrs, &mut NamesNothing).ok_or(())).transpose().ok()?;
        put(&mut out, early.is_some() as u32 | (otherwise.is_some() as u32) << 1);
        early.iter().for_each(|f| put_bytes(&mut out, f));
        otherwise.iter().for_each(|o| put(&mut out, o.0));
        for made in std::iter::once(made).chain(otherwise.iter().map(|o| &o.1)) {
            put_bytes(&mut out, &made.code);
            put_bytes(&mut out, &made.facts);
        }
        Some(out)
    }

    pub fn unpacked(from: &[u8], spans: &[Span]) -> Option<Finished> {
        let mut r = Reader(from);
        let (least, count) = (r.u32()? as u8, r.u32()?);
        let mut trouble = || Some((*TrapCode::ALL.get(r.u32()? as usize)?, *spans.get(r.u32()? as usize)?, *spans.get(r.u32()? as usize)?));
        let troubles = (0..count).map(|_| trouble()).collect::<Option<Vec<_>>>()?;
        let has = r.u32()?;
        let early = if has & 1 != 0 { Some(unpack(r.bytes()?)) } else { None };
        let at = if has & 2 != 0 { Some(r.u32()?) } else { None };
        let made = r.made()?;
        let otherwise = at.map(|at| Some((at, r.made()?)));
        let otherwise = if let Some(o) = otherwise { Some(o?) } else { None };
        r.0.is_empty().then_some(Finished { made, least, otherwise, early, troubles })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all() -> (Numbering<Span>, Vec<Finished>) {
        let span = |at: u32| Span { lo: at, hi: at + 3 };
        let mut spans = Numbering::default();
        for at in [40, 7, 90] {
            spans.of(span(at));
        }
        let m = dream_ir::parse::parse_module("func @f(v0: i64) -> i64 {\nb0:\n  v1 = iconst.i64 3\n  v2 = add v0, v1\n  ret v2\n}\n").unwrap();
        let made = |n: u8| Made { code: vec![n; n as usize * 5], facts: vec![!n; n as usize] };
        let troubles = vec![(TrapCode::Bounds, span(7), span(90)), (TrapCode::Panic, span(40), span(40))];
        let whole = Finished { made: made(9), least: 5, otherwise: Some((3, made(4))), early: m.bodies.iter().flatten().next().cloned(), troubles };
        let plain = Finished { made: made(2), ..Finished::default() };
        (spans, vec![whole, plain])
    }

    #[test]
    fn a_finished_shader_comes_back_as_it_was_and_cut_or_longer_not_at_all() {
        let (spans, all) = all();
        for finished in all {
            let packed = finished.packed(&spans).unwrap();
            assert!(Finished::unpacked(&packed, &spans.items).as_ref() == Some(&finished));
            assert!((0..packed.len()).all(|n| Finished::unpacked(&packed[..n], &spans.items).is_none()));
            assert!(Finished::unpacked(&[&packed[..], &[0]].concat(), &spans.items).is_none());
        }
    }

    #[test]
    fn a_shader_that_names_a_place_nobody_described_is_not_kept() {
        let (_, all) = all();
        assert!(all[0].packed(&Numbering::default()).is_none() && all[1].packed(&Numbering::default()).is_some());
    }
}
