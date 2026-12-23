use crate::code::Num;
use dream_ir::{Sig, Type};

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Shape {
    pub params: Vec<Num>,
    pub types: Vec<Num>,
    pub aside: Vec<(Num, u8)>,
    pub rets: Vec<u32>,
    pub errs: Vec<u32>,
    pub fails: bool,
}

fn parts(ty: Type) -> impl Iterator<Item = Num> {
    std::iter::repeat_n(Num::of(ty), (ty.bytes() / 16).max(1) as usize)
}

impl Shape {
    pub fn of(sig: &Sig) -> Shape {
        let mut s = Shape { params: sig.params.iter().flat_map(|p| parts(p.ty)).collect(), fails: sig.errs.is_some(), ..Shape::default() };
        s.types = sig.rets.iter().flat_map(|ty| parts(*ty)).collect();
        s.rets = (0..s.types.len() as u32).collect();
        for num in sig.errs.iter().flatten().flat_map(|ty| parts(*ty)) {
            let free = (0..s.types.len() as u32).find(|k| s.types[*k as usize] == num && !s.errs.contains(k));
            s.errs.push(free.unwrap_or((s.types.len() + s.aside.len()) as u32));
            if free.is_none() {
                let before = s.aside.iter().filter(|a| a.0 == num).count();
                s.aside.push((num, before as u8 + 1));
            }
        }
        s
    }
    pub fn signature(&self) -> (Vec<Num>, Vec<Num>) {
        let mut results = self.types.clone();
        results.extend(self.fails.then_some(Num::I32));
        (self.params.clone(), results)
    }
}
