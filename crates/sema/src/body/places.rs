use super::Fcx;
use dream_base::{FxHashMap, Symbol};
use dream_thir::DefId;
use std::cell::RefCell;

const FEW: usize = 16;
const ASKED_OFTEN: u32 = 8;

#[derive(Default)]
struct Names {
    asked: u32,
    at: FxHashMap<Symbol, u32>,
}
#[derive(Default)]
pub struct Places(RefCell<FxHashMap<DefId, Names>>);

impl Fcx<'_> {
    pub fn place_of<T>(&self, d: DefId, list: &[T], name: Symbol, of: impl Fn(&T) -> Symbol) -> Option<u32> {
        let search = || list.iter().position(|x| of(x) == name).map(|i| i as u32);
        if list.len() <= FEW {
            return search();
        }
        let mut all = self.places.0.borrow_mut();
        let names = all.entry(d).or_default();
        names.asked += 1;
        if names.asked < ASKED_OFTEN {
            return search();
        }
        if names.at.is_empty() {
            list.iter().enumerate().for_each(|(i, x)| {
                names.at.entry(of(x)).or_insert(i as u32);
            });
        }
        names.at.get(&name).copied()
    }
}
