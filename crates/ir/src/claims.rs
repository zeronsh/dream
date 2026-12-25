use crate::*;
use dream_base::BitSet;

#[derive(Clone, Default, Debug)]
pub struct Claims(BitSet);

impl Claims {
    pub fn of(f: &Function) -> Claims {
        Claims::such(f, |_, _| true)
    }

    pub fn such(f: &Function, mut wanted: impl FnMut(Block, InstId) -> bool) -> Claims {
        let mut says = |b: Block, i: InstId| matches!(f.insts[i].op, Inst::Assume(_)) && wanted(b, i);
        let mut open: Vec<InstId> = f.blocks.iter_enumerated().flat_map(|(b, d)| d.insts.iter().map(move |i| (b, *i))).filter(|x| says(x.0, x.1)).map(|x| x.1).collect();
        let mut found = Claims::default();
        if open.is_empty() {
            return found;
        }
        let (mut uses, mut placed) = (vec![0u32; f.values.len()], BitSet::new(f.insts.len()));
        for b in f.blocks.iter() {
            for i in &b.insts {
                placed.insert(i.0 as usize);
                f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
            }
            f.term_operands(&b.term, |v| uses[v.0 as usize] += 1);
        }
        while let Some(i) = open.pop() {
            found.0.insert(i.0 as usize);
            f.operands(&f.insts[i].op, |v| {
                uses[v.0 as usize] -= 1;
                if let Def::Inst(from, _) = f.values[v].def
                    && placed.contains(from.0 as usize)
                    && !f.insts[from].op.has_effect()
                    && f.insts[from].results().all(|r| uses[r.0 as usize] == 0)
                {
                    open.push(from);
                }
            });
        }
        found
    }

    pub fn are_none(&self) -> bool {
        self.0 == BitSet::default()
    }

    pub fn about(f: &Function, wanted: &[Value]) -> Claims {
        let mut seen = BitSet::default();
        Claims::such(f, |_, i| {
            seen.clear();
            let mut open = vec![];
            f.operands(&f.insts[i].op, |v| open.push(v));
            while let Some(v) = open.pop() {
                if wanted.contains(&v) {
                    return true;
                }
                if let Def::Inst(from, _) = f.values[v].def
                    && seen.insert(from.0 as usize)
                {
                    f.operands(&f.insts[from].op, |v| open.push(v));
                }
            }
            false
        })
    }

    #[inline]
    pub fn has(&self, i: InstId) -> bool {
        self.0.contains(i.0 as usize)
    }

    pub fn work<'a>(&'a self, f: &'a Function, b: Block) -> impl Iterator<Item = InstId> + Clone + 'a {
        f.blocks[b].insts.iter().copied().filter(|i| !self.has(*i))
    }

    pub fn size(&self, f: &Function, blocks: &[Block]) -> usize {
        blocks.iter().map(|b| self.work(f, *b).count()).sum()
    }

    pub fn live(&self, f: &Function) -> usize {
        f.blocks.ids().map(|b| self.work(f, b).count() + 1).sum()
    }

    pub fn forget(&self, f: &mut Function) -> bool {
        let mut changed = false;
        for b in f.blocks.iter_mut() {
            let n = b.insts.len();
            b.insts.retain(|i| !self.has(*i));
            changed |= b.insts.len() != n;
        }
        changed
    }
}
