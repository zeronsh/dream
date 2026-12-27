use crate::*;
use dream_base::BitSet;
use std::cell::OnceCell;

#[derive(Clone, Default, Debug)]
pub struct Claims(BitSet);

#[derive(Clone, Default, Debug)]
pub struct Asked(OnceCell<Claims>);

impl Asked {
    pub fn about(&self, f: &Function) -> &Claims {
        self.0.get_or_init(|| Claims::of(f))
    }
    pub fn leave_more_than(&self, most: usize, f: &Function, blocks: &[Block]) -> bool {
        blocks.iter().map(|b| f.blocks[*b].insts.len()).sum::<usize>() > most && self.about(f).size(f, blocks) > most
    }
}

impl Claims {
    pub fn of(f: &Function) -> Claims {
        Claims::such(f, |_, _| true)
    }

    pub fn such(f: &Function, wanted: impl FnMut(Block, InstId) -> bool) -> Claims {
        Claims::made_in(f, f.blocks.ids(), wanted)
    }

    pub fn within(f: &Function, blocks: &[Block]) -> Claims {
        Claims::made_in(f, blocks.iter().copied(), |_, _| true)
    }

    fn made_in(f: &Function, blocks: impl Iterator<Item = Block>, mut wanted: impl FnMut(Block, InstId) -> bool) -> Claims {
        let mut open: Vec<InstId> = vec![];
        for b in blocks {
            for &i in &f.blocks[b].insts {
                if matches!(f.insts[i].op, Inst::Assume(_)) && wanted(b, i) {
                    open.push(i);
                }
            }
        }
        let mut found = Claims::default();
        if open.is_empty() {
            return found;
        }
        let (mut uses, mut placed) = (vec![0u32; f.values.len()], vec![false; f.insts.len()]);
        for b in f.blocks.iter() {
            for i in &b.insts {
                placed[i.0 as usize] = true;
                f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
            }
            f.term_operands(&b.term, |v| uses[v.0 as usize] += 1);
        }
        while let Some(i) = open.pop() {
            found.0.insert(i.0 as usize);
            f.operands(&f.insts[i].op, |v| {
                uses[v.0 as usize] -= 1;
                if let Def::Inst(from, _) = f.values[v].def
                    && placed[from.0 as usize]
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
        let mut speaks = Claims::that_speak_of(f, wanted);
        Claims::such(f, |_, i| speaks(i))
    }

    pub fn that_speak_of<'a>(f: &'a Function, wanted: &[Value]) -> impl FnMut(InstId) -> bool + 'a {
        let (mut asked, mut silent) = (BitSet::default(), BitSet::default());
        wanted.iter().for_each(|v| _ = asked.insert(v.0 as usize));
        let (mut open, mut walked) = (vec![], vec![]);
        move |i| {
            open.clear();
            walked.clear();
            f.operands(&f.insts[i].op, |v| open.push(v));
            while let Some(v) = open.pop() {
                if asked.contains(v.0 as usize) {
                    walked.iter().for_each(|i| silent.remove(*i));
                    return true;
                }
                if let Def::Inst(from, _) = f.values[v].def
                    && silent.insert(from.0 as usize)
                {
                    walked.push(from.0 as usize);
                    f.operands(&f.insts[from].op, |v| open.push(v));
                }
            }
            false
        }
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
