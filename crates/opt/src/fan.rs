use dream_base::FxHashMap;
use dream_ir::*;

const FEW: usize = 8;

#[derive(Clone, Copy)]
pub struct Edge {
    pub index: u32,
    pub key: Option<i64>,
    pub target: Target,
}

#[derive(Default)]
pub struct Fans {
    sorted: FxHashMap<Block, Vec<(Block, u32)>>,
}

impl Fans {
    pub fn of(f: &Function, blocks: &[Block]) -> Fans {
        let mut fans = Fans::default();
        blocks.iter().for_each(|b| fans.note(f, *b));
        fans
    }
    pub fn note(&mut self, f: &Function, b: Block) {
        let Term::Switch { cases, default, .. } = f.blocks[b].term else { return };
        if cases.len() <= FEW {
            return;
        }
        let mut edges: Vec<(Block, u32)> = f.cases[cases].iter().map(|c| c.1.block).chain([default.block]).zip(0..).collect();
        edges.sort_unstable();
        self.sorted.insert(b, edges);
    }
    #[inline]
    pub fn edges(&self, f: &Function, from: Block, to: Block, mut visit: impl FnMut(Edge)) {
        if let (Some(sorted), Term::Switch { cases, default, .. }) = (self.sorted.get(&from), f.blocks[from].term) {
            let first = sorted.partition_point(|e| e.0 < to);
            for &(_, index) in sorted[first..].iter().take_while(|e| e.0 == to) {
                let case = f.cases[cases].get(index as usize);
                visit(Edge { index, key: case.map(|c| c.0), target: case.map_or(default, |c| c.1) });
            }
            return;
        }
        let cases = if let Term::Switch { cases, .. } = f.blocks[from].term { &f.cases[cases] } else { &[] };
        let mut index = 0;
        f.successors(from, |target| {
            if target.block == to {
                visit(Edge { index, key: cases.get(index as usize).map(|c| c.0), target });
            }
            index += 1;
        });
    }
    pub fn only_case(&self, f: &Function, from: Block, to: Block) -> Option<i64> {
        let (mut hits, mut key) = (0, None);
        self.edges(f, from, to, |e| (hits, key) = (hits + 1, e.key));
        key.filter(|_| hits == 1)
    }
}
