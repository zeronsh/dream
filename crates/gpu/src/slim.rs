use crate::spirv::{ext, op, put};
use dream_base::{FxHashMap, FxHashSet};

type Id = u32;

#[derive(Clone, Debug)]
struct Ins {
    op: u16,
    w: Vec<u32>,
}

#[derive(Clone)]
struct Block {
    id: Id,
    code: Vec<Ins>,
}

#[derive(Clone)]
struct Slim {
    next: Id,
    globals: Vec<Ins>,
    blocks: Vec<Block>,
    types: FxHashMap<Id, Id>,
    global_of: FxHashMap<Id, usize>,
    marks: FxHashSet<Id>,
    beside: Vec<Ins>,
}

const MARK_NO_CONTRACTION: u32 = 42;
const CLASS_INPUT: u32 = 1;
const CLASS_FUNCTION: u32 = 7;
const CLASS_PUSH: u32 = 9;
const CLASS_STORAGE: u32 = 12;
const DECORATE_BLOCK: u32 = 2;
const DECORATE_NON_WRITABLE: u32 = 24;
const DECORATE_OFFSET: u32 = 35;
const MOST_TRIES: usize = 8;

fn has_type(op: u16) -> bool {
    has_result(op) && op != op::LABEL
}
fn has_result(op: u16) -> bool {
    !matches!(
        op,
        op::STORE | op::ATOMIC_STORE | op::CONTROL_BARRIER | op::SELECTION_MERGE | op::LOOP_MERGE | op::BRANCH | op::BRANCH_CONDITIONAL | op::KILL | op::RETURN | op::RETURN_VALUE | op::UNREACHABLE | op::FUNCTION_END
    )
}
fn names(op: u16, k: usize) -> bool {
    match op {
        op::VARIABLE | op::FUNCTION => k != 2,
        op::CONSTANT | op::TYPE_VECTOR | op::TYPE_IMAGE => k < 2,
        op::TYPE_INT | op::TYPE_FLOAT => k < 1,
        op::TYPE_POINTER => k != 1,
        op::EXT_INST | op::NEAR_BIT_COUNT..=op::NEAR_XOR => k != 3,
        op::COMPOSITE_EXTRACT => k < 3,
        op::VECTOR_SHUFFLE => k < 4,
        op::SELECTION_MERGE => k < 1,
        op::LOOP_MERGE => k < 2,
        op::IMAGE_SAMPLE_EXPLICIT_LOD | op::IMAGE_FETCH => k != 4,
        _ => true,
    }
}
fn is_pure(op: u16) -> bool {
    matches!(op, op::ACCESS_CHAIN | op::COMPOSITE_CONSTRUCT..=op::COMPOSITE_EXTRACT | op::VECTOR_SHUFFLE | op::EXT_INST | op::LOAD | op::PHI) || (op::CONVERT_F_TO_U..=op::BIT_COUNT).contains(&op)
}
fn goes_by_lanes(op: u16) -> bool {
    matches!(
        op,
        op::CONVERT_F_TO_U
            | op::CONVERT_F_TO_S
            | op::CONVERT_S_TO_F
            | op::CONVERT_U_TO_F
            | op::BITCAST
            | op::EXT_INST
            | op::I_ADD
            | op::I_SUB
            | op::I_MUL
            | op::F_NEGATE
            | op::F_ADD
            | op::F_SUB
            | op::F_MUL
            | op::F_DIV
            | op::BITWISE_AND
            | op::BITWISE_OR
            | op::BITWISE_XOR
            | op::SHIFT_LEFT_LOGICAL
            | op::SHIFT_RIGHT_LOGICAL
    )
}
fn may_swap(op: u16) -> bool {
    matches!(op, op::I_ADD | op::I_MUL | op::F_ADD | op::F_MUL | op::BITWISE_AND | op::BITWISE_OR | op::BITWISE_XOR)
}

impl Ins {
    fn result(&self) -> Option<Id> {
        has_result(self.op).then(|| self.w[has_type(self.op) as usize])
    }
    fn args(&self) -> impl Iterator<Item = Id> + '_ {
        let from = has_result(self.op) as usize + has_type(self.op) as usize;
        self.w.iter().enumerate().skip(from).filter(|(k, _)| names(self.op, *k)).map(|x| *x.1)
    }
    fn size(&self) -> i32 {
        self.w.len() as i32 + 1
    }
}

pub fn slim(all: Vec<u32>) -> Vec<u32> {
    let mut list = vec![];
    let mut at = 5;
    while at < all.len() {
        let n = (all[at] >> 16) as usize;
        list.push(Ins { op: all[at] as u16, w: all[at + 1..at + n].to_vec() });
        at += n;
    }
    let from = list.iter().position(|i| i.op == op::FUNCTION).unwrap();
    let mut body = list.split_off(from);
    let first_global = list.iter().position(|i| (op::TYPE_VOID..op::FUNCTION).contains(&i.op)).unwrap();
    let globals = list.split_off(first_global);
    let head = list;
    let function = body.remove(0);
    let end = body.iter().position(|i| i.op == op::FUNCTION_END).unwrap();
    let beside = body.split_off(end + 1);
    let mut blocks: Vec<Block> = vec![];
    for i in body {
        match i.op {
            op::LABEL => blocks.push(Block { id: i.w[0], code: vec![] }),
            op::FUNCTION_END => {}
            _ => blocks.last_mut().unwrap().code.push(i),
        }
    }
    let marks = head.iter().filter(|i| i.op == op::DECORATE && i.w[1] == MARK_NO_CONTRACTION).map(|i| i.w[0]).collect();
    let mut s = Slim { next: all[3], globals, blocks, types: FxHashMap::default(), global_of: FxHashMap::default(), marks, beside };
    for k in 0..s.globals.len() {
        s.know(k);
    }
    s.joins_carry_values();
    s.inputs_are_read_once();
    let (mut typed, mut own_head) = (s.clone(), head.clone());
    let is_typed = typed.given_words_have_kinds(&mut own_head);
    let plain = s.finished(head, &all[..5], &function);
    if !is_typed {
        return plain;
    }
    let typed = typed.finished(own_head, &all[..5], &function);
    if typed.len() < plain.len() { typed } else { plain }
}

fn followers(code: &[Ins]) -> Vec<Id> {
    let Some(end) = code.last() else { return vec![] };
    let mut to = match end.op {
        op::BRANCH => end.w.clone(),
        op::BRANCH_CONDITIONAL => end.w[1..3].to_vec(),
        _ => vec![],
    };
    to.dedup();
    to
}

impl Slim {
    fn know(&mut self, k: usize) {
        let i = &self.globals[k];
        let id = match i.op {
            op::CONSTANT | op::CONSTANT_TRUE | op::CONSTANT_FALSE | op::CONSTANT_COMPOSITE | op::VARIABLE | op::UNDEF => {
                self.types.insert(i.w[1], i.w[0]);
                i.w[1]
            }
            _ => i.w[0],
        };
        self.global_of.insert(id, k);
    }
    fn id(&mut self) -> Id {
        self.next += 1;
        self.next - 1
    }
    fn global(&mut self, op: u16, words: &[u32]) -> Id {
        let own = matches!(op, op::CONSTANT_COMPOSITE | op::UNDEF) as usize;
        let same = |i: &&Ins| i.op == op && i.w.len() == words.len() + 1 && i.w[..own] == words[..own] && i.w[own + 1..] == words[own..];
        if let Some(i) = self.globals.iter().find(same) {
            return i.w[own];
        }
        let id = self.id();
        let mut w = words.to_vec();
        w.insert(own, id);
        self.globals.push(Ins { op, w });
        self.know(self.globals.len() - 1);
        id
    }
    fn known(&self, id: Id) -> Option<&Ins> {
        self.global_of.get(&id).map(|k| &self.globals[*k])
    }
    fn is_constant(&self, id: Id) -> bool {
        self.known(id).is_some_and(|i| matches!(i.op, op::CONSTANT | op::CONSTANT_TRUE | op::CONSTANT_FALSE))
    }
    fn number(&self, id: Id) -> Option<u32> {
        self.known(id).filter(|i| i.op == op::CONSTANT).map(|i| i.w[2])
    }

    fn finished(mut self, mut head: Vec<Ins>, start: &[u32], function: &Ins) -> Vec<u32> {
        self.nothing_is_made_twice();
        self.bounds_are_asked_at_once();
        self.lanes_go_together();
        self.sweep(&mut head);
        let mut out = start.to_vec();
        out[3] = self.next;
        for i in head.iter().chain(&self.globals).chain([function]) {
            put(&mut out, i.op, &i.w);
        }
        for b in &self.blocks {
            put(&mut out, op::LABEL, &[b.id]);
            b.code.iter().for_each(|i| put(&mut out, i.op, &i.w));
        }
        put(&mut out, op::FUNCTION_END, &[]);
        self.beside.iter().for_each(|i| put(&mut out, i.op, &i.w));
        out
    }
    fn code(&self) -> impl Iterator<Item = &Ins> {
        self.blocks.iter().flat_map(|b| &b.code)
    }
    fn renamed(&mut self, same: &FxHashMap<Id, Id>) {
        for i in self.blocks.iter_mut().flat_map(|b| &mut b.code) {
            for k in 0..i.w.len() {
                while names(i.op, k)
                    && let Some(x) = same.get(&i.w[k])
                {
                    i.w[k] = *x;
                }
            }
        }
    }

    fn nothing_is_made_twice(&mut self) {
        let place: FxHashMap<Id, usize> = self.blocks.iter().enumerate().map(|(k, b)| (b.id, k)).collect();
        let n = self.blocks.len();
        let mut above: Vec<Option<usize>> = vec![None; n];
        let common = |above: &[Option<usize>], mut a: usize, mut b: usize| {
            while a != b {
                if a > b {
                    a = above[a].unwrap();
                } else {
                    b = above[b].unwrap();
                }
            }
            a
        };
        for k in 0..n {
            for t in followers(&self.blocks[k].code) {
                let t = place[&t];
                if t > k && (k == 0 || above[k].is_some()) {
                    above[t] = Some(above[t].map_or(k, |old| common(&above, old, k)));
                }
            }
        }
        let mut same: FxHashMap<Id, Id> = FxHashMap::default();
        let mut made: FxHashMap<(u16, Vec<u32>), Vec<(usize, Id)>> = FxHashMap::default();
        for k in 0..n {
            let mut code = std::mem::take(&mut self.blocks[k].code);
            code.retain_mut(|i| {
                for j in 0..i.w.len() {
                    if names(i.op, j)
                        && let Some(x) = same.get(&i.w[j])
                    {
                        i.w[j] = *x;
                    }
                }
                if !is_pure(i.op) || matches!(i.op, op::LOAD | op::PHI) {
                    return true;
                }
                let mut key = i.w.clone();
                let id = key.remove(1);
                let all = made.entry((i.op, key)).or_default();
                let reaches = |from: usize| std::iter::successors(Some(k), |b| above[*b]).any(|b| b == from);
                if let Some((_, old)) = all.iter().find(|(b, old)| reaches(*b) && self.marks.contains(old) == self.marks.contains(&id)) {
                    same.insert(id, *old);
                    return false;
                }
                all.push((k, id));
                true
            });
            self.blocks[k].code = code;
        }
        self.renamed(&same);
    }

    fn given_words_have_kinds(&mut self, head: &mut Vec<Ins>) -> bool {
        let real = self.global(op::TYPE_FLOAT, &[32]);
        let word = self.global(op::TYPE_INT, &[32, 0]);
        let mut is_changed = false;
        let variables: Vec<(Id, u32, Id)> = self.globals.iter().filter(|i| i.op == op::VARIABLE && matches!(i.w[2], CLASS_PUSH | CLASS_STORAGE)).map(|i| (i.w[1], i.w[2], i.w[0])).collect();
        for (from, class, pointer) in variables {
            let block = self.known(pointer).unwrap().w[2];
            let list = self.known(block).unwrap().w[1];
            if self.known(list).is_none_or(|l| l.op != op::TYPE_ARRAY || l.w[1] != word) {
                continue;
            }
            let is_read = head.iter().any(|i| i.op == op::MEMBER_DECORATE && i.w[0] == block && i.w[2] == DECORATE_NON_WRITABLE);
            if class == CLASS_STORAGE && !is_read {
                continue;
            }
            let offset = head.iter().find(|i| i.op == op::MEMBER_DECORATE && i.w[0] == block && i.w[2] == DECORATE_OFFSET).unwrap().w[3];
            let mut chains: FxHashMap<Id, u32> = FxHashMap::default();
            let mut is_plain = true;
            for i in self.code().filter(|i| i.args().any(|x| x == from)) {
                match i.w.get(4).and_then(|k| self.number(*k)) {
                    Some(k) if i.op == op::ACCESS_CHAIN && i.w.len() == 5 => _ = chains.insert(i.w[1], k),
                    _ => is_plain = false,
                }
            }
            let mut loads: FxHashMap<Id, u32> = FxHashMap::default();
            for i in self.code() {
                match i.op {
                    op::LOAD if i.w.len() == 3 => _ = chains.get(&i.w[2]).map(|k| loads.insert(i.w[1], *k)),
                    _ => is_plain &= !i.args().any(|x| chains.contains_key(&x)),
                }
            }
            if !is_plain || loads.is_empty() {
                continue;
            }
            let mut kinds: std::collections::BTreeMap<u32, bool> = loads.values().map(|k| (*k, true)).collect();
            for i in self.code() {
                for x in i.args().filter(|_| i.op != op::BITCAST || i.w[0] != real) {
                    if let Some(k) = loads.get(&x) {
                        kinds.insert(*k, false);
                    }
                }
            }
            let mut members: Vec<(u32, u32, bool)> = vec![];
            let mut k = 0;
            let last = *kinds.keys().last().unwrap();
            while k <= last {
                let Some(kind) = kinds.get(&k).copied() else {
                    k += 1;
                    continue;
                };
                let at = offset + 4 * k;
                let fits = |n: &u32| at % [4, 4, 8, 16, 16][*n as usize] == 0 && (0..*n).all(|j| kinds.get(&(k + j)) == Some(&kind));
                let n = (1..=4).rev().find(fits).unwrap();
                members.push((k, n, kind));
                k += n;
            }
            is_changed = true;
            let types: Vec<Id> = members.iter().map(|(_, n, kind)| if *n == 1 { [word, real][*kind as usize] } else { self.global(op::TYPE_VECTOR, &[[word, real][*kind as usize], *n]) }).collect();
            let own = self.id();
            let mut w = vec![own];
            w.extend(&types);
            self.globals.push(Ins { op: op::TYPE_STRUCT, w });
            self.know(self.globals.len() - 1);
            let to = self.global(op::TYPE_POINTER, &[class, own]);
            let home = self.id();
            for i in head.iter_mut().filter(|i| i.op == op::DECORATE && i.w[0] == from) {
                i.w[0] = home;
            }
            head.push(Ins { op: op::DECORATE, w: vec![own, DECORATE_BLOCK] });
            if is_read {
                head.push(Ins { op: op::DECORATE, w: vec![home, DECORATE_NON_WRITABLE] });
            }
            for (m, (k, ..)) in members.iter().enumerate() {
                head.push(Ins { op: op::MEMBER_DECORATE, w: vec![own, m as u32, DECORATE_OFFSET, offset + 4 * k] });
            }
            self.globals.push(Ins { op: op::VARIABLE, w: vec![to, home, class] });
            self.know(self.globals.len() - 1);
            let mut parts: FxHashMap<u32, (Id, u32, u32, bool)> = FxHashMap::default();
            let mut first = vec![];
            for (m, ((k, n, kind), ty)) in members.iter().zip(&types).enumerate() {
                let to = self.global(op::TYPE_POINTER, &[class, *ty]);
                let m = self.global_number(word, m as u32);
                let (at, id) = (self.id(), self.id());
                first.push(Ins { op: op::ACCESS_CHAIN, w: vec![to, at, home, m] });
                first.push(Ins { op: op::LOAD, w: vec![*ty, id, at] });
                (0..*n).for_each(|j| _ = parts.insert(k + j, (id, j, *n, *kind)));
            }
            let mut same: FxHashMap<Id, Id> = FxHashMap::default();
            for b in &mut self.blocks {
                b.code.retain_mut(|i| {
                    let from = if i.op == op::BITCAST { i.w[2] } else { i.result().unwrap_or(0) };
                    let Some((id, j, n, kind)) = loads.get(&from).map(|k| parts[k]) else { return true };
                    if (i.op == op::BITCAST && i.w[0] == real) != kind {
                        return !kind;
                    }
                    if n == 1 {
                        same.insert(i.w[1], id);
                        return false;
                    }
                    *i = Ins { op: op::COMPOSITE_EXTRACT, w: vec![i.w[0], i.w[1], id, j] };
                    true
                });
            }
            self.renamed(&same);
            let at = self.blocks[0].code.iter().take_while(|i| i.op == op::VARIABLE).count();
            self.blocks[0].code.splice(at..at, first);
        }
        is_changed
    }
    fn global_number(&mut self, word: Id, k: u32) -> Id {
        if let Some(i) = self.globals.iter().find(|i| i.op == op::CONSTANT && i.w[0] == word && i.w[2] == k) {
            return i.w[1];
        }
        let id = self.id();
        self.globals.push(Ins { op: op::CONSTANT, w: vec![word, id, k] });
        self.know(self.globals.len() - 1);
        id
    }

    fn joins_carry_values(&mut self) {
        let mut plain: FxHashMap<Id, Id> = FxHashMap::default();
        for i in self.blocks.iter().flat_map(|b| &b.code).filter(|i| i.op == op::VARIABLE && i.w[2] == CLASS_FUNCTION) {
            let to = self.known(i.w[0]).unwrap().w[2];
            if self.known(to).unwrap().op != op::TYPE_ARRAY {
                plain.insert(i.w[1], to);
            }
        }
        for i in self.blocks.iter().flat_map(|b| &b.code) {
            let fine = |k: usize| i.op == op::LOAD && k == 2 && i.w.len() == 3 || i.op == op::STORE && k == 0 && i.w.len() == 2 || i.op == op::VARIABLE;
            for (k, x) in i.w.iter().enumerate() {
                if names(i.op, k) && !fine(k) {
                    plain.remove(x);
                }
            }
        }
        if plain.is_empty() {
            return;
        }
        let n = self.blocks.len();
        let place: FxHashMap<Id, usize> = self.blocks.iter().enumerate().map(|(k, b)| (b.id, k)).collect();
        let next: Vec<Vec<usize>> = self.blocks.iter().map(|b| followers(&b.code).iter().map(|t| place[t]).collect()).collect();
        let mut before = vec![vec![]; n];
        next.iter().enumerate().for_each(|(k, all)| all.iter().for_each(|t| before[*t].push(k)));
        let mut asked = vec![FxHashSet::default(); n];
        let mut given = vec![FxHashSet::default(); n];
        for (k, b) in self.blocks.iter().enumerate() {
            for i in &b.code {
                match i.op {
                    op::LOAD if plain.contains_key(&i.w[2]) && !given[k].contains(&i.w[2]) => _ = asked[k].insert(i.w[2]),
                    op::STORE if plain.contains_key(&i.w[0]) => _ = given[k].insert(i.w[0]),
                    _ => {}
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for k in (0..n).rev() {
                for t in &next[k] {
                    let more: Vec<Id> = asked[*t].iter().filter(|v| !given[k].contains(*v)).copied().collect();
                    for v in more {
                        changed |= asked[k].insert(v);
                    }
                }
            }
        }
        let mut same: FxHashMap<Id, Id> = FxHashMap::default();
        let mut leaving: Vec<FxHashMap<Id, Id>> = vec![FxHashMap::default(); n];
        let mut joins: Vec<Vec<(Id, Id)>> = vec![vec![]; n];
        for k in 0..n {
            let mut now = FxHashMap::default();
            let mut wanted: Vec<Id> = asked[k].iter().copied().collect();
            wanted.sort();
            for v in wanted {
                let value = match before[k][..] {
                    [] => self.global(op::UNDEF, &[plain[&v]]),
                    [from] if from < k => leaving[from][&v],
                    _ => {
                        let id = self.id();
                        joins[k].push((v, id));
                        id
                    }
                };
                now.insert(v, value);
            }
            self.blocks[k].code.retain(|i| match i.op {
                op::LOAD if plain.contains_key(&i.w[2]) => {
                    same.insert(i.w[1], now[&i.w[2]]);
                    false
                }
                op::STORE if plain.contains_key(&i.w[0]) => {
                    now.insert(i.w[0], *same.get(&i.w[1]).unwrap_or(&i.w[1]));
                    false
                }
                op::VARIABLE => !plain.contains_key(&i.w[1]),
                _ => true,
            });
            leaving[k] = now;
        }
        let mut phis: Vec<(usize, Id, Id, Vec<(Id, Id)>)> = vec![];
        for k in 0..n {
            for (v, id) in &joins[k] {
                let all = before[k].iter().map(|b| (leaving[*b][v], self.blocks[*b].id)).collect();
                phis.push((k, *id, plain[v], all));
            }
        }
        let find = |same: &FxHashMap<Id, Id>, mut x: Id| {
            while let Some(y) = same.get(&x) {
                x = *y;
            }
            x
        };
        let mut changed = true;
        while changed {
            changed = false;
            phis.retain(|(_, id, _, all)| {
                let mut one = None;
                for (x, _) in all {
                    let x = find(&same, *x);
                    if x != *id && one.is_some_and(|o| o != x) {
                        return true;
                    }
                    if x != *id {
                        one = Some(x);
                    }
                }
                let Some(one) = one else { return true };
                same.insert(*id, one);
                changed = true;
                false
            });
        }
        for (k, id, ty, all) in phis.into_iter().rev() {
            let mut w = vec![ty, id];
            all.iter().for_each(|(x, b)| w.extend([*x, *b]));
            self.blocks[k].code.insert(0, Ins { op: op::PHI, w });
        }
        for i in self.blocks.iter_mut().flat_map(|b| &mut b.code) {
            for k in 0..i.w.len() {
                if names(i.op, k) {
                    i.w[k] = find(&same, i.w[k]);
                }
            }
        }
    }

    fn inputs_are_read_once(&mut self) {
        let mut parts: FxHashMap<Id, Vec<Id>> = FxHashMap::default();
        for i in self.blocks.iter().flat_map(|b| &b.code).filter(|i| i.op == op::ACCESS_CHAIN && i.w.len() == 4) {
            let Some(from) = self.known(i.w[2]).filter(|v| v.op == op::VARIABLE && v.w[2] == CLASS_INPUT) else { continue };
            if self.number(i.w[3]).is_some() && self.known(self.known(from.w[0]).unwrap().w[2]).unwrap().op == op::TYPE_VECTOR {
                parts.entry(i.w[2]).or_default().push(i.w[1]);
            }
        }
        parts.retain(|_, all| all.len() > 1);
        let mut wholes: FxHashMap<Id, Id> = FxHashMap::default();
        let mut froms: Vec<Id> = parts.keys().copied().collect();
        froms.sort();
        let mut first = vec![];
        for from in froms {
            let ty = self.known(self.types[&from]).unwrap().w[2];
            let id = self.id();
            wholes.insert(from, id);
            first.push(Ins { op: op::LOAD, w: vec![ty, id, from] });
        }
        let lane_of: FxHashMap<Id, (Id, u32)> = {
            let chains = self.blocks.iter().flat_map(|b| &b.code).filter(|i| i.op == op::ACCESS_CHAIN && wholes.contains_key(&i.w[2]));
            chains.map(|i| (i.w[1], (wholes[&i.w[2]], self.number(i.w[3]).unwrap()))).collect()
        };
        for i in self.blocks.iter_mut().flat_map(|b| &mut b.code).filter(|i| i.op == op::LOAD) {
            if let Some((whole, lane)) = lane_of.get(&i.w[2]) {
                *i = Ins { op: op::COMPOSITE_EXTRACT, w: vec![i.w[0], i.w[1], *whole, *lane] };
            }
        }
        let at = self.blocks[0].code.iter().take_while(|i| i.op == op::VARIABLE).count();
        self.blocks[0].code.splice(at..at, first);
    }

    fn bounds_are_asked_at_once(&mut self) {
        let all: FxHashMap<Id, [Id; 2]> = self.code().filter(|i| i.op == op::EXT_INST && i.w[3] == ext::N_MAX).map(|i| (i.w[1], [i.w[4], i.w[5]])).collect();
        let bound = |x: Id| self.number(x).map(f32::from_bits).filter(|k| !k.is_nan());
        let mut now = vec![];
        for (k, b) in self.blocks.iter().enumerate() {
            for (j, i) in b.code.iter().enumerate().filter(|(_, i)| i.op == op::EXT_INST && i.w[3] == ext::N_MIN) {
                let [x, y] = [i.w[4], i.w[5]];
                let Some((most, [a, b])) = [(x, y), (y, x)].into_iter().find_map(|(most, inner)| bound(most).and(all.get(&inner)).map(|l| (most, *l))) else { continue };
                let Some((v, least)) = [(a, b), (b, a)].into_iter().find(|(_, c)| bound(*c).is_some_and(|c| c <= bound(most).unwrap())) else { continue };
                now.push((k, j, vec![i.w[0], i.w[1], i.w[2], ext::N_CLAMP, v, least, most]));
            }
        }
        for (k, j, w) in now {
            self.blocks[k].code[j].w = w;
        }
    }
    fn lanes_go_together(&mut self) {
        let mut uses: FxHashMap<Id, u32> = FxHashMap::default();
        for x in self.blocks.iter().flat_map(|b| &b.code).flat_map(|i| i.args()) {
            *uses.entry(x).or_default() += 1;
        }
        for i in self.blocks.iter().flat_map(|b| &b.code).filter(|i| has_type(i.op)) {
            self.types.insert(i.w[1], i.w[0]);
        }
        let mut lanes: FxHashMap<Id, (Id, u32)> = FxHashMap::default();
        for i in self.blocks.iter().flat_map(|b| &b.code).filter(|i| i.op == op::COMPOSITE_EXTRACT && i.w.len() == 4) {
            if self.known(self.types[&i.w[2]]).is_some_and(|t| t.op == op::TYPE_VECTOR) {
                lanes.insert(i.w[1], (i.w[2], i.w[3]));
            }
        }
        for k in 0..self.blocks.len() {
            let mut at = self.blocks[k].code.len();
            while at > 0 {
                at -= 1;
                let i = &self.blocks[k].code[at];
                if i.op != op::COMPOSITE_CONSTRUCT || !i.w[2..].iter().all(|x| self.is_single(*x)) {
                    continue;
                }
                at = self.together(k, at, &mut uses, &lanes);
            }
        }
    }
    fn is_single(&self, x: Id) -> bool {
        self.types.get(&x).and_then(|t| self.known(*t)).is_some_and(|t| matches!(t.op, op::TYPE_FLOAT | op::TYPE_INT))
    }
    fn together(&mut self, k: usize, at: usize, uses: &mut FxHashMap<Id, u32>, lanes: &FxHashMap<Id, (Id, u32)>) -> usize {
        let code = std::mem::take(&mut self.blocks[k].code);
        let here: FxHashMap<Id, usize> = code[..at].iter().enumerate().filter_map(|(k, i)| Some((i.result()?, k))).collect();
        let (known_before, next_before) = (self.globals.len(), self.next);
        let mut barred = FxHashSet::default();
        for _ in 0..MOST_TRIES {
            let mut p = Pack { code: &code, at, here: &here, lanes, barred: &barred, out: vec![], taken: vec![], made: FxHashMap::default(), decorated: vec![] };
            let seed = &code[at];
            let root = self.pack(&mut p, &seed.w[2..]);
            let (mut out, taken, decorated) = (p.out, p.taken, p.decorated);
            let mut left = uses.clone();
            for x in out.iter().flat_map(|i| i.args()) {
                *left.entry(x).or_default() += 1;
            }
            *left.entry(root).or_default() += 1;
            let mut gone = FxHashSet::from_iter([at]);
            let mut work: Vec<Id> = seed.args().collect();
            while let Some(x) = work.pop() {
                let n = left.get_mut(&x).unwrap();
                *n -= 1;
                if *n == 0
                    && let Some(j) = here.get(&x)
                    && is_pure(code[*j].op)
                {
                    gone.insert(*j);
                    work.extend(code[*j].args());
                }
            }
            let stays: Vec<Id> = taken.iter().filter(|x| !gone.contains(&here[*x])).copied().collect();
            let new: i32 = out.iter().chain(&self.globals[known_before..]).map(|i| i.size()).sum();
            let old: i32 = gone.iter().map(|j| code[*j].size()).sum();
            let is_better = stays.is_empty() && new < old;
            if !is_better {
                self.globals.truncate(known_before);
                self.global_of.retain(|_, k| *k < known_before);
                self.next = next_before;
            }
            if !stays.is_empty() {
                barred.extend(stays);
                continue;
            }
            if !is_better {
                break;
            }
            let built = seed.w[1];
            match out.last_mut() {
                Some(last) if last.w[1] == root => {
                    left.remove(&root);
                    last.w[1] = built;
                }
                _ => out.push(Ins { op: op::COPY, w: vec![seed.w[0], built, root] }),
            }
            for i in &out {
                self.types.insert(i.w[1], i.w[0]);
            }
            self.marks.extend(decorated.iter().map(|x| if *x == root { built } else { *x }));
            *uses = left;
            let mut all = vec![];
            for (j, i) in code.into_iter().enumerate() {
                if j == at {
                    all.append(&mut out);
                } else if !gone.contains(&j) {
                    all.push(i);
                }
            }
            self.blocks[k].code = all;
            return at - gone.iter().filter(|j| **j < at).count();
        }
        self.blocks[k].code = code;
        at
    }

    fn vector_of(&mut self, one: Id, n: usize) -> Id {
        self.global(op::TYPE_VECTOR, &[one, n as u32])
    }
    fn pack(&mut self, p: &mut Pack, all: &[Id]) -> Id {
        if let Some(id) = p.made.get(all) {
            return *id;
        }
        let ty = self.vector_of(self.types[&all[0]], all.len());
        let id = self.packed(p, all, ty);
        p.made.insert(all.to_vec(), id);
        id
    }
    fn packed(&mut self, p: &mut Pack, all: &[Id], ty: Id) -> Id {
        if all.iter().all(|x| self.is_constant(*x)) {
            let mut w = vec![ty];
            w.extend(all);
            return self.global(op::CONSTANT_COMPOSITE, &w);
        }
        if let Some(id) = self.whole(p, all, ty) {
            return id;
        }
        let mut w = vec![ty, self.id()];
        let mut from = 0;
        while from < all.len() {
            let mut found = None;
            for to in (from + 2..=all.len()).rev() {
                let run = &all[from..to];
                if run.len() == all.len() || run.iter().any(|x| self.is_constant(*x)) {
                    continue;
                }
                let ty = self.vector_of(self.types[&run[0]], run.len());
                found = self.whole(p, run, ty).map(|id| (id, run.len()));
                if found.is_some() {
                    break;
                }
            }
            let (id, n) = found.unwrap_or((all[from], 1));
            w.push(id);
            from += n;
        }
        p.push(op::COMPOSITE_CONSTRUCT, w)
    }
    fn whole(&mut self, p: &mut Pack, all: &[Id], ty: Id) -> Option<Id> {
        if let Some(found) = all.iter().map(|x| p.lanes.get(x).copied()).collect::<Option<Vec<_>>>()
            && found.iter().all(|f| f.0 == found[0].0)
        {
            let from = found[0].0;
            if self.types[&from] == ty && found.iter().enumerate().all(|(k, f)| f.1 == k as u32) {
                return Some(from);
            }
            let mut w = vec![ty, self.id(), from, from];
            w.extend(found.iter().map(|f| f.1));
            return Some(p.push(op::VECTOR_SHUFFLE, w));
        }
        self.read(p, all, ty).or_else(|| self.lanewise(p, all, ty))
    }
    fn free<'a>(&self, p: &Pack<'a>, all: &[Id]) -> Option<Vec<&'a Ins>> {
        let found: Vec<(usize, &Ins)> = all.iter().filter(|x| !p.barred.contains(*x)).filter_map(|x| p.here.get(x)).map(|j| (*j, &p.code[*j])).collect();
        let first = found.first()?.1;
        let is_one_kind = found.iter().all(|(_, i)| i.op == first.op && i.w.len() == first.w.len());
        let differ = found.iter().enumerate().all(|(k, a)| found[..k].iter().all(|b| b.0 != a.0));
        (found.len() == all.len() && is_one_kind && differ).then(|| found.into_iter().map(|f| f.1).collect())
    }
    fn read(&mut self, p: &mut Pack, all: &[Id], ty: Id) -> Option<Id> {
        let found = self.free(p, all).filter(|f| f[0].op == op::LOAD && f[0].w.len() == 3)?;
        let chains: Vec<&Ins> = found.iter().map(|i| p.here.get(&i.w[2]).map(|j| &p.code[*j]).filter(|c| c.op == op::ACCESS_CHAIN)).collect::<Option<_>>()?;
        let n = chains[0].w.len();
        let before = &chains[0].w[2..n - 1];
        let is_row = chains.iter().enumerate().all(|(k, c)| c.w.len() == n && c.w[2..n - 1] == *before && self.number(c.w[n - 1]) == Some(k as u32));
        let first = p.here[&all.iter().copied().min_by_key(|x| p.here[x])?];
        let is_calm = p.code[first..p.at].iter().all(|i| !matches!(i.op, op::STORE | op::CONTROL_BARRIER | op::ATOMIC_LOAD..=op::ATOMIC_XOR));
        if !is_row || !is_calm || n < 4 {
            return None;
        }
        let class = self.known(chains[0].w[0])?.w[1];
        let mut reached = self.known(self.known(self.types[&chains[0].w[2]])?.w[2])?.clone();
        for index in &chains[0].w[3..n - 1] {
            let next = match reached.op {
                op::TYPE_STRUCT => reached.w[1 + self.number(*index)? as usize],
                op::TYPE_ARRAY | op::TYPE_RUNTIME_ARRAY => reached.w[1],
                _ => return None,
            };
            reached = self.known(next)?.clone();
        }
        if reached.op != op::TYPE_VECTOR || reached.w[0] != ty {
            return None;
        }
        let to = self.global(op::TYPE_POINTER, &[class, ty]);
        let mut w = vec![to, self.id()];
        w.extend(before);
        let at = p.push(op::ACCESS_CHAIN, w);
        let w = vec![ty, self.id(), at];
        p.taken.extend(all);
        Some(p.push(op::LOAD, w))
    }
    fn lanewise(&mut self, p: &mut Pack, all: &[Id], ty: Id) -> Option<Id> {
        let found = self.free(p, all).filter(|f| goes_by_lanes(f[0].op))?;
        let first = found[0];
        let from = if first.op == op::EXT_INST { 4 } else { 2 };
        if found.iter().any(|i| i.w[2..from] != first.w[2..from]) {
            return None;
        }
        let marked = all.iter().filter(|x| self.marks.contains(x)).count();
        if marked != 0 && marked != all.len() {
            return None;
        }
        let kind = |p: &Pack, x: Id| p.here.get(&x).map_or(0, |j| p.code[*j].op);
        let mut sides: Vec<Vec<Id>> = (from..first.w.len()).map(|k| found.iter().map(|i| i.w[k]).collect()).collect();
        if may_swap(first.op) {
            let (a, b) = (kind(p, sides[0][0]), kind(p, sides[1][0]));
            for lane in 1..all.len() {
                let (x, y) = (sides[0][lane], sides[1][lane]);
                let fits = |x: Id, y: Id, s: &Self| {
                    let one = |x: Id, first: Id, k: u16| if x == first { 3 } else { (kind(p, x) == k && s.is_constant(x) == s.is_constant(first)) as u32 };
                    one(x, sides[0][0], a) + one(y, sides[1][0], b)
                };
                if fits(y, x, self) > fits(x, y, self) {
                    sides[0][lane] = y;
                    sides[1][lane] = x;
                }
            }
        }
        if sides.iter().flatten().any(|x| !self.is_single(*x)) {
            return None;
        }
        p.taken.extend(all);
        let is_even = |side: &[Id]| side.iter().all(|x| *x == side[0]);
        let id = if first.op == op::F_MUL && !(is_even(&sides[0]) && is_even(&sides[1])) && sides.iter().any(|s| is_even(s)) {
            let even = is_even(&sides[1]) as usize;
            let v = self.pack(p, &sides[1 - even]);
            let w = vec![ty, self.id(), v, sides[even][0]];
            p.push(op::VECTOR_TIMES_SCALAR, w)
        } else {
            let mut w = vec![ty, 0];
            w.extend(&first.w[2..from]);
            for side in &sides {
                w.push(self.pack(p, side));
            }
            w[1] = self.id();
            p.push(first.op, w)
        };
        if marked != 0 {
            p.decorated.push(id);
        }
        Some(id)
    }

    fn sweep(&mut self, head: &mut Vec<Ins>) {
        let mut same: FxHashMap<Id, Id> = FxHashMap::default();
        for b in &mut self.blocks {
            b.code.retain(|i| {
                if i.op == op::COPY {
                    same.insert(i.w[1], i.w[2]);
                }
                i.op != op::COPY
            });
        }
        self.renamed(&same);
        let mut wanted: FxHashSet<Id> = FxHashSet::default();
        let mut work: Vec<Id> = vec![];
        let mut made: FxHashMap<Id, Vec<Id>> = FxHashMap::default();
        for i in self.blocks.iter().flat_map(|b| &b.code) {
            let all = i.w.iter().enumerate().filter(|(k, _)| names(i.op, *k)).map(|x| *x.1);
            if is_pure(i.op) || i.op == op::VARIABLE {
                made.insert(i.w[1], all.collect());
            } else {
                work.extend(all);
            }
        }
        for i in &self.beside {
            work.extend(i.w.iter().enumerate().filter(|(k, _)| names(i.op, *k)).map(|x| *x.1));
        }
        for i in &self.globals {
            made.insert(i.w[is_a_value(i.op) as usize], i.w.iter().enumerate().filter(|(k, _)| names(i.op, *k)).map(|x| *x.1).collect());
        }
        for i in head.iter() {
            match i.op {
                op::ENTRY_POINT => work.extend(&i.w[1..]),
                op::EXECUTION_MODE | op::DECORATE | op::MEMBER_DECORATE => {}
                _ => work.extend(&i.w),
            }
        }
        while let Some(x) = work.pop() {
            if wanted.insert(x)
                && let Some(more) = made.get(&x)
            {
                work.extend(more);
            }
        }
        for b in &mut self.blocks {
            b.code.retain(|i| !(is_pure(i.op) || i.op == op::VARIABLE) || wanted.contains(&i.w[1]));
        }
        self.globals.retain(|i| i.op == op::TYPE_FUNCTION || i.op == op::TYPE_VOID || wanted.contains(&i.w[is_a_value(i.op) as usize]));
        let is_there: FxHashSet<Id> = self.globals.iter().map(|i| i.w[is_a_value(i.op) as usize]).chain(self.blocks.iter().flat_map(|b| &b.code).filter_map(|i| i.result())).collect();
        let marks: FxHashSet<Id> = head.iter().filter(|i| i.op == op::DECORATE && i.w[1] == MARK_NO_CONTRACTION).map(|i| i.w[0]).collect();
        let mut new: Vec<Id> = self.marks.difference(&marks).copied().collect();
        new.sort();
        head.extend(new.into_iter().map(|x| Ins { op: op::DECORATE, w: vec![x, MARK_NO_CONTRACTION] }));
        let has_lib = self.blocks.iter().flat_map(|b| &b.code).any(|i| i.op == op::EXT_INST);
        head.retain(|i| match i.op {
            op::DECORATE | op::MEMBER_DECORATE => is_there.contains(&i.w[0]),
            op::EXT_INST_IMPORT => has_lib,
            _ => true,
        });
    }
}

fn is_a_value(op: u16) -> bool {
    matches!(op, op::CONSTANT | op::CONSTANT_TRUE | op::CONSTANT_FALSE | op::CONSTANT_COMPOSITE | op::VARIABLE | op::UNDEF)
}

struct Pack<'a> {
    code: &'a [Ins],
    at: usize,
    here: &'a FxHashMap<Id, usize>,
    lanes: &'a FxHashMap<Id, (Id, u32)>,
    barred: &'a FxHashSet<Id>,
    out: Vec<Ins>,
    taken: Vec<Id>,
    made: FxHashMap<Vec<Id>, Id>,
    decorated: Vec<Id>,
}
impl Pack<'_> {
    fn push(&mut self, op: u16, w: Vec<u32>) -> Id {
        let id = w[1];
        self.out.push(Ins { op, w });
        id
    }
}
