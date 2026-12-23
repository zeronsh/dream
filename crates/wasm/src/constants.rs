use crate::code::{Num, Op, Var};
use crate::op::*;
use crate::structure::Finished;
use std::ops::Range;

const NO_LANE: u8 = 0x80;

pub fn hoist(out: &mut Finished, vectors: &mut Vec<[u8; 16]>, params: usize, locals: &mut Vec<Num>) {
    let loops = outermost_loops(&out.ops);
    if loops.is_empty() {
        return;
    }
    let mut hoister = Hoister { vectors, params, locals, second: None, held: vec![] };
    let before = std::mem::take(out);
    let mut from = 0;
    for l in loops {
        out.extend(&before, from..l.start);
        let mut body = Finished::default();
        let mut wanted = vec![];
        for k in l.clone() {
            hoister.copy(&before, k, &mut body, &mut wanted);
        }
        for (n, bytes) in wanted.into_iter().enumerate() {
            hoister.vectors.push(bytes);
            out.push(Op::V128(hoister.vectors.len() as u32 - 1), before.spans[l.start]);
            out.push(Op::Set(hoister.held[n]), before.spans[l.start]);
        }
        out.extend(&body, 0..body.ops.len());
        from = l.end;
    }
    out.extend(&before, from..before.ops.len());
}

fn outermost_loops(ops: &[Op]) -> Vec<Range<usize>> {
    let (mut found, mut open, mut start) = (vec![], 0, None);
    for (k, op) in ops.iter().enumerate() {
        match op {
            Op::Loop(_) if start.is_none() => {
                start = Some(k);
                open = 1;
            }
            Op::Block(_) | Op::Loop(_) | Op::If => open += 1,
            Op::End => {
                open -= 1;
                if open == 0 && let Some(start) = start.take() {
                    found.push(start..k + 1);
                }
            }
            _ => {}
        }
    }
    found
}

struct Hoister<'a> {
    vectors: &'a mut Vec<[u8; 16]>,
    params: usize,
    locals: &'a mut Vec<Num>,
    second: Option<Var>,
    held: Vec<Var>,
}

impl Hoister<'_> {
    fn local(&mut self) -> Var {
        self.locals.push(Num::V128);
        Var((self.params + self.locals.len()) as u32 - 1)
    }
    fn holder(&mut self, bytes: [u8; 16], wanted: &mut Vec<[u8; 16]>) -> Op {
        let n = wanted.iter().position(|w| *w == bytes).unwrap_or(wanted.len());
        if n == wanted.len() {
            wanted.push(bytes);
        }
        if n == self.held.len() {
            let v = self.local();
            self.held.push(v);
        }
        Op::Get(self.held[n])
    }
    fn copy(&mut self, from: &Finished, k: usize, to: &mut Finished, wanted: &mut Vec<[u8; 16]>) {
        let (op, span) = (from.ops[k], from.spans[k]);
        match op {
            Op::V128(n) if !matches!(self.vectors[n as usize], [0 | 0xff, ..] if same(&self.vectors[n as usize])) => {
                let op = self.holder(self.vectors[n as usize], wanted);
                to.push(op, span);
            }
            Op::Shuffle(n) if !is_one_instruction(&self.vectors[n as usize]) => {
                let lanes = self.vectors[n as usize];
                if let [.., Op::Get(x) | Op::Tee(x), Op::Get(y)] = to.ops[..]
                    && x == y
                {
                    to.remove(to.ops.len() - 1);
                    let mask = self.holder(lanes.map(|l| l % 16), wanted);
                    to.push(mask, span);
                    to.push(Op::Plain(i8x16_swizzle), span);
                    return;
                }
                let second = self.second.unwrap_or_else(|| self.local());
                self.second = Some(second);
                let of = |source: u8| lanes.map(|l| if l / 16 == source { l % 16 } else { NO_LANE });
                let masks = [self.holder(of(0), wanted), self.holder(of(1), wanted)];
                for op in [Op::Set(second), masks[0], Op::Plain(i8x16_swizzle), Op::Get(second), masks[1], Op::Plain(i8x16_swizzle), Op::Plain(v128_or)] {
                    to.push(op, span);
                }
            }
            _ => to.push(op, span),
        }
    }
}

fn same(bytes: &[u8; 16]) -> bool {
    bytes.iter().all(|b| *b == bytes[0])
}

fn is_one_instruction(lanes: &[u8; 16]) -> bool {
    let halves_in_place = (0..16).all(|i| lanes[i] % 2 == i as u8 % 2 && lanes[i] / 2 == lanes[i & !1] / 2 && lanes[i] / 8 == i as u8 / 8);
    let words = (0..16).all(|i| lanes[i] % 4 == i as u8 % 4 && lanes[i] / 4 == lanes[i & !3] / 4);
    let concatenation = (1..16).all(|i| lanes[i] == (lanes[0] + i as u8) % 32 || lanes.iter().all(|l| *l < 16) && lanes[i] == (lanes[0] + i as u8) % 16);
    let interleaved = |n: usize| (0..16).all(|i| lanes[i] % 16 == lanes[0] % 16 + (i / (2 * n) * n + i % n) as u8 && lanes[i] / 16 == lanes[i % (2 * n)] / 16) && lanes[0] % 8 == 0;
    words || halves_in_place || concatenation || interleaved(1) || interleaved(2) || same(lanes) || (2..16).all(|i| lanes[i] == lanes[i % 2]) && lanes[0] % 2 == 0 && lanes[1] == lanes[0] + 1
}
