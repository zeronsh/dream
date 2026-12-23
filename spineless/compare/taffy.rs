use std::time::Instant;
use taffy::prelude::*;

const BIG: f32 = 1000.0;
fn base() -> Style {
    Style { display: Display::Flex, flex_shrink: 0.0, flex_grow: 0.0, align_items: AlignItems::FLEX_START, align_content: AlignContent::FLEX_START, ..Style::DEFAULT }
}
fn root(w: f32, h: f32) -> Style { Style { flex_direction: FlexDirection::Column, size: Size { width: length(w), height: length(h) }, ..base() } }
fn row() -> Style { Style { flex_direction: FlexDirection::Row, gap: length(1.0), ..base() } }
fn column() -> Style { Style { flex_direction: FlexDirection::Column, gap: length(1.0), ..base() } }
fn block(w: f32, h: f32) -> Style { Style { size: Size { width: length(w), height: length(h) }, ..base() } }
fn full() -> Style { Style { flex_direction: FlexDirection::Row, align_self: Some(AlignSelf::STRETCH), ..base() } }
fn label() -> Style { Style { flex_grow: 1.0, size: Size { width: auto(), height: length(20.0) }, ..base() } }

struct Tree { t: TaffyTree<()>, root: NodeId, list: NodeId, leaf: NodeId, all: Vec<NodeId>, w: f32 }

fn build(shape: &str, n: usize) -> Tree {
    let mut t: TaffyTree<()> = TaffyTree::with_capacity(n + 2);
    t.disable_rounding();
    let r = t.new_leaf(root(BIG, BIG)).unwrap();
    let mut all = vec![];
    let (list, leaf);
    match shape {
        "wide" => {
            let l = t.new_leaf(row()).unwrap();
            t.add_child(r, l).unwrap();
            for _ in 0..n { let k = t.new_leaf(block(16.0, 10.0)).unwrap(); t.add_child(l, k).unwrap(); all.push(k) }
            list = l;
            leaf = all[n / 2];
        }
        "deep" => {
            let mut at = t.new_leaf(row()).unwrap();
            t.add_child(r, at).unwrap();
            for _ in 1..n { let k = t.new_leaf(row()).unwrap(); t.add_child(at, k).unwrap(); at = k }
            let k = t.new_leaf(block(10.0, 10.0)).unwrap();
            t.add_child(at, k).unwrap();
            all.push(k);
            list = at;
            leaf = k;
        }
        "bushy" => {
            let top = t.new_leaf(row()).unwrap();
            t.add_child(r, top).unwrap();
            let mut q = vec![top];
            let mut k = 0;
            while q.len() < n {
                for _ in 0..8 { let s = t.new_leaf(if k % 2 == 0 { column() } else { row() }).unwrap(); t.add_child(q[k], s).unwrap(); q.push(s) }
                k += 1;
            }
            for i in k..q.len() { t.set_style(q[i], block(10.0, 10.0)).unwrap(); all.push(q[i]) }
            leaf = *q.last().unwrap();
            list = t.parent(leaf).unwrap();
        }
        _ => {
            for _ in 0..(n / 10).max(1) {
                let l = t.new_leaf(full()).unwrap();
                t.add_child(r, l).unwrap();
                for i in 0..9 { let k = t.new_leaf(if i == 1 { label() } else { block(16.0, 10.0) }).unwrap(); t.add_child(l, k).unwrap(); if i != 1 { all.push(k) } }
            }
            list = r;
            leaf = all[all.len() / 2];
        }
    }
    Tree { t, root: r, list, leaf, all, w: BIG }
}
impl Tree {
    fn lay(&mut self) { self.t.compute_layout(self.root, Size { width: length(self.w), height: length(BIG) }).unwrap() }
}
fn rss() -> usize { std::fs::read_to_string("/proc/self/statm").unwrap().split(' ').nth(1).unwrap().parse::<usize>().unwrap() * 4096 }

fn work() {
    let a: Vec<String> = std::env::args().collect();
    let (op, shape, n, times) = (a[1].as_str(), a[2].as_str(), a[3].parse::<usize>().unwrap(), a[4].parse::<usize>().unwrap());
    if op == "build" || op == "first" || op == "memory" {
        let mut spent = 0;
        for _ in 0..times {
            let had = rss();
            let from = Instant::now();
            let mut t = build(shape, n);
            let built = Instant::now();
            t.lay();
            spent += if op == "first" { built.elapsed().as_nanos() } else { from.elapsed().as_nanos() };
            if op == "memory" { println!("{} 0", (rss() - had) as f64 / n as f64); return }
            std::hint::black_box(&t);
        }
        println!("{} 0", if times == 0 { 0.0 } else { spent as f64 / times as f64 });
        return;
    }
    let mut t = build(shape, n);
    t.lay();
    let from = Instant::now();
    for i in 0..times {
        let big = if i % 2 == 0 { 20.0 } else { 16.0 };
        match op {
            "style" => { let l = t.leaf; t.t.set_style(l, block(big, 10.0)).unwrap(); t.lay() }
            "same" => { let l = t.leaf; t.t.set_style(l, block(16.0, 10.0)).unwrap(); t.lay() }
            "nothing" => t.lay(),
            "some" => { for k in (0..t.all.len()).step_by(100) { let l = t.all[k]; t.t.set_style(l, block(big, 10.0)).unwrap() } t.lay() }
            "add" => {
                let s = t.t.new_leaf(block(16.0, 10.0)).unwrap();
                t.t.insert_child_at_index(t.list, 0, s).unwrap();
                t.lay();
                t.t.remove(s).unwrap();
                t.lay();
            }
            "resize" => { t.w = big * 40.0; let r = t.root; t.t.set_style(r, root(big * 40.0, big * 40.0)).unwrap(); t.lay() }
            _ => {}
        }
    }
    let spent = from.elapsed().as_nanos();
    let l = t.t.layout(t.leaf).unwrap();
    println!("{} {}", if times == 0 { 0.0 } else { spent as f64 / times as f64 }, l.size.width + l.location.x);
}
fn main() { std::thread::Builder::new().stack_size(12 << 30).spawn(work).unwrap().join().unwrap() }
