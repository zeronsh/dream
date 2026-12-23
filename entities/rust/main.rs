use hecs::*;
use std::time::Instant;
#[derive(Clone, Copy)] struct Position { x: f32, y: f32, z: f32 }
#[derive(Clone, Copy)] struct Velocity { x: f32, y: f32, z: f32 }
struct Mark<const N: usize> { #[allow(dead_code)] n: u32 }
fn timed(name: &str, times: usize, mut body: impl FnMut(usize)) {
    let mut best = 1e18f64;
    for _ in 0..7 { let t = Instant::now(); for i in 0..times { body(i) } best = best.min(t.elapsed().as_nanos() as f64 / times as f64); }
    println!("{name}: {:.2} us", best / 1000.0);
}
fn main() {
    let one = |i: usize| (Position { x: i as f32, y: 0.0, z: 0.0 }, Velocity { x: 1.0, y: 0.0, z: 0.0 });
    timed("spawn 10000", 50, |_| { let mut w = World::new(); for i in 0..10000 { w.spawn(one(i)); } });
    let mut w = World::new();
    let mut all = vec![];
    for i in 0..100000 { all.push(w.spawn(one(i))); }
    timed("iterate 100000", 100, |_| { for (_, (p, v)) in w.query_mut::<(&mut Position, &Velocity)>() { p.x += v.x; p.y += v.y; p.z += v.z; } });
    let mut sum = 0f32;
    timed("get 100000", 20, |_| { for e in &all { if let Ok(p) = w.get::<&Position>(*e) { sum += p.x } } });
    timed("insert and remove 10000", 10, |_| {
        for e in &all[..10000] { let _ = w.insert(*e, (Mark::<1> { n: 1 },)); }
        for e in &all[..10000] { let _ = w.remove::<(Mark<1>,)>(*e); }
    });
    timed("despawn and spawn 10000", 10, |_| { for i in 0..10000 { let _ = w.despawn(all[i]); all[i] = w.spawn(one(0)); } });
    println!("{sum}");
}
