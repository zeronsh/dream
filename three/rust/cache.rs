use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::thread;

struct Cache { parts: Vec<Mutex<HashMap<u64, Arc<str>>>> }
impl Cache {
    fn new() -> Cache { Cache { parts: (0..16).map(|_| Mutex::new(HashMap::new())).collect() } }
    fn get(&self, key: u64) -> Arc<str> {
        let mut part = self.parts[(key & 15) as usize].lock().unwrap();
        if let Some(t) = part.get(&key) { return t.clone(); }
        let made: Arc<str> = format!("value {key}").into();
        part.insert(key, made.clone());
        made
    }
}
fn main() {
    let c = Cache::new();
    let sum = Mutex::new(0usize);
    thread::scope(|t| {
        for w in 0..4u64 {
            let (c, sum) = (&c, &sum);
            t.spawn(move || {
                let mut n = 0;
                for i in 0..2_000_000u64 { n += c.get((i.wrapping_mul(7919) + w) % 50_000).len(); }
                *sum.lock().unwrap() += n;
            });
        }
    });
    println!("{}", sum.lock().unwrap());
}
