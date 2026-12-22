use dream_base::par::par_for;
use dream_base::{Hash128, StableHasher};
use dream_store::Store;
use std::path::Path;
use std::time::Instant;

const RECORDS: u64 = 50_000;
const PAYLOAD: usize = 600;

fn key(i: u64) -> Hash128 {
    let mut h = StableHasher::default();
    h.u64(i);
    h.finish()
}

fn timed<T>(what: &str, run: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = run();
    println!("{what:<34} {:>8.3} ms", start.elapsed().as_secs_f64() * 1e3);
    result
}

fn main() {
    let path = std::env::args().nth(1).expect("a path for the store");
    let path = Path::new(&path);
    let _ = std::fs::remove_file(path);
    let open = || Store::open(path, Hash128(1, 1));
    let store = open();
    timed("put every record", || par_for(RECORDS as usize, 64, |i| store.put(key(i as u64), &[i as u8; PAYLOAD])));
    timed("first commit", || store.commit().unwrap());
    for round in 0..4 {
        let store = timed("open", open);
        timed("get every record", || par_for(RECORDS as usize, 64, |i| assert_eq!(store.get(key(i as u64)).map(|p| p[0]), Some(i as u8))));
        store.put(key(RECORDS + round), &[1; PAYLOAD]);
        timed("commit one record", || store.commit().unwrap());
    }
}
