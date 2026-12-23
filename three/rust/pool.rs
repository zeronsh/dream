use std::ops::{Deref, DerefMut};
use std::sync::{Condvar, Mutex};
use std::thread;

struct Conn { #[allow(dead_code)] id: u32, uses: u32 }
fn open(id: u32) -> Conn { Conn { id, uses: 0 } }
struct Pool { free: Mutex<Vec<Conn>>, back: Condvar }
struct Lent<'a> { pool: &'a Pool, conn: Option<Conn> }
impl Pool {
    fn new(n: u32) -> Pool { Pool { free: Mutex::new((0..n).map(open).collect()), back: Condvar::new() } }
    fn get(&self) -> Lent<'_> {
        let mut free = self.free.lock().unwrap();
        while free.is_empty() { free = self.back.wait(free).unwrap(); }
        Lent { pool: self, conn: free.pop() }
    }
    fn close(self) -> u32 { self.free.into_inner().unwrap().into_iter().map(|c| c.uses).sum() }
}
impl Deref for Lent<'_> { type Target = Conn; fn deref(&self) -> &Conn { self.conn.as_ref().unwrap() } }
impl DerefMut for Lent<'_> { fn deref_mut(&mut self) -> &mut Conn { self.conn.as_mut().unwrap() } }
impl Drop for Lent<'_> {
    fn drop(&mut self) {
        self.pool.free.lock().unwrap().push(self.conn.take().unwrap());
        self.pool.back.notify_one();
    }
}
fn main() {
    let pool = Pool::new(3);
    let sum = Mutex::new(0u64);
    thread::scope(|t| {
        for _ in 0..8 {
            t.spawn(|| for _ in 0..200_000 {
                let n = { let mut c = pool.get(); c.uses += 1; c.uses };
                *sum.lock().unwrap() += n as u64;
            });
        }
    });
    println!("{} {}", *sum.lock().unwrap() > 0, pool.close());
}
