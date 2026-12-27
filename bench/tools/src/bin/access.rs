use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};

#[derive(Default, Clone)]
struct Page {
    count: u64,
    failed: u64,
    bytes: u64,
    millis: u64,
    slowest: u32,
}

impl Page {
    fn add(&mut self, r: &Request) {
        self.count += 1;
        if r.status >= 400 {
            self.failed += 1;
        }
        self.bytes += r.bytes;
        self.millis += r.millis as u64;
        self.slowest = self.slowest.max(r.millis);
    }
}

struct Request<'a> {
    path: &'a str,
    status: u32,
    bytes: u64,
    millis: u32,
}

fn read(line: &str) -> Option<Request<'_>> {
    let (_, rest) = line.split_once("] \"")?;
    let (what, rest) = rest.split_once("\" ")?;
    let path = what.split(' ').nth(1)?;
    let (status, rest) = rest.split_once(' ')?;
    let (bytes, rest) = rest.split_once(' ')?;
    let (_, seconds) = rest.rsplit_once(' ')?;
    let (whole, part) = seconds.split_once('.')?;
    Some(Request { path, status: status.parse().ok()?, bytes: bytes.parse().ok()?, millis: whole.parse::<u32>().ok()? * 1000 + part.parse::<u32>().ok()? })
}

fn main() -> std::io::Result<()> {
    let path = std::env::args().nth(1).expect("usage: access FILE");
    let mut pages: HashMap<String, Page> = HashMap::new();
    let (mut seen, mut broken) = (0, 0);
    let mut log = BufReader::new(File::open(path)?);
    let mut line = String::new();
    while log.read_line(&mut line)? > 0 {
        match read(line.trim_end_matches('\n')) {
            Some(r) => {
                seen += 1;
                match pages.get_mut(r.path) {
                    Some(page) => page.add(&r),
                    None => pages.entry(r.path.to_string()).or_default().add(&r),
                }
            }
            None => broken += 1,
        }
        line.clear();
    }
    let mut order: Vec<_> = pages.iter().collect();
    order.sort_by(|a, b| b.1.bytes.cmp(&a.1.bytes).then(a.0.cmp(b.0)));
    println!("{seen} requests, {broken} broken lines, {} paths", order.len());
    for (path, p) in order.iter().take(20) {
        println!("{:>7} {:>6} {:>12} {:>8.1} {:>5} {path}", p.count, p.failed, p.bytes, p.millis as f64 / p.count as f64, p.slowest);
    }
    Ok(())
}
