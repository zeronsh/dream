use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::hash::BuildHasher;
use std::io::{Read, Write};
use std::time::Instant;

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn roll(&mut self, sides: u64) -> u64 {
        (self.next() >> 33) % sides
    }
}

#[derive(Clone)]
#[allow(dead_code)]
struct Record { key: u32, place: u32, rest: [u64; 3] }

fn texts(what: &str, folder: &str, from: &mut Instant) -> u64 {
    let name = match what {
        "utf8" | "lower" => "mixed.txt",
        "read_ints" | "write_ints" => "ints.txt",
        "read_floats" | "write_floats" => "floats.txt",
        _ => "words.txt",
    };
    let bytes = std::fs::read(format!("{folder}/{name}")).unwrap();
    let text = std::str::from_utf8(&bytes).unwrap();
    *from = Instant::now();
    match what {
        "lines" => text.lines().map(|l| l.len() as u64 & 1).sum(),
        "count_words" => text.split_ascii_whitespace().map(|w| w.len() as u64 & 1).sum(),
        "find" => memchr::memmem::find_iter(&bytes, "quophakaneter").count() as u64,
        "utf8" => (0..10).map(|i| simdutf8::basic::from_utf8(&bytes[i..]).is_ok() as u64).sum(),
        "lower" => text.to_lowercase().len() as u64,
        "replace" => text.replace("ter", "x").len() as u64,
        "read_ints" => text.lines().fold(0, |s, l| s.wrapping_add(l.parse::<i64>().unwrap() as u64)),
        "read_floats" => text.lines().fold(0, |s, l| s ^ fast_float2::parse::<f64, _>(l).unwrap().to_bits()),
        "write_ints" => {
            let all: Vec<i64> = text.lines().map(|l| l.parse().unwrap()).collect();
            let (mut out, mut room) = (Vec::new(), itoa::Buffer::new());
            *from = Instant::now();
            for x in all {
                out.extend_from_slice(room.format(x).as_bytes());
                out.push(b'\n');
            }
            out.len() as u64
        }
        _ => {
            let all: Vec<f64> = text.lines().map(|l| l.parse().unwrap()).collect();
            let (mut out, mut room) = (Vec::new(), zmij::Buffer::new());
            *from = Instant::now();
            for x in all {
                out.extend_from_slice(room.format(x).as_bytes());
                out.push(b'\n');
            }
            (out.len() > 1_000_000) as u64
        }
    }
}

fn smaller(what: &str, size: usize) -> u64 {
    println!("{what}_size {:.3} kB", size as f64 / 1e3);
    1
}

fn codecs(what: &str, folder: &str, from: &mut Instant) -> u64 {
    let name = match what { "gunzip" => "words.gz", "unzstd" => "words.zst", _ => "words.txt" };
    let bytes = std::fs::read(format!("{folder}/{name}")).unwrap();
    *from = Instant::now();
    match what {
        "gunzip" => {
            let mut out = Vec::new();
            flate2::read::GzDecoder::new(&bytes[..]).read_to_end(&mut out).unwrap();
            out.len() as u64
        }
        "unzstd" => zstd::decode_all(&bytes[..]).unwrap().len() as u64,
        "gzip" => {
            let mut z = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::new(6));
            z.write_all(&bytes).unwrap();
            smaller(what, z.finish().unwrap().len())
        }
        "zstd" => smaller(what, zstd::bulk::compress(&bytes, 3).unwrap().len()),
        "crc32" => (0..10).fold(0u64, |s, i| s.wrapping_mul(31).wrapping_add(crc32fast::hash(&bytes[i..]) as u64)),
        "sha256" => Sha256::digest(&bytes)[0] as u64,
        "hash" => {
            let seed = foldhash::fast::FixedState::with_seed(1);
            ((0..10).fold(0, |s, i| s ^ seed.hash_one(&bytes[i..])) != 1) as u64
        }
        "to_base64" => base64_simd::STANDARD.encode_to_string(&bytes).len() as u64,
        _ => {
            let coded = base64_simd::STANDARD.encode_to_string(&bytes);
            *from = Instant::now();
            base64_simd::STANDARD.decode_to_vec(&coded).unwrap().len() as u64
        }
    }
}

fn sorts(what: &str, folder: &str, from: &mut Instant) -> u64 {
    let (n, mut dice) = (1_000_000usize, Dice(1));
    match what {
        "sort_strings" => {
            let text = std::fs::read_to_string(format!("{folder}/words.txt")).unwrap();
            let mut all: Vec<&str> = text.split_ascii_whitespace().take(500_000).collect();
            *from = Instant::now();
            all.sort_unstable();
            all[250_000].len() as u64
        }
        "sort_records" => {
            let mut all: Vec<Record> = (0..n).map(|i| Record { key: dice.roll(100_000) as u32, place: i as u32, rest: [i as u64; 3] }).collect();
            *from = Instant::now();
            all.sort_by_key(|r| r.key);
            all[n / 2].place as u64
        }
        "sort_floats" => {
            let mut all: Vec<f64> = (0..n).map(|_| dice.next() as f64 / 1e9).collect();
            *from = Instant::now();
            all.sort_unstable_by(f64::total_cmp);
            all[n / 2] as u64
        }
        _ => {
            let mut all: Vec<u64> = (0..n)
                .map(|i| match what {
                    "sort_random" => dice.next(),
                    "sort_nearly" => if dice.roll(100) == 0 { dice.roll(n as u64) } else { i as u64 },
                    _ => dice.roll(20),
                })
                .collect();
            *from = Instant::now();
            all.sort_unstable();
            all[n / 2]
        }
    }
}

fn maps(what: &str, folder: &str, from: &mut Instant) -> u64 {
    let (n, mut dice, mut sum) = (1_000_000u64, Dice(1), 0u64);
    if what == "map_words" {
        let text = std::fs::read_to_string(format!("{folder}/words.txt")).unwrap();
        *from = Instant::now();
        let mut counts: hashbrown::HashMap<&str, u64> = hashbrown::HashMap::new();
        for word in text.split_ascii_whitespace() {
            *counts.entry(word).or_insert(0) += 1;
        }
        return counts.len() as u64;
    }
    let mut map: hashbrown::HashMap<u64, u64> = hashbrown::HashMap::new();
    if what == "map_churn" {
        let mut old = Dice(1);
        for i in 0..100_000 {
            map.insert(dice.next() >> 1, i);
        }
        *from = Instant::now();
        for i in 0..3_000_000 {
            sum = sum.wrapping_add(map.remove(&(old.next() >> 1)).unwrap_or(0));
            map.insert(dice.next() >> 1, i);
        }
        return sum.wrapping_add(map.len() as u64);
    }
    for i in 0..n {
        map.insert(dice.next() >> 1, i);
    }
    if what == "map_insert" {
        return map.len() as u64;
    }
    *from = Instant::now();
    if what == "map_iterate" {
        for _ in 0..10 {
            sum = map.iter().fold(sum, |s, (k, v)| s.wrapping_add(k ^ v));
        }
        return sum;
    }
    if what == "map_shuffled" {
        dice.0 = 1;
        let keys: Vec<u64> = (0..n).map(|_| dice.next() >> 1).collect();
        let asked: Vec<u64> = (0..n).map(|i| keys[(i * 611_953 % n) as usize]).collect();
        *from = Instant::now();
        for _ in 0..2 {
            sum = asked.iter().filter_map(|k| map.get(k)).fold(sum, |s, v| s.wrapping_add(*v));
        }
        return sum;
    }
    for _ in 0..2 {
        dice.0 = if what == "map_hit" { 1 } else { 2 };
        for _ in 0..n {
            if let Some(v) = map.get(&(dice.next() >> 1)) {
                sum = sum.wrapping_add(*v);
            }
        }
    }
    sum
}

fn trees(what: &str, from: &mut Instant) -> u64 {
    let (n, mut dice, mut sum) = (500_000u64, Dice(1), 0u64);
    let mut tree = BTreeMap::new();
    for i in 0..n {
        tree.insert(dice.next() >> 1, i);
    }
    if what == "tree_insert" {
        return tree.len() as u64;
    }
    *from = Instant::now();
    if what == "tree_range" {
        for _ in 0..50_000 {
            sum = tree.range(dice.next() >> 1..).take(50).fold(sum, |s, (k, v)| s.wrapping_add(k ^ v));
        }
        return sum;
    }
    dice.0 = 1;
    for _ in 0..n {
        sum = sum.wrapping_add(tree.get(&(dice.next() >> 1)).copied().unwrap_or(0));
    }
    sum
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (what, folder) = (args[1].as_str(), args[2].as_str());
    let mut from = Instant::now();
    let sum = match what {
        "gunzip" | "unzstd" | "gzip" | "zstd" | "crc32" | "sha256" | "hash" | "to_base64" | "from_base64" => codecs(what, folder, &mut from),
        _ if what.starts_with("sort") => sorts(what, folder, &mut from),
        _ if what.starts_with("map") => maps(what, folder, &mut from),
        _ if what.starts_with("tree") => trees(what, &mut from),
        _ => texts(what, folder, &mut from),
    };
    println!("{what} {:.3} ms", from.elapsed().as_nanos() as f64 / 1e6);
    eprintln!("{sum}");
}
