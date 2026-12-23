use std::fs::{self, File};
use std::io::{BufWriter, Read, Result, Write};
use std::path::Path;
use std::time::Instant;

const FOLDERS: usize = 80;
const FILES: usize = 100;
const SIZE: usize = 2000;
const LARGE: usize = 256 << 20;

fn told(name: &str, from: Instant) {
    println!("{name} {} ms", from.elapsed().as_secs_f64() * 1e3);
}

fn walk(at: &Path) -> Result<u64> {
    let mut total = 0;
    for entry in fs::read_dir(at)? {
        let entry = entry?;
        total += if entry.file_type()?.is_dir() { walk(&entry.path())? } else { entry.metadata()?.len() };
    }
    Ok(total)
}

fn main() -> Result<()> {
    let at = format!("{}/rust", std::env::args().nth(2).unwrap());
    let _ = fs::remove_dir_all(&at);
    fs::create_dir_all(&at)?;
    let mut block: Vec<u8> = (0..65536).map(|i| (i % 251) as u8).collect();
    let mut sum = 0u64;
    let from = Instant::now();
    for d in 0..FOLDERS {
        fs::create_dir(format!("{at}/d{d}"))?;
        for f in 0..FILES {
            fs::write(format!("{at}/d{d}/f{f}"), &block[..SIZE])?;
        }
    }
    told("write_small", from);
    let from = Instant::now();
    for _ in 0..5 {
        sum += walk(Path::new(&at))?;
    }
    told("walk", from);
    let from = Instant::now();
    for _ in 0..5 {
        for d in 0..FOLDERS {
            for f in 0..FILES {
                let text = fs::read(format!("{at}/d{d}/f{f}"))?;
                sum += text.len() as u64 + text[f] as u64;
            }
        }
    }
    told("read_small", from);
    let from = Instant::now();
    fs::remove_dir_all(&at)?;
    told("remove_small", from);
    fs::create_dir_all(&at)?;
    let (large, copy, lines) = (format!("{at}/large"), format!("{at}/copy"), format!("{at}/lines"));
    let from = Instant::now();
    {
        let mut file = File::create(&large)?;
        for _ in 0..LARGE / block.len() {
            file.write_all(&block)?;
        }
    }
    told("write_large", from);
    let from = Instant::now();
    {
        let mut file = File::open(&large)?;
        loop {
            let n = file.read(&mut block)?;
            if n == 0 {
                break;
            }
            sum += n as u64 + block[0] as u64;
        }
    }
    told("read_large", from);
    let from = Instant::now();
    fs::copy(&large, &copy)?;
    told("copy_large", from);
    sum += fs::metadata(&copy)?.len();
    let from = Instant::now();
    {
        let mut out = BufWriter::with_capacity(65536, File::create(&lines)?);
        for i in 0..3000000u32 {
            writeln!(out, "line {i}")?;
        }
        out.flush()?;
    }
    told("write_lines", from);
    sum += fs::metadata(&lines)?.len();
    fs::remove_dir_all(&at)?;
    eprintln!("{sum}");
    Ok(())
}
