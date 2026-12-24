use std::fs::{self, File};
use std::hint::black_box;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::time::{Instant, SystemTime};

const LINE: &str = "a line of text of forty bytes, no more.";

fn walk(folder: &Path, found: &mut Vec<std::path::PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() { walk(&entry.path(), found)? } else { found.push(entry.path()) }
    }
    Ok(())
}

fn files(what: &str, reps: usize, folder: &str) -> io::Result<u64> {
    let place = |name: &str| format!("{folder}/{name}");
    let (small, large, made, other) = (place("small"), place("large"), place("made.rust"), place("other.rust"));
    let mut sum = 0;
    match what {
        "open_close" => for _ in 0..reps { drop(File::open(&small)?) },
        "stat" => for _ in 0..reps { sum += fs::metadata(&small)?.len() },
        "stat_missing" => for _ in 0..reps { sum += Path::new("/no/such/file").exists() as u64 },
        "stat_open" => {
            let file = File::open(&small)?;
            for _ in 0..reps { sum += file.metadata()?.len() }
        }
        "read_at_64" => {
            let file = File::open(&large)?;
            let mut bytes = [0; 64];
            for i in 0..reps { sum += file.read_at(&mut bytes, (i % 1000 * 64) as u64)? as u64 }
        }
        "read_blocks" => for _ in 0..reps {
            let mut file = File::open(&large)?;
            let mut bytes = vec![0; 65536];
            loop {
                let n = file.read(&mut bytes)?;
                if n == 0 { break }
                sum += n as u64;
            }
        },
        "load_small" => for _ in 0..reps { sum += fs::read(&small)?.len() as u64 },
        "load_large" => for _ in 0..reps { sum += fs::read(&large)?.len() as u64 },
        "cat" => for _ in 0..reps {
            let mut out = std::io::stdout();
            out.write_all(&fs::read(&small)?)?;
            out.flush()?;
        },
        "save_small" => for _ in 0..reps { fs::write(&made, "twenty bytes of text")? },
        "save_large" => {
            let bytes = fs::read(&large)?;
            for _ in 0..reps { fs::write(&made, &bytes)? }
        }
        "copy_small" => for _ in 0..reps { fs::copy(&small, &made)?; },
        "copy_large" => for _ in 0..reps { fs::copy(&large, &made)?; },
        "map_large" => {}
        "create_remove" => for _ in 0..reps {
            drop(File::create(&made)?);
            fs::remove_file(&made)?;
        },
        "rename" => {
            fs::write(&made, "x")?;
            for _ in 0..reps {
                fs::rename(&made, &other)?;
                fs::rename(&other, &made)?;
            }
        }
        "folder" => for _ in 0..reps {
            fs::create_dir(place("folder.rust"))?;
            fs::remove_dir(place("folder.rust"))?;
        },
        "list" => for _ in 0..reps {
            let mut all = fs::read_dir(place("many"))?.map(|e| Ok(e?.file_name())).collect::<io::Result<Vec<_>>>()?;
            all.sort();
            sum += all.len() as u64;
        },
        "walk" => for _ in 0..reps {
            let mut found = vec![];
            walk(Path::new(&place("tree")), &mut found)?;
            found.sort();
            sum += found.len() as u64;
        },
        "read_lines" => for _ in 0..reps {
            let mut from = BufReader::with_capacity(65536, File::open(place("lines"))?);
            let mut line = String::new();
            while from.read_line(&mut line)? > 0 {
                sum += line.len() as u64 - 1;
                line.clear();
            }
        },
        "write_lines" => for _ in 0..reps {
            let mut out = BufWriter::with_capacity(65536, File::create(&made)?);
            for _ in 0..100000 { out.write_all(b"a line of text of forty bytes, no more.\n")? }
            out.flush()?;
        },
        _ => panic!("no operation {what}"),
    }
    Ok(sum)
}

fn network(what: &str, reps: usize) -> io::Result<u64> {
    let mut sum = 0;
    if what == "udp_echo" {
        let (near, far) = (UdpSocket::bind("127.0.0.1:0")?, UdpSocket::bind("127.0.0.1:0")?);
        let to = far.local_addr()?;
        let mut bytes = [7; 64];
        for _ in 0..reps {
            near.send_to(&bytes, to)?;
            let (_, from) = far.recv_from(&mut bytes)?;
            far.send_to(&bytes, from)?;
            sum += near.recv_from(&mut bytes)?.0 as u64;
        }
        return Ok(sum);
    }
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let at = listener.local_addr()?;
    if what == "tcp_accept" {
        for _ in 0..reps {
            let near = TcpStream::connect(at)?;
            near.set_nodelay(true)?;
            drop(listener.accept()?);
        }
        return Ok(0);
    }
    let mut near = TcpStream::connect(at)?;
    let (mut far, _) = listener.accept()?;
    near.set_nodelay(true)?;
    far.set_nodelay(true)?;
    let mut bytes = vec![7; if what == "tcp_echo" { 64 } else { 65536 }];
    for _ in 0..reps {
        near.write_all(&bytes)?;
        far.read_exact(&mut bytes)?;
        if what == "tcp_echo" {
            far.write_all(&bytes)?;
            near.read_exact(&mut bytes)?;
        }
        sum += bytes[0] as u64;
    }
    Ok(sum)
}

fn parallel(reps: usize) -> u64 {
    let workers = std::thread::available_parallelism().unwrap().get();
    let state = Arc::new((Barrier::new(workers), Barrier::new(workers), (0..64).map(|_| AtomicU64::new(0)).collect::<Vec<_>>()));
    let part = move |k: usize, i: usize, to: &[AtomicU64]| {
        for x in 64 * k / workers..64 * (k + 1) / workers { to[x].store((x + i) as u64, Ordering::Relaxed) }
    };
    let team: Vec<_> = (1..workers).map(|k| {
        let state = state.clone();
        std::thread::spawn(move || for i in 0..reps {
            state.0.wait();
            part(k, i, &state.2);
            state.1.wait();
        })
    }).collect();
    let mut sum = 0;
    for i in 0..reps {
        state.0.wait();
        part(0, i, &state.2);
        state.1.wait();
        sum += state.2[63].load(Ordering::Relaxed);
    }
    team.into_iter().for_each(|t| t.join().unwrap());
    sum
}

fn main() -> io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let (what, reps, folder) = (&*args[1], args[2].parse().unwrap(), &args[3]);
    let mut sum = 0u64;
    match what {
        "none" => {}
        "now" => {
            let start = Instant::now();
            for _ in 0..reps { sum += start.elapsed().as_nanos() as u64 }
        }
        "time" => for _ in 0..reps { sum += SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().subsec_nanos() as u64 },
        "recent" => {}
        "random_16" => {
            let mut file = File::open("/dev/urandom")?;
            let mut bytes = [0; 16];
            for _ in 0..reps {
                file.read_exact(&mut bytes)?;
                sum += bytes[0] as u64;
            }
        }
        "rand" => {}
        "env" => for _ in 0..reps { sum += std::env::var("PATH").unwrap().len() as u64 },
        "print_lines" => {
            let mut out = io::stdout().lock();
            for _ in 0..reps { writeln!(out, "{LINE}")? }
        }
        "error_lines" => for _ in 0..reps { eprintln!("{LINE}") },
        "run_true" => for _ in 0..reps { sum += Command::new("/usr/bin/true").output()?.status.code().unwrap() as u64 },
        "start_true" => for _ in 0..reps { sum += Command::new("/usr/bin/true").stdin(Stdio::inherit()).status()?.success() as u64 },
        "capture_echo" => for _ in 0..reps { sum += Command::new("/bin/echo").arg("hello").output()?.stdout.len() as u64 },
        "parallel" => sum = parallel(reps),
        "memory_1m" | "memory_64m" => for i in 0..reps {
            let bytes = vec![i as u8 | 1; if what == "memory_1m" { 1 << 20 } else { 1 << 26 }];
            sum += black_box(&bytes)[bytes.len() / 2] as u64;
        },
        "tcp_accept" | "tcp_echo" | "tcp_bulk" | "udp_echo" => sum = network(what, reps)?,
        _ => sum = files(what, reps, folder)?,
    }
    if sum == 1 { eprintln!("one") }
    Ok(())
}
