use std::collections::{BTreeMap, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Mutex;

#[derive(Clone, Hash, PartialEq, Eq)]
pub struct Ask {
    pub text: String,
    pub runs: u32,
    pub group: u32,
    pub given: Option<(u32, Vec<u8>)>,
    pub buffers: Vec<(u32, Vec<u8>)>,
}
pub type Answer = Result<Vec<Vec<u8>>, String>;

const LATER: &str = "is run later, with others";
pub const TOO_LONG: &str = "takes a C++ compiler too long";
const MOST: usize = 60_000;
const MOST_TOGETHER: usize = 300_000;
static ASKED: Mutex<BTreeMap<u64, Ask>> = Mutex::new(BTreeMap::new());
static ANSWERS: Mutex<BTreeMap<u64, Answer>> = Mutex::new(BTreeMap::new());

const BEHIND: u8 = 0xa5;

pub fn answer(a: Ask) -> Answer {
    if a.text.len() > MOST {
        return Err(TOO_LONG.into());
    }
    let sizes: Vec<usize> = a.buffers.iter().map(|b| b.1.len()).collect();
    let mut a = a;
    a.buffers.iter_mut().for_each(|b| b.1.resize(b.1.len().next_multiple_of(4), BEHIND));
    a.given.iter_mut().for_each(|g| g.1.resize(g.1.len().next_multiple_of(16), 0));
    let mut all = found(a)?;
    for (n, (b, size)) in all.iter_mut().zip(sizes).enumerate() {
        if b.split_off(size).iter().any(|x| *x != BEHIND) {
            return Err(format!("writes behind the end of buffer {n}"));
        }
    }
    Ok(all)
}

fn found(a: Ask) -> Answer {
    let mut h = DefaultHasher::new();
    a.hash(&mut h);
    if let Some(found) = ANSWERS.lock().unwrap().get(&h.finish()) {
        return found.clone();
    }
    ASKED.lock().unwrap().insert(h.finish(), a);
    Err(LATER.into())
}

pub fn forget() {
    ASKED.lock().unwrap().clear();
    ANSWERS.lock().unwrap().clear();
}

pub fn run_all_asked(dir: &Path, compiler: &str, jobs: usize, each: usize) {
    let asked: Vec<(u64, Ask)> = std::mem::take(&mut *ASKED.lock().unwrap()).into_iter().collect();
    let mut parts: Vec<(usize, &[(u64, Ask)])> = vec![];
    let mut left = &asked[..];
    while !left.is_empty() {
        let mut size = 0;
        let many = left.iter().take(each).take_while(|a| {
            size += a.1.text.len();
            size <= MOST_TOGETHER
        }).count();
        parts.push((parts.len(), &left[..many]));
        left = &left[many..];
    }
    let parts = Mutex::new(parts);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                loop {
                    let Some((n, part)) = parts.lock().unwrap().pop() else { return };
                    let all: Vec<&Ask> = part.iter().map(|a| &a.1).collect();
                    let done = run(&dir.join(format!("part-{n}")), compiler, &all);
                    ANSWERS.lock().unwrap().extend(part.iter().map(|a| a.0).zip(done));
                }
            });
        }
    });
}

fn converted(text: &str, name: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(k) = rest.find(name) {
        let is_own = !rest[..k].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
        out += &rest[..k];
        out += if is_own { "made_" } else { "" };
        out += name;
        rest = &rest[k + name.len()..];
    }
    out + rest
}

fn called(text: &str, k: usize, a: &Ask) -> String {
    let picture = text.find("fragment half4 ").map(|at| at + "fragment half4 ".len());
    let from = picture.unwrap_or_else(|| text.find("kernel void ").expect("a kernel") + "kernel void ".len());
    let (name, rest) = text[from..].split_once('(').unwrap();
    let nowhere = if text.contains("float4 at [[position]];") { "{}" } else { "" };
    let args: Vec<String> = rest[..rest.find(") {").unwrap()]
        .split(", ")
        .filter(|a| !a.is_empty())
        .map(|p| {
            let own = p.split_once("[[").unwrap().1.trim_end_matches("]]");
            match own {
                "stage_in" => format!("k{k}::In{{{nowhere}}}"),
                "thread_position_in_grid" => "index".into(),
                "threadgroup_position_in_grid" => "group".into(),
                "thread_index_in_threadgroup" => "lane".into(),
                _ => {
                    let place: u32 = own.strip_prefix("buffer(").and_then(|p| p.strip_suffix(')')).expect("a buffer").parse().unwrap();
                    let at = a.buffers.iter().position(|b| b.0 == place).unwrap_or(a.buffers.len());
                    assert!(at < a.buffers.len() || a.given.as_ref().is_some_and(|g| g.0 == place), "nothing lies at {place}");
                    format!("g.places[{at}]")
                }
            }
        })
        .collect();
    if picture.is_some() {
        return format!("static void run{k}(const Given &g, uint index, uint group, uint lane) {{ dropped = false; half4 got = k{k}::{name}({}); uint is_dropped = dropped; memcpy(g.places[0].p, &got, sizeof got); memcpy(g.places[1].p, &is_dropped, 4); }}\n", args.join(", "));
    }
    format!("static void run{k}(const Given &g, uint index, uint group, uint lane) {{ k{k}::{name}({}); }}\n", args.join(", "))
}

type Way<'a> = (&'a str, Vec<u32>, Option<u32>);

fn way_of(a: &Ask) -> Way<'_> {
    (&a.text, a.buffers.iter().map(|b| b.0).collect(), a.given.as_ref().map(|g| g.0))
}

fn run(dir: &Path, compiler: &str, all: &[&Ask]) -> Vec<Answer> {
    let mut kernels: Vec<&str> = vec![];
    let mut known: HashMap<Way, usize> = HashMap::new();
    let mut text = String::from("#include \"metal.h\"\n");
    let mut calls = String::new();
    for a in all {
        let k = *known.entry(way_of(a)).or_insert(kernels.len());
        if k < kernels.len() {
            continue;
        }
        kernels.push(&a.text);
        let own = a.text.strip_prefix("#include <metal_stdlib>\nusing namespace metal;\n").expect("a shader for Metal");
let own = converted(&converted(own, "uint("), "int(");
        text += &format!("namespace k{k} {{\n{own}}}\n");
        calls += &called(&own, k, a);
    }
    let names: Vec<String> = (0..kernels.len()).map(|k| format!("run{k}")).collect();
    let meets: Vec<&str> = kernels.iter().map(|k| if k.contains("threadgroup") { "true" } else { "false" }).collect();
    text += &format!("{calls}int main() {{\n  static const Kernel all[] = {{{}}};\n  static const bool meets[] = {{{}}};\n  run_all(all, meets);\n}}\n", names.join(", "), meets.join(", "));
    std::fs::create_dir_all(dir).unwrap();
    let (from, to) = (dir.join("all.cpp"), dir.join("all"));
    std::fs::write(&from, &text).unwrap();
    let args = ["-std=c++17", "-O0", "-g1", "-w", "-pthread", "-ffp-contract=off", "-fsanitize=address,undefined", "-fno-sanitize=shift", "-fno-sanitize-recover=all", "-ftrivial-auto-var-init=pattern", "-I", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common")];
    let made = Command::new(compiler).args(args).arg(&from).arg("-o").arg(&to).output().unwrap();
    if !made.status.success() {
        let said = String::from_utf8_lossy(&made.stderr).into_owned();
        return vec![Err(format!("{}: does not compile: {}", from.display(), said.lines().take(6).collect::<Vec<_>>().join("\n"))); all.len()];
    }
    let mut answers = vec![];
    while answers.len() < all.len() {
        let left = &all[answers.len()..];
        let mut child = Command::new(&to).env("ASAN_OPTIONS", "detect_leaks=0").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let mut input = (left.len() as u32).to_le_bytes().to_vec();
        for a in left {
            let places: Vec<&Vec<u8>> = a.buffers.iter().map(|b| &b.1).chain(a.given.iter().map(|g| &g.1)).collect();
            for w in [known[&way_of(a)] as u32, a.runs, a.group, places.len() as u32] {
                input.extend(w.to_le_bytes());
            }
            for p in places {
                input.extend((p.len() as u32).to_le_bytes());
                input.extend(p);
            }
        }
        let mut to = child.stdin.take().unwrap();
        let writing = std::thread::spawn(move || _ = to.write_all(&input));
        let out = child.wait_with_output().unwrap();
        writing.join().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        let ran = if out.status.success() { left.len() } else { said.rsplit(" of ask ").next().and_then(|t| t.split('\n').next()?.parse().ok()).unwrap_or(0) };
        let mut at = 0;
        for a in &left[..ran] {
            let mut each = vec![];
            for b in a.buffers.iter().map(|b| &b.1) {
                each.push(out.stdout[at..at + b.len()].to_vec());
                at += b.len();
            }
            at += a.given.as_ref().map_or(0, |g| g.1.len());
            answers.push(Ok(each));
        }
        if ran < left.len() {
            let is_endless = was_stopped_by_its_clock(&out.status);
            let what: Vec<&str> = is_endless.then_some("does not end").into_iter().chain(said.lines().filter(|l| l.contains("rror") || l.contains("ERROR") || l.contains("all.cpp:")).take(4)).collect();
            answers.push(Err(format!("{}: {}", from.display(), what.join("\n"))));
        }
    }
    answers
}

#[cfg(unix)]
fn was_stopped_by_its_clock(ended: &std::process::ExitStatus) -> bool {
    std::os::unix::process::ExitStatusExt::signal(ended) == Some(14)
}

#[cfg(not(unix))]
fn was_stopped_by_its_clock(_: &std::process::ExitStatus) -> bool {
    false
}
