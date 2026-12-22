use std::collections::HashMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Mistake {
    name: &'static str,
    file: &'static str,
    seeds: u32,
    changes: &'static [(&'static str, &'static str)],
}

const MISTAKES: &[Mistake] = &[
    Mistake {
        name: "kv: confirmed without a sync",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("Fs.sync_data(self.log) catch", "Fs.size(self.log) catch")],
    },
    Mistake {
        name: "kv: the folder of a new log is not synced",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("try Fs.sync_folder(folder)", "try Fs.create_dir(\"db/x\")\n    Fs.remove_dir(\"db/x\") else {}"), ("        Fs.sync_folder(folder)?\n", "")],
    },
    Mistake {
        name: "kv: the folder is not synced after a rename",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[(
            "Fs.replace(segment_path(self.folder, id), bytes)?",
            "let path = segment_path(self.folder, id)\n        let file = Fs.open(\"{path}.fresh\", Write)?\n        defer Fs.close(move file)\n        Fs.write_all(file, bytes)?\n        Fs.sync(file)?\n        Fs.rename(\"{path}.fresh\", path)?",
        )],
    },
    Mistake {
        name: "kv: a file is renamed before it is synced",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[(
            "Fs.replace(segment_path(self.folder, id), bytes)?",
            "let path = segment_path(self.folder, id)\n        Fs.save(\"{path}.fresh\", bytes)?\n        Fs.rename(\"{path}.fresh\", path)?\n        Fs.sync_folder(self.folder)?",
        )],
    },
    Mistake {
        name: "kv: a checksum that nobody looks at",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("if crc32c(bytes[at + 4..end]) != get_u32(bytes, at) { fail BadChecksum { at } }", "")],
    },
    Mistake {
        name: "kv: a full log is left without a sync",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("        self.sync()?\n        let id = take_id", "        let id = take_id")],
    },
    Mistake {
        name: "kv: a compaction that ends halfway counts",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("let first = first_segment(folder, ids)?", "let first = 0u32")],
    },
    Mistake {
        name: "kv: old segments are removed on the word of a rename that is not synced",
        file: "examples/kv/store.dream",
        seeds: 200_000,
        changes: &[("        Fs.sync_folder(folder)?\n", "")],
    },
    Mistake {
        name: "kv: work goes on after a sync that failed",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("e => { self.broken = Some(e); fail Io(e) }", "e => fail Io(e)")],
    },
    Mistake {
        name: "kv: closing is silent about a sync that failed",
        file: "examples/kv/store.dream",
        seeds: 1000,
        changes: &[("        kept?\n", "        kept else {}\n")],
    },
    Mistake {
        name: "actors: answered without a sync",
        file: "examples/actors/main.dream",
        seeds: 1000,
        changes: &[("Fs.write_synced(self.journal, [entry(events).bytes()])?", "Fs.write_all(self.journal, entry(events).bytes())?")],
    },
    Mistake {
        name: "actors: answered before it is written",
        file: "examples/actors/main.dream",
        seeds: 1000,
        changes: &[(
            "answer.by(|| self.handle(message)?)?",
            "let events = self.state.decide(message)\n            for e in events { self.state.apply(e) }\n            answer.give(self.state.answer(message, events))\n            Fs.write_synced(self.journal, [entry(events).bytes()])?",
        )],
    },
    Mistake {
        name: "actors: the folder of a new journal is not synced",
        file: "examples/actors/main.dream",
        seeds: 1000,
        changes: &[("        Fs.sync_folder(if folder == \"\" { \".\" } else { folder })?\n", "")],
    },
    Mistake {
        name: "actors: a torn line stays where it is",
        file: "examples/actors/main.dream",
        seeds: 1000,
        changes: &[("if good < bytes.len { Fs.cut(self.journal, good as u64)? }", "")],
    },
    Mistake {
        name: "actors: what a stopped program wrote is read but not synced",
        file: "examples/actors/main.dream",
        seeds: 100_000,
        changes: &[("        Fs.sync(self.journal)?\n", "")],
    },
    Mistake {
        name: "quorum: a node answers without a sync",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("Fs.write_synced(self.journal, [self.unsaved.bytes()])?", "Fs.write_all(self.journal, self.unsaved.bytes())?")],
    },
    Mistake {
        name: "quorum: half of the nodes are enough",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("self.nodes.len / 2 + 1", "self.nodes.len / 2")],
    },
    Mistake {
        name: "quorum: a node votes twice in one term",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("let is_free = self.vote is None || self.vote == Some(who)", "let is_free = true")],
    },
    Mistake {
        name: "quorum: a vote is not written down",
        file: "examples/quorum/main.dream",
        seeds: 20_000,
        changes: &[("if self.vote is None { self.promise(term, Some(who)) }", "self.vote = Some(who)")],
    },
    Mistake {
        name: "quorum: a node with a shorter log is elected",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("|| !is_newer ", "")],
    },
    Mistake {
        name: "quorum: entries are appended after others than those of the leader",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("|| after > 0 && self.log[after - 1].term != after_term", "")],
    },
    Mistake {
        name: "quorum: a message that comes late cuts the log",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("if at >= self.log.len || self.log[at].term != entry.term {", "if true {")],
    },
    Mistake {
        name: "quorum: a question asked again is a new entry",
        file: "examples/quorum/main.dream",
        seeds: 1000,
        changes: &[("if self.log.iter().any(|e| e.number == number) { return }", "")],
    },
];

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn copy_with(mistake: &Mistake, to: &Path) -> PathBuf {
    let file = repository().join(mistake.file);
    let mut sources: HashMap<PathBuf, String> = HashMap::new();
    for entry in std::fs::read_dir(file.parent().unwrap()).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "dream") {
            sources.insert(to.join(path.file_name().unwrap()), std::fs::read_to_string(&path).unwrap());
        }
    }
    for (old, new) in mistake.changes {
        let found: usize = sources.values().map(|text| text.matches(old).count()).sum();
        assert_eq!(found, 1, "{}: `{old}` is there {found} times", mistake.name);
        for text in sources.values_mut() {
            *text = text.replace(old, new);
        }
    }
    std::fs::create_dir_all(to).unwrap();
    for (path, text) in &sources {
        std::fs::write(path, text).unwrap();
    }
    to.join(file.file_name().unwrap())
}

fn seeds_until_found(mistake: &Mistake, folder: &Path) -> Result<u32, String> {
    let file = copy_with(mistake, folder);
    let ran = Command::new(env!("CARGO_BIN_EXE_dream"))
        .args(["test", "--seeds", &mistake.seeds.to_string(), file.to_str().unwrap(), "-o", folder.join("tests").to_str().unwrap()])
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
    let seeds = said.lines().filter_map(|l| l.strip_prefix("seed ")?.split_once(" of ")?.0.parse::<u32>().ok());
    seeds.min().map(|seed| seed + 1).ok_or_else(|| format!("{}: not found in {} seeds\n{said}", mistake.name, mistake.seeds))
}

#[test]
fn a_made_up_world_finds_every_mistake() {
    let scratch = std::env::temp_dir().join(format!("dream-mistakes-{}", std::process::id()));
    let (next, results) = (AtomicUsize::new(0), Mutex::new(vec![None; MISTAKES.len()]));
    std::thread::scope(|threads| {
        for _ in 0..4 {
            threads.spawn(|| {
                while let Some((i, mistake)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, MISTAKES.get(i)?))) {
                    let found = seeds_until_found(mistake, &scratch.join(i.to_string()));
                    results.lock().unwrap()[i] = Some(found);
                }
            });
        }
    });
    std::fs::remove_dir_all(&scratch).unwrap();
    let (mut table, mut missed) = (String::new(), String::new());
    for (mistake, result) in MISTAKES.iter().zip(results.into_inner().unwrap()) {
        match result.expect("a mistake was not tried") {
            Ok(seeds) => writeln!(table, "{seeds:7}  {}", mistake.name).unwrap(),
            Err(why) => writeln!(missed, "{why}").unwrap(),
        }
    }
    println!("runs until each mistake is found:\n{table}");
    assert!(missed.is_empty(), "{missed}");
}
