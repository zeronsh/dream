use super::fuzz::Rand;
use super::program::{describe, load, prove_only_the_program, root};
use crate::recall::{SPLIT, Trail, WAYS, Won};
use crate::Options;
use crate::trails::{Trails, read_digits, write_digits};
use dream_base::par::par_map;
use dream_base::Diag;
use std::fmt::Write;
use std::path::PathBuf;

fn all_programs() -> Vec<(PathBuf, String)> {
    let mut files: Vec<PathBuf> = ["tests/prove", "tests/run/natural"].iter().flat_map(|d| std::fs::read_dir(root().join(d)).unwrap()).map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    files.sort();
    files.into_iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap())).collect()
}

struct Tried {
    said: String,
    errors: Vec<String>,
    kept: Option<String>,
}

fn told(diags: &[Diag]) -> Vec<String> {
    diags.iter().map(|d| format!("{:?} {} {}", d.span, d.code, d.msg)).collect()
}

fn along(name: &str, text: &str, kept: Option<&str>, options: Options) -> Tried {
    let (mut p, sm, before) = load(name, text, false);
    assert!(before.is_empty());
    let trails = kept.map(|kept| {
        let mut trails = Trails::default();
        (trails.worth, trails.worth_a_change) = (1, 0);
        let text = kept.to_owned();
        trails.add("", "", move || text.into());
        trails
    });
    let (diags, assumptions) = prove_only_the_program(&mut p, options, trails.as_ref());
    let said = describe(&p, &sm, &diags, &assumptions);
    let kept = trails.map(|t| t.render(kept.unwrap(), |_| true).unwrap_or(kept.unwrap().to_owned()));
    Tried { said, errors: told(&diags), kept }
}

fn compare(options: Options) {
    let all = all_programs();
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let alone = along(file, text, None, options);
        let first = along(file, text, Some(""), options);
        let kept = first.kept.unwrap();
        let again = along(file, text, Some(&kept), options);
        let mut wrong = vec![];
        for (what, now) in [("while they are recorded", &first.said), ("along what was recorded", &again.said)] {
            if *now != alone.said {
                wrong.push(format!("{file}, {what}:\n{}got\n{now}", alone.said));
            }
        }
        (wrong, kept.len())
    });
    let kept: usize = each.iter().map(|e| e.1).sum();
    assert!(kept > 5_000, "only {kept} bytes were kept");
    let wrong: Vec<String> = each.into_iter().flat_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn programs_are_the_same_along_their_trails() {
    compare(Options { optimize: true, ..Options::default() });
}

#[test]
fn what_is_found_along_a_trail_holds_before_the_checker() {
    compare(Options { optimize: true, check_proofs: true, ..Options::default() });
}

fn damaged(kept: &str, r: &mut Rand) -> String {
    let mut lines: Vec<(String, Vec<u8>)> = kept.lines().map(|l| l.rsplit_once(' ').unwrap()).map(|(at, t)| (at.to_owned(), t.as_bytes().to_vec())).collect();
    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_ ?";
    if r.below(3) == 0 && lines.len() > 1 {
        let (a, b) = (r.below(lines.len() as u64) as usize, r.below(lines.len() as u64) as usize);
        let other = lines[b].1.clone();
        lines[a].1 = other;
    }
    for (_, trail) in &mut lines {
        for _ in 0..r.below(6) {
            if trail.is_empty() {
                break;
            }
            let at = r.below(trail.len() as u64) as usize;
            match r.below(4) {
                0 => _ = trail.remove(at),
                1 => trail.truncate(at),
                2 => trail.insert(at, digits[r.below(digits.len() as u64) as usize]),
                _ => trail[at] = digits[r.below(digits.len() as u64) as usize],
            }
        }
    }
    lines.into_iter().map(|(at, t)| format!("{at} {}\n", String::from_utf8(t).unwrap())).collect()
}

#[test]
fn a_damaged_file_hides_no_error() {
    let options = Options { optimize: true, ..Options::default() };
    let all = all_programs();
    let wrong: Vec<String> = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let mut r = Rand(i as u64 + 1);
        let first = along(file, text, Some(""), options);
        let kept = first.kept.unwrap();
        (0..3).filter_map(|_| {
            let kept = damaged(&kept, &mut r);
            let now = along(file, text, Some(&kept), options);
            (now.errors != first.errors).then(|| format!("{file}: {:?} became {:?} with\n{kept}", first.errors, now.errors))
        }).collect::<Vec<_>>()
    }).concat();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_trail_of_a_function_that_is_gone_is_dropped() {
    let text = |name: &str| format!("fn {name}(xs: [u32], n: usize) -> u32\n    requires n < xs.len && (forall i in 0..xs.len: xs[i] < 10)\n    ensures result < 10\n{{\n    xs[n]\n}}\nfn main() {{ let _ = {name}([1, 2], 1) }}\n");
    let options = Options { optimize: true, ..Options::default() };
    let first = along("main", &text("first"), Some(""), options).kept.unwrap();
    assert!(first.contains("main.first "), "{first}");
    let kept = format!("{first}other.module.f AA\nzebra.f AA\n");
    let second = along("main", &text("second"), Some(&kept), options).kept.unwrap();
    assert!(second.contains("main.second ") && !second.contains("main.first ") && second.contains("other.module.f AA") && second.contains("zebra.f AA"), "{second}");
}

fn forged(kept: &str, r: &mut Rand) -> String {
    let trails: Vec<(&str, Trail)> = kept.lines().map(|l| l.rsplit_once(' ').unwrap()).map(|(at, t)| (at, Trail::decode(&read_digits(t).unwrap()).unwrap())).collect();
    let goals: Vec<u32> = trails.iter().flat_map(|t| t.1.won.iter().map(|w| w.1.goal)).collect();
    let mut out = String::new();
    for (at, trail) in &trails {
        let mut now = Trail::default();
        let others: Vec<u32> = (0..4).map(|_| goals[r.below(goals.len() as u64) as usize]).collect();
        for goal in trail.won.iter().map(|w| w.1.goal).chain(others) {
            for way in 0..WAYS.len() as u8 {
                let like = r.below(trail.won.len().max(1) as u64) as usize;
                let facts = trail.won.get(like).map_or(vec![], |w| w.1.facts.iter().copied().filter(|_| r.below(3) > 0).collect());
                let plan = match r.below(4) {
                    0 => vec![SPLIT, way, way],
                    1 => vec![SPLIT, way],
                    _ => vec![way],
                };
                now.won.push((3, Won { goal, plan, facts }));
            }
        }
        writeln!(out, "{at} {}", write_digits(&now.and(Trail::default()).encode())).unwrap();
    }
    out
}

#[test]
fn a_forged_file_proves_nothing() {
    let options = Options { optimize: true, ..Options::default() };
    let all: Vec<(PathBuf, String)> = all_programs().into_iter().filter(|f| ["false", "broken", "damaged"].iter().any(|n| f.0.file_name().unwrap().to_string_lossy().starts_with(n))).collect();
    let open = |t: &Tried| -> Vec<String> { t.said.lines().map(str::to_owned).collect() };
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let mut r = Rand(i as u64 + 1);
        let first = along(file, text, Some(""), options);
        let kept = first.kept.clone().unwrap();
        let wrong = (0..4).filter_map(|_| {
            let forged = forged(&kept, &mut r);
            let now = along(file, text, Some(&forged), options);
            let proven: Vec<String> = open(&first).into_iter().filter(|l| !open(&now).contains(l)).collect();
            (!proven.is_empty() || now.errors != first.errors).then(|| format!("{file}: open before and not now: {proven:?} with\n{forged}"))
        });
        (wrong.collect::<Vec<_>>(), kept.lines().count())
    });
    assert!(each.iter().map(|e| e.1).sum::<usize>() > 40);
    let wrong: Vec<String> = each.into_iter().flat_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
