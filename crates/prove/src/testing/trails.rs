use super::cache::edits_of;
use super::fuzz::Rand;
use super::program::{describe, load, prove_only_the_program, root};
use crate::course::Course;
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
    led: Vec<(String, bool)>,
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
    let led = trails.as_ref().map_or(vec![], |t| std::mem::take(&mut *t.led.lock().unwrap()));
    let kept = trails.map(|t| t.render(kept.unwrap(), |_| true).unwrap_or(kept.unwrap().to_owned()));
    Tried { said, errors: told(&diags), kept, led }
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
        let strayed = again.led.iter().filter(|l| l.1).map(|l| format!("{file}: {} strayed from its course", l.0));
        wrong.extend(strayed);
        (wrong, kept.len(), again.led.len())
    });
    let (kept, led): (usize, usize) = (each.iter().map(|e| e.1).sum(), each.iter().map(|e| e.2).sum());
    assert!(kept > 5_000 && led > 200, "only {kept} bytes were kept, {led} functions followed a course");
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
fn a_course_reads_back_as_it_was_written() {
    let mut r = Rand(7);
    for _ in 0..20_000 {
        let mut course = Course::default();
        for _ in 0..r.below(5) {
            course.loops.push((r.below(3) > 0).then(|| (0..r.below(40)).map(|_| r.below(2) == 1).collect()));
        }
        while course.loops.last().is_some_and(Option::is_none) {
            course.loops.pop();
        }
        let mut at = 0;
        for _ in 0..r.below(20) {
            at += r.below(300) as u32;
            course.slow.push(at);
            if r.below(3) == 0 {
                course.open.push(at);
            }
            at += 1;
        }
        let data = course.encode();
        assert_eq!(Course::decode(&data).as_ref(), Some(&course));
        (0..data.len()).for_each(|n| _ = Course::decode(&data[..n]));
    }
}

fn led_astray(kept: &str, r: &mut Rand) -> String {
    let mut changed = |data: &[u8]| {
        let mut c = Course::decode(data).unwrap();
        for _ in 0..1 + r.below(4) {
            let l = r.below(c.loops.len().max(1) as u64) as usize;
            match (r.below(5), c.loops.get_mut(l)) {
                (0 | 1, Some(Some(l))) if !l.is_empty() => {
                    let i = r.below(l.len() as u64) as usize;
                    l[i] = !l[i];
                }
                (2, Some(l)) => *l = (r.below(2) == 0).then(|| vec![r.below(2) == 0; r.below(30) as usize]),
                (3, _) => c.open = c.slow.clone(),
                _ => {
                    let end = c.slow.last().map_or(10, |s| s + 10) as u64;
                    c.slow = (0..end as u32).filter(|_| r.below(2) == 0).collect();
                    c.open = c.slow.iter().copied().filter(|_| r.below(2) == 0).collect();
                }
            }
        }
        c.encode()
    };
    let line = |l: &str| {
        let (at, trail) = l.rsplit_once(' ').unwrap();
        let mut trail = Trail::decode(&read_digits(trail).unwrap()).unwrap();
        trail.courses.iter_mut().for_each(|c| c.2 = changed(&c.2));
        format!("{at} {}\n", write_digits(&trail.encode()))
    };
    kept.lines().map(line).collect()
}

#[test]
fn a_wrong_course_hides_no_error() {
    let options = Options { optimize: true, ..Options::default() };
    let all = all_programs();
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let mut r = Rand(i as u64 + 1);
        let first = along(file, text, Some(""), options);
        let kept = first.kept.unwrap();
        let tried = |_| {
            let kept = led_astray(&kept, &mut r);
            let now = along(file, text, Some(&kept), options);
            let wrong = (now.errors != first.errors).then(|| format!("{file}: {:?} became {:?} with\n{kept}", first.errors, now.errors));
            (wrong, now.led.iter().filter(|l| l.1).count())
        };
        (0..3).map(tried).collect::<Vec<_>>()
    }).concat();
    let strayed: usize = each.iter().map(|e| e.1).sum();
    assert!(strayed > 100, "only {strayed} functions strayed");
    let wrong: Vec<String> = each.into_iter().filter_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_course_is_followed_only_by_the_function_it_was_written_for() {
    let text = |most: u32| format!("fn f(xs: [u32]) -> usize {{\n    var n: usize = 0\n    var i: usize = 0\n    var last: usize = 7\n    while i < xs.len {{\n        if xs[i] < {most} {{\n            last = n\n            n = i\n        }}\n        i += 1\n    }}\n    if last < xs.len && n < xs.len {{ xs[n] as usize }} else {{ last }}\n}}\nfn main() {{ let _ = f([1, 2]) }}\n");
    let options = Options { optimize: true, ..Options::default() };
    let first = along("main", &text(10), Some(""), options);
    let kept = first.kept.unwrap();
    let led = |text: &str| along("main", text, Some(&kept), options).led.iter().any(|l| l.0 == "main.f");
    assert!(first.led.is_empty() && led(&text(10)), "{kept}");
    assert!(!led(&text(11)));
}

#[test]
fn what_the_relevant_facts_do_not_show_is_asked_of_all() {
    let text = "fn f(n: u64, sum: u64) -> u64\n    requires sum <= 1000\n{\n    if n != 0 { return sum }\n    become f(n - 1, sum + 1)\n}\nfn main() { let _ = f(1, 1) }\n";
    let options = Options { check_proofs: true, optimize: true, ..Options::default() };
    let (alone, first) = (along("main", text, None, options), along("main", text, Some(""), options));
    assert!(alone.errors.is_empty() && first.errors.is_empty(), "{:?} and {:?}", alone.errors, first.errors);
    assert!(along("main", text, first.kept.as_deref(), options).errors.is_empty());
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
        let others: Vec<u32> = (0..4 * goals.len().min(1)).map(|_| goals[r.below(goals.len() as u64) as usize]).collect();
        for goal in trail.won.iter().map(|w| w.1.goal).chain(others) {
            for way in [r.below(WAYS.len() as u64) as u8, r.below(WAYS.len() as u64) as u8] {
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
fn a_file_of_another_program_proves_nothing() {
    let count: usize = std::env::var("PROVE_EDITS").map_or(1, |n| n.parse().unwrap());
    let options = Options { optimize: true, ..Options::default() };
    let mut all = all_programs();
    if count == 1 {
        all.retain(|f| f.1.len() < 4_000);
    }
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let mut r = Rand(i as u64 + 1);
        let kept = along(file, text, Some(""), options).kept.unwrap();
        let mut wrong = vec![];
        let edits = edits_of(text);
        let mut tried = 0;
        for _ in 0..count * 20 {
            if tried == count || edits.is_empty() {
                break;
            }
            let edited = &edits[r.below(edits.len() as u64) as usize];
            if !load(file, edited, false).2.is_empty() {
                continue;
            }
            tried += 1;
            let alone = along(file, edited, None, options);
            let forged = forged(&kept, &mut r);
            let now = along(file, edited, Some(&forged), Options { check_proofs: true, ..options });
            let refused_as_well: String = now.said.lines().filter(|l| !l.contains(": E0712 ")).map(|l| format!("{l}\n")).collect();
            if refused_as_well != alone.said {
                wrong.push(format!("{file}:\n{}got\n{}with\n{forged}in\n{edited}", alone.said, now.said));
            }
        }
        (wrong, tried * kept.lines().count())
    });
    let tried = each.iter().map(|e| e.1).sum::<usize>();
    eprintln!("{tried} lines were tried");
    assert!(tried > 40);
    let wrong: Vec<String> = each.into_iter().flat_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
