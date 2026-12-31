use super::cache::edits_of;
use super::fuzz::Rand;
use super::program::{describe, load, prove_only_the_program, root};
use crate::course::Course;
use crate::keys::{Of, keys};
use crate::recall::{SPLIT, Trail, WAYS, Won};
use crate::shared::{Several, Shared};
use crate::Options;
use crate::trails::{Trails, read_digits, write_digits};
use dream_base::par::par_map;
use dream_base::Diag;
use dream_thir::DefId;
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

const CHECKS_UNTIL_NOTHING_CHANGES: usize = 4;
const TWO_PICTURES: &str = "fn both(n: usize) -> (Vec<u32>, Vec<u32>, (i32, i32, i32, i32))\n    needs Alloc\n{\n    let (whole, dots): (Vec<u32>, Vec<u32>) = ([1; n], [1; n])\n    (move whole, move dots, (n as i32, n as i32 / 3, n as i32 / 64, n as i32 / 32))\n}\n\nfn main()\n    needs Alloc\n{\n    let (whole, dots, (x, y, w, h)) = both(7)\n    assert dots.len == (w * h) as usize\n    for v in 0..100i32 {\n        for u in 0..120i32 {\n            let one = whole[(v * 120 + u) as usize]\n            let is_in = u >= x && v >= y && u < x + w && v < y + h\n            let own = if is_in { dots[((v - y) * w + u - x) as usize] } else { 0 }\n            if own != one { panic(\"no\") }\n        }\n    }\n}\n";

fn checked_along(name: &str, text: &str, kept: &str) -> (Vec<String>, String) {
    let now = tried_along(name, text, kept);
    (now.searched, now.kept)
}

struct Checked {
    searched: Vec<String>,
    kept: String,
    errors: Vec<String>,
}

fn tried_along(name: &str, text: &str, kept: &str) -> Checked {
    let (mut p, _, _) = load(name, text, false);
    let mut trails = Trails::default();
    (trails.worth, trails.worth_a_change, trails.checks) = (1, 0, true);
    let before = kept.to_owned();
    trails.add("", "", move || before.into());
    let (diags, _) = prove_only_the_program(&mut p, Options { check_proofs: true, optimize: true, ..Options::default() }, Some(&trails));
    let searched = trails.searched().into_iter().map(|s| s.path).collect();
    Checked { searched, errors: told(&diags), kept: trails.render(kept, |_| true).unwrap_or(kept.to_owned()) }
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
fn a_course_presumed_to_fit_that_does_not_leaves_nothing_behind() {
    let options = Options { optimize: true, ..Options::default() };
    let all = all_programs();
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let first = along(file, text, Some(""), options);
        let mut courses = 0;
        let line = |l: &str| {
            let (at, trail) = l.rsplit_once(' ').unwrap();
            let mut trail = Trail::decode(&read_digits(trail).unwrap()).unwrap();
            courses += trail.courses.len();
            trail.courses.iter_mut().for_each(|c| (c.1, c.2) = (c.1 ^ 1, Course::default().encode()));
            format!("{at} {}\n", write_digits(&trail.encode()))
        };
        let kept: String = first.kept.unwrap().lines().map(line).collect();
        let now = along(file, text, Some(&kept), options);
        ((now.said != first.said || !now.led.is_empty()).then(|| format!("{file}, {:?}:\n{}got\n{}", now.led, first.said, now.said)), courses)
    });
    let courses: usize = each.iter().map(|e| e.1).sum();
    assert!(courses > 200, "only {courses} courses did not fit");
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
fn what_others_implement_for_their_own_types_leaves_a_course_as_it_is() {
    let text = |bit: u32, more: &str| format!("struct Limit {{ most: u32 }}\nimpl Clone for Limit {{\n    fn clone(self) -> Limit {{ Limit {{ most: self.most ^ {bit} }} }}\n}}\nfn f(xs: [u32], limit: Limit) -> usize {{\n    let own = limit.clone()\n    var n: usize = 0\n    var i: usize = 0\n    var last: usize = 7\n    while i < xs.len {{\n        if xs[i] < own.most {{\n            last = n\n            n = i\n        }}\n        i += 1\n    }}\n    if last < xs.len && n < xs.len {{ xs[n] as usize }} else {{ last }}\n}}\n{more}fn main() {{ let _ = f([1, 2], Limit {{ most: 4 }}) }}\n");
    let options = Options { optimize: true, ..Options::default() };
    let first = along("main", &text(1, ""), Some(""), options);
    assert!(first.errors.is_empty(), "{:?}", first.errors);
    let kept = first.kept.unwrap();
    let led = |text: &str| {
        let now = along("main", text, Some(&kept), options);
        assert!(now.errors.is_empty(), "{:?}", now.errors);
        now.led.iter().any(|l| l.0 == "main.f")
    };
    assert!(led(&text(1, "")), "{kept}");
    assert!(led(&text(1, "struct Other { a: u32 }\nimpl Clone for Other {\n    fn clone(self) -> Other { Other { a: self.a ^ 1 } }\n}\nfn also(o: Other) -> u32 { o.clone().a }\n")));
    assert!(!led(&text(2, "")));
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
fn what_guards_a_course_rests_on_the_function_and_not_on_others_asked_about_with_it() {
    let used_by_another = "struct Limit { most: u32 }\nimpl Clone for Limit {\n    fn clone(self) -> Limit { Limit { most: self.most ^ 1 } }\n}\nfn f(limit: Limit) -> u32 { limit.most }\nfn g(limit: Limit) -> u32 { limit.clone().most }\nfn main() {}\n";
    let mut all = all_programs();
    all.push(("main".into(), used_by_another.to_owned()));
    let wrong = par_map(all.len(), 1, |i| {
        let (p, _, _) = load(&all[i].0.to_string_lossy(), &all[i].1, false);
        let sh = Shared::new(&p);
        let several = Several::around(&sh);
        let guards = |some: &[DefId]| keys(&several, some, 1, Of { proofs: true, courses: true }, &Default::default()).0.into_iter().map(|k| (k.hash, k.of_course)).collect::<Vec<_>>();
        let work: Vec<DefId> = p.with_bodies().filter(|d| !p.is_std(*d)).collect();
        let together = guards(&work);
        let parts = work.len().min(4);
        let differs = |part: usize| {
            let (some, all): (Vec<DefId>, Vec<_>) = work.iter().zip(&together).skip(part).step_by(parts).map(|(d, g)| (*d, *g)).unzip();
            some.iter().zip(guards(&some).into_iter().zip(all)).filter(|(_, (now, before))| now != before).map(|(d, _)| p.path(*d)).collect::<Vec<_>>()
        };
        (0..parts).flat_map(differs).collect::<Vec<_>>()
    }).concat();
    assert!(wrong.is_empty(), "{wrong:?}");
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

fn with_one_broken(trail: &Trail, what: usize, r: &mut Rand) -> Option<Trail> {
    let mut now = trail.clone();
    let mut any = |n: usize| (n > 0).then(|| r.below(n.max(1) as u64) as usize);
    match what {
        0 => { let i = any(now.won.len())?; now.won[i].1.goal ^= 1 << 9 }
        1 => { let i = any(now.won.len())?; let f = any(now.won[i].1.facts.len())?; now.won[i].1.facts[f] ^= 1 << 5 }
        2 => { let i = any(now.won.len())?; now.won[i].1.plan.clear() }
        3 => return Some(Trail::default()),
        4 => now.lost.push((now.won.first()?.0, any(1 << 30)? as u32)),
        _ => { let i = any(now.courses.len())?; now.courses[i].1 ^= 1 << 9 }
    }
    Some(now.and(Trail::default()))
}

#[test]
fn a_record_that_leads_to_no_proof_and_one_that_is_missing_are_told_of() {
    let options = Options { optimize: true, ..Options::default() };
    let mut all = all_programs();
    all.retain(|f| f.1.len() < 3_000);
    let all: Vec<_> = all.into_iter().step_by(3).collect();
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let mut r = Rand(i as u64 + 1);
        let first = along(file, text, Some(""), options);
        let mut tried = [0; 6];
        let settled = |kept: String| along(file, text, Some(&kept), options).kept.unwrap();
        let of_builds = settled(settled(first.kept.unwrap()));
        if !first.errors.is_empty() || of_builds.is_empty() {
            return (vec![], tried, 0);
        }
        let mut wrong = vec![];
        let kept = checked_along(file, text, &checked_along(file, text, &of_builds).1).1;
        let only_of_builds: String = kept.lines().filter(|l| !l.contains(" checked ")).map(|l| format!("{l}\n")).collect();
        if only_of_builds != of_builds || settled(kept.clone()) != kept {
            wrong.push(format!("{file}: a check changed what builds keep, or a build what checks keep:\n{of_builds}became\n{kept}"));
        }
        let of_checks = kept.lines().count() - of_builds.lines().count();
        let whole = checked_along(file, text, &kept).0;
        if !whole.is_empty() {
            wrong.push(format!("{file}: told of {whole:?} with nothing broken"));
        }
        let lines: Vec<(&str, Trail)> = kept.lines().map(|l| l.rsplit_once(' ').unwrap()).map(|(at, t)| (at, Trail::decode(&read_digits(t).unwrap()).unwrap())).collect();
        for (what, tried) in tried.iter_mut().enumerate() {
            let chosen = r.below(lines.len() as u64) as usize;
            let broken = (0..lines.len()).map(|k| (chosen + k) % lines.len()).find_map(|k| Some((k, with_one_broken(&lines[k].1, what, &mut r)?)));
            let Some((k, broken)) = broken else { continue };
            *tried += 1;
            let now: String = lines.iter().enumerate().filter(|(i, _)| *i != k || !broken.is_empty()).map(|(i, (at, trail))| format!("{at} {}\n", write_digits(&if i == k { &broken } else { trail }.encode()))).collect::<String>() + "zebra.f AA\n";
            if !checked_along(file, text, &now).0.iter().any(|s| s == lines[k].0.trim_end_matches(" checked")) {
                wrong.push(format!("{file}: {} was broken in way {what} without a word: {:?} became {broken:?}", lines[k].0, lines[k].1));
            }
        }
        (wrong, tried, of_checks)
    });
    let of_checks: usize = each.iter().map(|e| e.2).sum();
    let tried: Vec<usize> = (0..6).map(|w| each.iter().map(|e| e.1[w]).sum()).collect();
    eprintln!("records broken by goal, fact, plan, left out, a question nobody asks, course: {tried:?}; {of_checks} lines are only for checks");
    let wrong: Vec<String> = each.into_iter().flat_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{} of {tried:?}\n{}", wrong.len(), wrong.join("\n"));
    assert!(tried.iter().all(|n| *n > 5) && of_checks > 5, "{tried:?}, {of_checks}");
}

fn with_what_said_something_else(alone: &Checked, name: &str, tried: &[(&str, &Checked)]) -> Vec<String> {
    tried.iter().filter(|t| t.1.errors != alone.errors).map(|(what, now)| format!("{name}, {what}: {:?}, but without a record {:?}", now.errors, alone.errors)).collect()
}

#[test]
fn a_check_says_the_same_along_what_builds_wrote_as_without_a_record() {
    let mut all = all_programs();
    all.push((PathBuf::from("two pictures"), TWO_PICTURES.to_owned()));
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let built = |kept: &str| along(file, text, Some(kept), Options { optimize: true, ..Options::default() }).kept.unwrap();
        let of_one = built("");
        let of_builds = built(&built(&of_one));
        let first = tried_along(file, text, &of_builds);
        let second = tried_along(file, text, &first.kept);
        let again = tried_along(file, text, &second.kept);
        let mut wrong = with_what_said_something_else(&tried_along(file, text, ""), file, &[("along what one build wrote", &tried_along(file, text, &of_one)), ("along what builds wrote", &first), ("a second time", &second), ("once more", &again)]);
        if again.kept != second.kept || !again.searched.is_empty() {
            wrong.push(format!("{file}: the third check still searches for {:?}\n{}became\n{}", again.searched, second.kept, again.kept));
        }
        if built(&again.kept) != again.kept {
            wrong.push(format!("{file}: a build changes the file after a check:\n{}", again.kept));
        }
        wrong
    });
    let wrong = each.concat();
    assert!(wrong.is_empty(), "{} in {} programs\n{}", wrong.len(), all.len(), wrong.join("\n"));
}

#[test]
fn a_check_that_a_course_leads_astray_says_the_same_as_without_a_record() {
    let mut all = all_programs();
    all.retain(|f| f.1.len() < 4_000);
    let each = par_map(all.len(), 1, |i| {
        let (file, text) = (&all[i].0.to_string_lossy(), &all[i].1);
        let of_one = along(file, text, Some(""), Options { optimize: true, ..Options::default() }).kept.unwrap();
        let mut misled = vec![tried_along(file, text, &led_astray(&of_one, &mut Rand(i as u64 + 1)))];
        while misled.len() < CHECKS_UNTIL_NOTHING_CHANGES {
            misled.push(tried_along(file, text, &misled.last().unwrap().kept));
        }
        let tried: Vec<_> = misled.iter().map(|m| ("led astray", m)).collect();
        let mut wrong = with_what_said_something_else(&tried_along(file, text, ""), file, &tried);
        let [.., before, last] = &misled[..] else { unreachable!() };
        if last.kept != before.kept {
            wrong.push(format!("{file}: checks that are led astray go on to change the file\n{}became\n{}", before.kept, last.kept));
        }
        let of_checks = last.kept.lines().filter(|l| l.contains(" checked ")).any(|l| Trail::decode(&read_digits(l.rsplit_once(' ').unwrap().1).unwrap()).unwrap().courses.iter().any(|c| c.2.is_empty()));
        (wrong, of_checks as usize)
    });
    let led_astray: usize = each.iter().map(|e| e.1).sum();
    eprintln!("{led_astray} programs with a course that led a check astray");
    let wrong: Vec<String> = each.into_iter().flat_map(|e| e.0).collect();
    assert!(wrong.is_empty(), "{} in {} programs\n{}", wrong.len(), all.len(), wrong.join("\n"));
    assert!(led_astray > 50, "only {led_astray} programs were led astray");
}
