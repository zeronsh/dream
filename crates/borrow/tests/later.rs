mod common;

use dream_thir::DefId;

const SHARED: &str = "
use std.thread.{Threads, threads}
use std.task.{Task, Tasks}
fn text(n: usize) -> String needs Alloc { \"a text that needs a block {n}\" }
fn runs(f: once fn() -> usize) -> usize { f() }
fn starts<E>(mut t: Threads<E> from f, f: once fn() -> usize fails E) { t.start(|| { let _ = f()? }) }
fn hands_on(f: once fn() -> usize) -> usize { runs(f) }
fn hands_on_and_starts<E>(mut t: Threads<E> from f, f: once fn() -> usize fails E) { starts(mut t, f) }
fn again(f: fn(usize) -> usize, n: usize) -> usize { if n == 0 { f(0) } else { again(f, n - 1) } }
fn again_or_starts<E>(mut t: Threads<E> from f, f: once fn() -> usize fails E, n: usize) { if n == 0 { t.start(|| { let _ = f()? }) } else { again_or_starts(mut t, f, n - 1) } }
fn reads(f: move fn(usize) -> usize, n: usize) -> usize { f(n) }
fn reads_or_spawns<E>(mut t: Tasks<E> from f, f: move fn(), n: usize) { if n > 3 { t.spawn(f) } }
struct Hooks { all: Vec<move fn(usize) -> usize> }
impl Hooks { fn run(self, n: usize) -> usize { self.all.iter().fold(0, |s, f| s + f(n)) } }
struct Late { f: move fn() }
enum Stop { Early }
struct One { n: usize }
struct Two { n: usize }
trait Runs {
    fn runs(self, f: fn(usize) -> usize) -> usize
    fn runs_once(self, f: once fn() -> usize) -> usize { f() }
}
impl Runs for One { fn runs(self, f: fn(usize) -> usize) -> usize { f(self.n) } }
impl Runs for Two { fn runs(self, f: fn(usize) -> usize) -> usize { f(self.n) + f(2) } fn runs_once(self, f: once fn() -> usize) -> usize { f() + 1 } }
trait Starts {
    fn starts(self, mut t: Threads<Stop> from f, f: once fn() -> usize)
    fn starts_too(self, mut t: Threads<Stop> from f, f: once fn() -> usize) { t.start(|| { let _ = f() }) }
}
impl Starts for One { fn starts(self, mut t: Threads<Stop> from f, f: once fn() -> usize) { let _ = f() } fn starts_too(self, mut t: Threads<Stop> from f, f: once fn() -> usize) { let _ = f() } }
impl Starts for Two { fn starts(self, mut t: Threads<Stop> from f, f: once fn() -> usize) { t.start(|| { let _ = f() }) } }
fn with_runs<R: Runs>(r: R, f: fn(usize) -> usize) -> usize { r.runs(f) }
fn with_starts<S: Starts>(s: S, mut t: Threads<Stop> from f, f: once fn() -> usize) { s.starts(mut t, f) }
fn spawns_out_of<E>(mut t: Tasks<E> from h, h: Late) { t.spawn(h.f) }
";

const PAIRS: [(&str, &str, &str); 19] = [
    ("a call in place", "let _ = runs(move || x.len)", "threads(|mut t| t.start(move || { let _ = x.len }))"),
    ("a name", "let f = move || x.len; let _ = runs(f)", "threads(|mut t| { let y = text(2); let f = move || { let _ = y.len }; t.start(f) })"),
    ("through a function", "let f = move || x.len; let _ = hands_on(f)", "threads(|mut t| { let y = text(2); let f = move || y.len; hands_on_and_starts(mut t, f) })"),
    ("through itself", "let f = move |n: usize| x.len + n; let _ = again(f, 3)", "threads(|mut t| { let y = text(2); let f = move || y.len; again_or_starts(mut t, f, 3) })"),
    ("a boxed one that is read", "let f: move fn(usize) -> usize = move |n| x.len + n; let _ = reads(f, 3)", "Io.scope(|mut t| { let y = text(2); let f: move fn() = move || { let _ = y.len }; reads_or_spawns(mut t, f, 5) })"),
    ("a struct that is read", "var h = Hooks { all: [] }; h.all.push(move |n| x.len + n); let _ = h.run(1)", "Io.scope(|mut t| { let y = text(2); let h = Late { f: move || { let _ = y.len } }; spawns_out_of(mut t, h) })"),
    ("threads that are waited for", "let f = move |n: usize| x.len + n; let _ = [1usize, 2].par_map(f)", "threads(|mut t| { let y = text(2); let f = move || [1usize].par_each(|n| { let _ = y.len + n }); t.start(f) })"),
    ("a closure that holds it", "let f = move || x.len; let g = move || f(); let _ = runs(g)", "threads(|mut t| { let y = text(2); let f = move || y.len; let g = move || { let _ = f() }; t.start(g) })"),
    ("another name", "let f = move || x.len; let g = f; let _ = runs(g)", "threads(|mut t| { let y = text(2); let f = move || { let _ = y.len }; let g = f; t.start(g) })"),
    ("an item", "let l = [move || x.len]; for f in l { let _ = runs(f) }", "threads(|mut t| { let y = text(2); let l = [move || { let _ = y.len }]; for f in l { t.start(f) } })"),
    ("a call where it is written", "let _ = (move || x.len)()", "threads(|mut t| { let y = text(2); let g = move || { let _ = (move || y.len)() }; t.start(g) })"),
    ("a name in a scope", "threads(|mut t| { let f = move || x.len; let _ = runs(f) })", "threads(|mut t| { let f = move || { let _ = x.len }; t.start(f) })"),
    ("a method of a bound", "let f = move |n: usize| x.len + n; let _ = with_runs(One { n: 1 }, f)", "threads(|mut t| { let y = text(2); let f = move || y.len; with_starts(One { n: 1 }, mut t, f) }) else {}"),
    ("a method of any trait", "let r: any Runs = One { n: 1 }; let f = move |n: usize| x.len + n; let _ = r.runs(f)", "let s: any Starts = One { n: 1 }; threads(|mut t| { let y = text(2); let f = move || y.len; s.starts(mut t, f) }) else {}"),
    ("a default method", "let f = move || x.len; let _ = One { n: 1 }.runs_once(f)", "threads(|mut t| { let y = text(2); let f = move || y.len; Two { n: 1 }.starts_too(mut t, f) }) else {}"),
    ("a method in place", "let _ = One { n: 1 }.runs(move |n| x.len + n)", "threads(|mut t| { let y = text(2); Two { n: 1 }.starts(mut t, move || y.len) }) else {}"),
    ("a race", "let _ = Io.race(move || x.len, || 3usize)", "let t = Io.spawn(move || x.len); let _ = Io.wait(move t)"),
    ("tasks for each", "Io.each((0..3usize).iter(), 2, move |i| { let _ = x.len + i }) catch { _ => {} }", "Io.scope(|mut t| { let y = text(2); t.spawn(move || { let _ = y.len }) })"),
    ("an iterator", "let f = move |n: usize| x.len + n; let _ = [1usize, 2].iter().map(f).sum()", "let f = move || { let _ = x.len }; let t = Io.spawn(f); Io.wait(move t)"),
];

const REFUSED: [&str; 2] = ["a boxed one that is read", "a struct that is read"];

#[test]
fn a_closure_stays_only_where_a_call_may_run_it_later() {
    let mut text = SHARED.to_string();
    for (k, (_, over, later)) in PAIRS.iter().enumerate() {
        text += &format!("fn over_{k}() needs Alloc, Io {{ let x = text(1); {over} }}\nfn later_{k}() needs Alloc, Io {{ let x = text(1); {later} }}\n");
    }
    let (p, sources, diags, _) = common::compile_texts(vec![("main".into(), text)]);
    let errors: Vec<String> = diags.iter().filter(|d| d.is_error()).map(|d| d.render(&sources, false)).collect();
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    let b = dream_borrow::Borrow::new(&p);
    let find = |name: String| DefId((0..p.defs.len()).find(|d| p.path(DefId(*d as u32)) == format!("main.{name}")).unwrap() as u32);
    let mut wrong = String::new();
    for (k, (name, ..)) in PAIRS.iter().enumerate() {
        for (side, is_later) in [("over", false), ("later", true)] {
            let d = find(format!("{side}_{k}"));
            let refused: Vec<String> = b.check(d).diags.iter().filter(|d| d.is_error()).map(|d| d.render(&sources, false)).collect();
            if is_later && REFUSED.contains(name) {
                if !refused.iter().any(|d| d.contains("E0502")) {
                    wrong += &format!("{name}, {side}: is not refused any more, so it has to stay\n");
                }
                continue;
            }
            if !refused.is_empty() {
                wrong += &format!("{name}, {side}: refused\n{}\n", refused.join("\n"));
                continue;
            }
            let homes = b.homes(d).unwrap();
            let waits = p.body(d).unwrap().closures.iter_enumerated().any(|(c, _)| homes.stays_until_over(c).next().is_some());
            let goes = p.body(d).unwrap().exprs.iter_enumerated().any(|(e, _)| homes.goes_with_a_task(e));
            let stays = waits || goes || homes.given_up().next().is_some() || p.body(d).unwrap().locals.iter_enumerated().any(|(l, _)| homes.may_run_later(l));
            if stays != is_later {
                wrong += &format!("{name}, {side}: {}\n", if stays { "stays" } else { "is given back" });
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}
