use crate::behaviour::{Behaviour, End};
use crate::pipeline::{self, Rejected};
use dream::cli::Engine;

const FUEL: u64 = 1 << 27;

pub struct Failure {
    pub signature: String,
    pub detail: String,
}

pub enum Verdict {
    Agreed(Behaviour),
    Rejected(Failure),
    Failed(Failure),
}

pub fn signature(kind: &str, message: &str) -> String {
    let mut out = format!("{kind}: ");
    let mut last = ' ';
    for c in message.lines().next().unwrap_or_default().chars().take(220) {
        let c = if c.is_ascii_digit() { '#' } else { c };
        if c != '#' || last != '#' {
            out.push(c);
        }
        last = c;
    }
    out
}

fn failure(kind: &str, message: String) -> Failure {
    Failure { signature: signature(kind, &message), detail: format!("{kind}: {message}") }
}

fn rejected(r: Rejected) -> Verdict {
    let first = r.errors().next().map(|d| d.msg.clone()).unwrap_or_default();
    Verdict::Rejected(Failure { signature: signature(r.phase, &first), detail: r.render() })
}

pub fn judge(text: &str) -> Verdict {
    let lowered = pipeline::check(text).and_then(|mut c| Ok((c.lower(false)?, c.lower(true)?)));
    let (plain, assumed) = match lowered {
        Ok(modules) => modules,
        Err(r) => return rejected(r),
    };
    let interpreted = pipeline::run_interpreted(&assumed, FUEL);
    match &interpreted.end {
        End::Undefined(why) => return Verdict::Failed(failure("undefined", why.clone())),
        End::Crash(why) => return Verdict::Failed(failure("interpreter", why.clone())),
        End::TooLong => return Verdict::Failed(failure("interpreter", "ran out of fuel".into())),
        End::Exit(_) | End::Trap(_) => {}
    }
    let debug = pipeline::run_native(&plain, Engine::Fast);
    let optimized = pipeline::run_native(&pipeline::optimized(&assumed), Engine::Optimizing);
    for (kind, other) in [("debug", &debug), ("optimized", &optimized)] {
        if let Some(difference) = interpreted.difference(other) {
            return Verdict::Failed(failure(kind, difference));
        }
    }
    Verdict::Agreed(interpreted)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_panic_ends_a_program_the_same_way_everywhere() {
        for main in ["fn main() needs Out {", "fn main(args: [str]) needs Out { Out.println(\"{args.len}\")"] {
            let text = format!("{main}\n    Out.println(\"before\")\n    panic(\"over\") }}\n");
            match judge(&text) {
                Verdict::Agreed(b) => assert!(matches!(b.end, End::Trap(_)) && b.stdout.ends_with(b"before\n") && b.stderr.starts_with(b"panic: over"), "{b:?}"),
                Verdict::Rejected(f) | Verdict::Failed(f) => panic!("{}", f.detail),
            }
        }
    }

    #[test]
    fn programs_behave_the_same_everywhere() {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/run");
        for name in ["hello", "formatting", "generators", "word_count", "variants_beside_pointers"] {
            let read = |kind: &str| std::fs::read_to_string(format!("{folder}/{name}.{kind}")).unwrap();
            match judge(&read("dream")) {
                Verdict::Agreed(b) => assert_eq!(String::from_utf8(b.stdout).unwrap(), read("expect"), "{name}"),
                Verdict::Rejected(f) | Verdict::Failed(f) => panic!("{name}: {}", f.detail),
            }
        }
    }
}
