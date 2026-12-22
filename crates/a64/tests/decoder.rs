mod common;
use common::{Rng, objdump};
use dream_a64::decode::{decode, shapes};
use std::collections::BTreeMap;

const PER_SHAPE: usize = 400;
const ANY: usize = 200_000;

fn compare(name: &str, words: &[u32], must_know: bool) {
    let Some(want) = objdump(name, words) else { return };
    let mut wrong: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for (i, (&w, want)) in words.iter().zip(&want).enumerate() {
        let got = decode(w).map(|d| d.text(i as u64 * 4));
        let fine = match &got {
            Some(got) => got == want || other_name(got, want),
            None => !must_know || want == "?" || want.starts_with("rprfm"),
        };
        if !fine {
            let key = want.split(' ').next().unwrap().to_string();
            let shown = format!("{w:08x} want `{want}` got `{}`", got.as_deref().unwrap_or("?"));
            wrong.entry(if want == "?" { format!("? {}", got.unwrap().split(' ').next().unwrap()) } else { key }).or_insert((0, shown)).0 += 1;
        }
    }
    for (k, (n, example)) in wrong.iter().take(60) {
        eprintln!("{k}: {n} times, {example}");
    }
    assert!(wrong.is_empty(), "{} kinds of instructions are decoded wrong", wrong.len());
}

fn other_name(got: &str, want: &str) -> bool {
    match (got.split_once(" S"), got.split_once(", S")) {
        (Some((_, _)), _) if got.starts_with("msr S") => want.starts_with("msr ") && got.split(", ").last() == want.split(", ").last(),
        (_, Some((head, _))) if got.starts_with("mrs ") => want.starts_with(head),
        _ => false,
    }
}

#[test]
fn every_shape_reads_like_objdump() {
    let mut r = Rng(1);
    let words: Vec<u32> = shapes().flat_map(|(_, mask, value)| (0..PER_SHAPE).map(|k| value | if k == 0 { 0 } else { r.next() as u32 & !mask }).collect::<Vec<_>>()).collect();
    for (k, part) in words.chunks(100_000).enumerate() {
        compare(&format!("shapes-{k}"), part, true);
    }
}

#[test]
fn any_word_reads_like_objdump_or_not_at_all() {
    let mut r = Rng(2);
    let words: Vec<u32> = (0..ANY).map(|_| r.next() as u32).collect();
    compare("any", &words, false);
}
