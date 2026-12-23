use serde::Deserialize;
use sonic_rs::{JsonContainerTrait, JsonValueTrait};
use std::time::Instant;

#[derive(Deserialize)]
struct User { screen_name: String, followers_count: u64 }
#[derive(Deserialize)]
struct Status<'a> {
    #[allow(dead_code)]
    id: u64,
    #[serde(borrow)]
    text: std::borrow::Cow<'a, str>,
    user: User,
    retweet_count: u64,
}
#[derive(Deserialize)]
struct Timeline<'a> {
    #[serde(borrow)]
    statuses: Vec<Status<'a>>,
}

fn size(v: &sonic_rs::Value) -> u64 {
    v.as_array().map(|a| a.len()).or_else(|| v.as_object().map(|o| o.len())).unwrap_or(1) as u64
}

fn whole(text: &str, turns: usize, key: &str) -> u64 {
    (0..turns)
        .map(|_| {
            let v: sonic_rs::Value = sonic_rs::from_str(text).unwrap();
            size(&v) + v.get(key).map_or(0, size)
        })
        .sum()
}

fn count(text: &str, pattern: &str) -> u64 {
    regex::bytes::Regex::new(pattern).unwrap().find_iter(text.as_bytes()).map(|m| m.len() as u64).sum()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (what, folder) = (args[1].as_str(), &args[2]);
    let json = format!("{folder}/../sources/simdjson-data/jsonexamples");
    let text = std::fs::read_to_string(match what {
        "json_twitter" | "json_typed" | "json_write" => format!("{json}/twitter.json"),
        "json_citm" => format!("{json}/citm_catalog.json"),
        "json_canada" => format!("{json}/canada.json"),
        _ => format!("{folder}/words.txt"),
    })
    .unwrap();
    let mut from = Instant::now();
    let sum = match what {
        "json_twitter" => whole(&text, 50, "statuses"),
        "json_citm" => whole(&text, 20, "events"),
        "json_canada" => whole(&text, 10, "features"),
        "json_typed" => (0..50)
            .map(|_| {
                let t: Timeline = sonic_rs::from_str(&text).unwrap();
                t.statuses.iter().map(|s| s.user.followers_count + s.retweet_count + (s.user.screen_name.len() + s.text.len()) as u64).sum::<u64>()
            })
            .sum(),
        "json_write" => {
            let v: sonic_rs::Value = sonic_rs::from_str(&text).unwrap();
            from = Instant::now();
            (0..50).map(|_| (sonic_rs::to_string(&v).unwrap().len() > 400_000) as u64).sum()
        }
        "regex_choice" => count(&text, "quophaka|terranne|velyl|suranbur"),
        "regex_word" => count(&text, r"[a-z]+ranter\b"),
        "regex_pair" => count(&text, r"\bka[a-z]* lo[a-z]*\b"),
        _ => count(&text, r"[a-z]{12,}\n"),
    };
    println!("{what} {:.3} ms", from.elapsed().as_nanos() as f64 / 1e6);
    eprintln!("{sum}");
}
